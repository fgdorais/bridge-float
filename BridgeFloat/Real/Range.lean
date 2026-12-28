/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Compare
public import BridgeFloat.Real.DivSqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range of floats

A float unpacked from a bit pattern is less than `2 ^ 2 ^ (exponentBits - 1)` in absolute value,
and a non-zero canonical float is at least `2 ^ minExponent`. Conversely, a canonical float below
`2 ^ 2 ^ (exponentBits - 1)` survives packing: the operations that round to such a value do not
overflow.
-/

public section

namespace BridgeFloat

/-- Products of powers of two. -/
theorem two_zpow_mul_two_zpow (a b : Int) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (zpow_add₀ two_ne_zero a b).symm
/-- Splitting a power of two. -/
theorem two_zpow_eq_mul (a b : Int) : (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := by
  rw [← zpow_add₀ two_ne_zero]; congr 1; ring

/-- The absolute value of a multiple of a power of two. -/
theorem abs_mul_two_zpow (b : ℝ) (k : Int) : |b * 2 ^ k| = |b| * 2 ^ k := by
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]

/-- A disjunction of a relative and an absolute bound gives their sum. -/
theorem abs_le_add_of_or {a b u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (h : |a| ≤ u * |b| ∨ |a| ≤ η) : |a| ≤ u * |b| + η := by
  rcases h with h | h
  · linarith
  · nlinarith [abs_nonneg b]

end BridgeFloat

namespace Float.Model.UnpackedFloat

/-- A float that comes from unpacking a bit pattern is less than `2 ^ 2 ^ (exponentBits - 1)` in
absolute value. -/
theorem abs_toReal_unpack_lt (spec : Format) (b : BitVec spec.numBits)
    {E : Int} (hE : ((2 ^ (spec.exponentBits - 1) : Nat) : Int) = E) :
    |(unpack spec b).toReal| < 2 ^ E := by
  subst hE
  cases h : unpack spec b with
  | finite s m e hm =>
    have hc := canonical_unpack spec b
    rw [h] at hc
    have hml := mantissa_lt_of_canonical hc
    have hel := exponent_le_of_unpack h
    rw [toReal_finite, Sign.abs_applyReal, abs_of_nonneg (by positivity)]
    calc (m : ℝ) * 2 ^ e < 2 ^ (spec.mantissaBits : Int) * 2 ^ e := by
          gcongr; exact_mod_cast hml
      _ = 2 ^ ((spec.mantissaBits : Int) + e) := by rw [zpow_add₀ two_ne_zero]
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by push_cast; lia)
  | _ => simp [toReal]; positivity

/-- A non-zero canonical float is at least `2 ^ minExponent` in absolute value. -/
theorem le_abs_toReal_of_canonical {spec : Format} {a : UnpackedFloat} (ha : Canonical spec a)
    (h : a.toReal ≠ 0) : 2 ^ spec.minExponent ≤ |a.toReal| := by
  cases a with
  | finite s m e hm =>
    simp only [Canonical, Format.targetExponent] at ha
    rw [toReal_finite, Sign.abs_applyReal, abs_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ spec.minExponent ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by lia)
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ ≤ _ := by gcongr; exact_mod_cast hm
  | _ => simp [toReal] at h

/-- Rounding always gives a finite float (unpacked floats do not overflow). -/
theorem isFinite_roundWithAccuracy (spec : Format) (s : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) : (roundWithAccuracy spec s m e acc).isFinite := by
  simp only [roundWithAccuracy]
  split <;> rfl

/-- The unpacked product of finite floats is finite. -/
theorem isFinite_mul {spec : Format} {a b : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite) :
    (mul spec a b).isFinite := by
  cases a <;> cases b <;> first | exact isFinite_roundWithAccuracy .. | simp_all [isFinite, mul]

/-- Normalizing always gives a finite float. -/
theorem isFinite_normalize (spec : Format) (m e : Int) (z : Sign) :
    (normalize spec m e z).isFinite := by
  unfold normalize round
  split <;> first | exact isFinite_roundWithAccuracy .. | rfl

/-- The unpacked sum of finite floats is finite. -/
theorem isFinite_add {spec : Format} {a b : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite) :
    (add spec a b).isFinite := by
  cases a <;> cases b <;>
    first | exact isFinite_normalize .. | (simp only [add]; split <;> rfl) | simp_all [isFinite, add]

/-- The difference of finite floats is finite before packing (packing may still overflow). -/
theorem isFinite_sub {spec : Format} {a b : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite) :
    (sub spec a b).isFinite := by
  cases a <;> cases b <;>
    first
    | exact isFinite_normalize ..
    | (simp only [sub]; split <;> rfl)
    | simp_all [isFinite, sub]

/-- `fma` of finite floats is finite before packing (packing may still overflow). -/
theorem isFinite_fma {spec : Format} {a b c : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite)
    (hc : c.isFinite) : (fma spec a b c).isFinite := by
  cases a <;> cases b <;> cases c <;>
    first
    | exact isFinite_normalize ..
    | exact isFinite_roundWithAccuracy ..
    | (simp only [fma]; split <;> rfl)
    | simp_all [isFinite, fma]

/-- A canonical float below `2 ^ 2 ^ (exponentBits - 1)` survives packing and unpacking. -/
theorem isFinite_unpack_pack_of_lt {spec : Format} {r : UnpackedFloat} (hc : Canonical spec r)
    (hf : r.isFinite) {E : Int} (hE : ((2 ^ (spec.exponentBits - 1) : Nat) : Int) = E)
    (hr : |r.toReal| < 2 ^ E) : (unpack spec (pack spec r)).isFinite := by
  cases r with
  | notANumber => simp [isFinite] at hf
  | infinity => simp [isFinite] at hf
  | zero s => rw [unpack_pack_zero]; rfl
  | finite s m e hm =>
    have hB : 2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := spec.he; lia
    have hm' : spec.mantissaBits = 1 + spec.mantissaBitsWithoutImplicit := rfl
    have hbias : (spec.exponentBias : Int) = 2 ^ (spec.exponentBits - 1) - 1 := by
      have : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
      simp only [Format.exponentBias]; lia
    have hcast : ((2 ^ (spec.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (spec.exponentBits - 1) := by
      push_cast; rfl
    have hemb : e + spec.mantissaBits ≤ ((2 ^ (spec.exponentBits - 1) : Nat) : Int) := by
      by_cases he : spec.minExponent < e
      · have hl := le_mantissa_of_canonical hc he
        rw [toReal_finite, Sign.abs_applyReal, abs_of_nonneg (by positivity)] at hr
        have : (2 : ℝ) ^ ((spec.mantissaBits - 1 : Nat) + e : Int) < 2 ^ E := by
          rw [zpow_add₀ two_ne_zero]
          calc (2 : ℝ) ^ ((spec.mantissaBits - 1 : Nat) : Int) * 2 ^ e ≤ m * 2 ^ e := by
                gcongr; rw [zpow_natCast]; exact_mod_cast hl
            _ < _ := hr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
        have := spec.two_le_mantissaBits
        lia
      · have hmin : spec.minExponent = 3 - 2 ^ (spec.exponentBits - 1) - spec.mantissaBits := rfl
        have : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
          have := spec.he
          calc 2 = 2 ^ 1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right (by decide) (by lia)
        lia
    have hbias' : spec.exponentBias + 1 = 2 ^ (spec.exponentBits - 1) := by
      have : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
      simp only [Format.exponentBias]; lia
    rw [unpack_pack_finite spec s m e hm hc (by lia)]
    rfl

/-- A normal bit pattern unpacks to `± (2 ^ mbw + f) * 2 ^ (E - bias - mbw)`. -/
theorem unpack_normal {spec : Format} (b : BitVec spec.numBits)
    (h₁ : unpackExponent b ≠ -1#_) (h₀ : unpackExponent b ≠ 0#_) :
    (unpack spec b).isFinite ∧ |(unpack spec b).toReal| =
      ((unpackMantissa b).toNat + 2 ^ spec.mantissaBitsWithoutImplicit : Nat) *
        (2 : ℝ) ^ ((unpackExponent b).toNat - (spec.exponentBias + spec.mantissaBitsWithoutImplicit) : Int) := by
  have hx := (unpackMantissa b).isLt
  have hv : (1#1 ++ unpackMantissa b).toNat =
      (unpackMantissa b).toNat + 2 ^ spec.mantissaBitsWithoutImplicit := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, show (1#1).toNat = 1 from rfl, Nat.one_mul,
      Nat.or_comm, Nat.or_two_pow_eq_add_of_lt hx]
  simp only [UnpackedFloat.unpack, h₁, h₀, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  rw [toReal_finite, Sign.abs_applyReal, abs_of_nonneg (by positivity), hv]

end Float.Model.UnpackedFloat
