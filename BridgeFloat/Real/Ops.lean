/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic on unpacked floats

For canonical operands, `add`, `sub` and `mul` give a canonical result. If the result is finite,
so are the operands (infinities and `NaN` are absorbing), and the result is the exact one rounded:
relative error at most `2 ^ (-p)`, plus, for `mul` only, an absolute error at most
`2 ^ (minExponent - 1)` when the product is tiny. Packing and unpacking keep a finite canonical
float, so the same holds after `pack`.
-/

@[expose] public section

namespace Float.Model.UnpackedFloat

/-- A canonical finite float's exponent is at least the minimum exponent. -/
theorem minExponent_le_of_canonical {spec : Format} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : Canonical spec (.finite s m e hm)) : spec.minExponent ≤ e := by
  simp only [Canonical] at h; rw [h]; exact Int.le_max_right ..

/-- Applying a sign to an integer commutes with the cast to `ℝ`. -/
theorem Sign.cast_apply (s : Sign) (n : Int) : ((s.apply n : Int) : ℝ) = s.applyReal n := by
  cases s <;> simp [Sign.apply, Sign.applyReal]

/-- `decreaseExponent` keeps the value. -/
theorem decreaseExponent_val (m : Nat) (e E : Int) (h : E ≤ e) :
    ((decreaseExponent m e E).1 : ℝ) * 2 ^ E = m * 2 ^ e := by
  simp only [decreaseExponent, Nat.shiftLeft_eq]
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; lia

/-- Absorbing and standard model for `add`: if the sum is finite, both operands are, and the sum
has relative error at most `2 ^ (-p)` (no absolute term: sums of floats are exact when tiny). -/
theorem add_error (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hf : (add spec a b).isFinite) :
    a.isFinite ∧ b.isFinite ∧ Canonical spec (add spec a b) ∧
    |(add spec a b).toReal - (a.toReal + b.toReal)| ≤
      2 ^ (-(spec.mantissaBits : Int)) * |a.toReal + b.toReal| := by
  cases a with
  | notANumber => simp [add, isFinite] at hf
  | infinity s₁ =>
    cases b <;> simp only [add] at hf <;> (try split at hf) <;> simp [isFinite] at hf
  | zero s₁ =>
    cases b with
    | notANumber => simp [add, isFinite] at hf
    | infinity => simp [add, isFinite] at hf
    | zero s₂ => simp only [add]; split <;> simp [isFinite, Canonical, toReal]
    | finite s₂ m₂ e₂ h₂ => simp [add, isFinite, hb, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber => simp [add, isFinite] at hf
    | infinity => simp [add, isFinite] at hf
    | zero s₂ => simp [add, isFinite, ha, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      have he₁ := minExponent_le_of_canonical ha
      have he₂ := minExponent_le_of_canonical hb
      simp only [add]
      obtain ⟨c, f, err⟩ := normalize_error spec
        (s₁.apply (decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
          s₂.apply (decreaseExponent m₂ e₂ (min e₁ e₂)).1) (min e₁ e₂) .positive
        (le_min he₁ he₂)
      refine ⟨rfl, rfl, c, ?_⟩
      have hv : (((s₁.apply (decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
          s₂.apply (decreaseExponent m₂ e₂ (min e₁ e₂)).1 : Int)) : ℝ) * 2 ^ min e₁ e₂ =
          (finite s₁ m₁ e₁ h₁).toReal + (finite s₂ m₂ e₂ h₂).toReal := by
        push_cast
        rw [Sign.cast_apply, Sign.cast_apply, add_mul]
        simp only [toReal]
        congr 1
        · cases s₁ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
            rw [decreaseExponent_val _ _ _ (min_le_left ..)]
        · cases s₂ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
            rw [decreaseExponent_val _ _ _ (min_le_right ..)]
      rw [hv] at err
      exact err

/-- Negating the sign negates the value. -/
theorem Sign.applyReal_neg (s : Sign) (x : ℝ) : (-s).applyReal x = -s.applyReal x := by
  cases s
  · show Sign.applyReal .positive x = -Sign.applyReal .negative x
    simp [Sign.applyReal]
  · show Sign.applyReal .negative x = -Sign.applyReal .positive x
    simp [Sign.applyReal]

/-- Absorbing and standard model for `sub`, as for `add`. -/
theorem sub_error (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hf : (sub spec a b).isFinite) :
    a.isFinite ∧ b.isFinite ∧ Canonical spec (sub spec a b) ∧
    |(sub spec a b).toReal - (a.toReal - b.toReal)| ≤
      2 ^ (-(spec.mantissaBits : Int)) * |a.toReal - b.toReal| := by
  cases a with
  | notANumber => simp [sub, isFinite] at hf
  | infinity s₁ =>
    cases b <;> simp only [sub] at hf <;> (try split at hf) <;> simp [isFinite] at hf
  | zero s₁ =>
    cases b with
    | notANumber => simp [sub, isFinite] at hf
    | infinity => simp [sub, isFinite] at hf
    | zero s₂ => simp only [sub]; split <;> simp [isFinite, Canonical, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      simp only [sub]
      refine ⟨rfl, rfl, hb, ?_⟩
      simp [toReal, Sign.applyReal_neg]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber => simp [sub, isFinite] at hf
    | infinity => simp [sub, isFinite] at hf
    | zero s₂ => simp [sub, isFinite, ha, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      have he₁ := minExponent_le_of_canonical ha
      have he₂ := minExponent_le_of_canonical hb
      simp only [sub]
      obtain ⟨c, f, err⟩ := normalize_error spec
        (s₁.apply (decreaseExponent m₁ e₁ (min e₁ e₂)).1 -
          s₂.apply (decreaseExponent m₂ e₂ (min e₁ e₂)).1) (min e₁ e₂) .positive
        (le_min he₁ he₂)
      refine ⟨rfl, rfl, c, ?_⟩
      have hv : (((s₁.apply (decreaseExponent m₁ e₁ (min e₁ e₂)).1 -
          s₂.apply (decreaseExponent m₂ e₂ (min e₁ e₂)).1 : Int)) : ℝ) * 2 ^ min e₁ e₂ =
          (finite s₁ m₁ e₁ h₁).toReal - (finite s₂ m₂ e₂ h₂).toReal := by
        push_cast
        rw [Sign.cast_apply, Sign.cast_apply, sub_mul]
        simp only [toReal]
        congr 1
        · cases s₁ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
            rw [decreaseExponent_val _ _ _ (min_le_left ..)]
        · cases s₂ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
            rw [decreaseExponent_val _ _ _ (min_le_right ..)]
      rw [hv] at err
      exact err

/-- The sign of a product is the product of the signs. -/
theorem Sign.applyReal_mul (s₁ s₂ : Sign) (x y : ℝ) :
    (s₁ * s₂).applyReal (x * y) = s₁.applyReal x * s₂.applyReal y := by
  cases s₁ <;> cases s₂
  · show Sign.applyReal .positive (x * y) = _
    simp [Sign.applyReal]
  · show Sign.applyReal .negative (x * y) = _
    simp [Sign.applyReal]
  · show Sign.applyReal .negative (x * y) = _
    simp [Sign.applyReal]
  · show Sign.applyReal .positive (x * y) = _
    simp [Sign.applyReal]

/-- The minimum exponent is negative. -/
theorem _root_.Float.Model.Format.minExponent_neg (spec : Format) : spec.minExponent < 0 := by
  have := spec.two_le_mantissaBits
  have : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    have := spec.he
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by lia)
  simp only [Format.minExponent]; lia

/-- The product of the mantissas of two canonical floats is never too precise for `pack`: its
exponent is at most its target exponent. -/
theorem mul_exponent_le (spec : Format) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hc₁ : e₁ = spec.targetExponent (totalExponent m₁ e₁))
    (hc₂ : e₂ = spec.targetExponent (totalExponent m₂ e₂)) :
    e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂)) := by
  have hm := spec.minExponent_neg
  have hlog : m₁.log2 + m₂.log2 ≤ (m₁ * m₂).log2 := by
    rw [Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos h₁ h₂)), Nat.pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt h₁)) (Nat.log2_self_le (Nat.ne_of_gt h₂))
  simp only [Format.targetExponent, totalExponent] at hc₁ hc₂ ⊢
  grind

/-- Absorbing and standard model for `mul`: if the product is finite, both operands are, and the
product has relative error at most `2 ^ (-p)` or absolute error at most `2 ^ (minExponent - 1)`. -/
theorem mul_error (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hf : (mul spec a b).isFinite) :
    a.isFinite ∧ b.isFinite ∧ Canonical spec (mul spec a b) ∧
    (|(mul spec a b).toReal - a.toReal * b.toReal| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |a.toReal * b.toReal| ∨
      |(mul spec a b).toReal - a.toReal * b.toReal| ≤ 2 ^ (spec.minExponent - 1)) := by
  cases a with
  | notANumber => simp [mul, isFinite] at hf
  | infinity s₁ => cases b <;> simp [mul, isFinite] at hf
  | zero s₁ =>
    cases b with
    | notANumber => simp [mul, isFinite] at hf
    | infinity => simp [mul, isFinite] at hf
    | zero s₂ => simp [mul, isFinite, Canonical, toReal]
    | finite s₂ m₂ e₂ h₂ => simp [mul, isFinite, Canonical, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber => simp [mul, isFinite] at hf
    | infinity => simp [mul, isFinite] at hf
    | zero s₂ => simp [mul, isFinite, Canonical, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      simp only [mul]
      obtain ⟨c, f, err⟩ := roundWithAccuracy_exact_error spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂)
        (Nat.mul_pos h₁ h₂) (mul_exponent_le spec m₁ m₂ e₁ e₂ h₁ h₂ ha hb)
      refine ⟨rfl, rfl, c, ?_⟩
      have hv : (s₁ * s₂).applyReal (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) =
          (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal := by
        rw [show ((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂) = (m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂) by
          push_cast; rw [zpow_add₀ (by norm_num)]; ring, Sign.applyReal_mul]
        rfl
      rw [hv] at err
      exact err.imp id And.left

/-- A finite unpacked float in canonical form survives packing and unpacking. -/
theorem unpack_pack_of_isFinite (spec : Format) (r : UnpackedFloat) (hc : Canonical spec r)
    (hf : (unpack spec (pack spec r)).isFinite) : unpack spec (pack spec r) = r := by
  cases r with
  | notANumber => simp [unpack_pack_notANumber, isFinite] at hf
  | infinity s => simp [unpack_pack_infinity, isFinite] at hf
  | zero s => exact unpack_pack_zero spec s
  | finite s m e hm =>
    by_cases ho : 2 ^ spec.exponentBits ≤
        (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1
    · simp [unpack_pack_overflow spec s m e hm ho, isFinite] at hf
    · exact unpack_pack_finite spec s m e hm hc ho

/-- Packing and unpacking keep infinities and `NaN`, so a finite result comes from a finite
float. -/
theorem isFinite_of_unpack_pack (spec : Format) (r : UnpackedFloat)
    (hf : (unpack spec (pack spec r)).isFinite) : r.isFinite := by
  cases r with
  | notANumber => simp [unpack_pack_notANumber, isFinite] at hf
  | infinity s => simp [unpack_pack_infinity, isFinite] at hf
  | zero s => rfl
  | finite s m e hm => rfl

end Float.Model.UnpackedFloat
