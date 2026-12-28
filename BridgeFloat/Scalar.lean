/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Float
public import BridgeFloat.Real.Hypot
public import BatteriesComplexFloat.ComplexFloat.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar helpers of `ComplexFloat`

Lemmas about the `Float` helpers that batteries-complex-float builds from bit patterns:

* `twoPow n` is `2 ^ n` for `-1022 ≤ n ≤ 1023`;
* `ldexp x n` is exact when `n ≥ 0` or the result is at least `2 ^ (-1022)`, and otherwise has
  relative error at most `2 ^ (-53)` or absolute error at most `2 ^ (-1074)`;
* `exponent? x` is `some e` with `2 ^ e ≤ |x| < 2 ^ (e + 1)` when `x` is finite and non-zero, and
  `none` otherwise.
-/

public section

open Float.Model Float.Model.UnpackedFloat BridgeFloat

namespace Float

/-- The biased exponent field of a bit pattern. -/
theorem toNat_exponentField (b : UInt64) :
    ((b >>> 52) &&& 0x7FF).toNat = (unpackExponent (spec := .binary64) b.toBitVec).toNat := by
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, unpackExponent, BitVec.extractLsb'_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 11

/-- The bit pattern of `twoPow n` unpacks to `2 ^ 52 * 2 ^ (n - 52)`. -/
theorem unpack_twoPow_bits (n : Int) (h1 : -1022 ≤ n) (h2 : n ≤ 1023) :
    UnpackedFloat.unpack .binary64 ((n + 1023).toNat.toUInt64 <<< 52).toBitVec =
      .finite .positive (2 ^ 52) (n - 52) (by decide) := by
  generalize hb : ((n + 1023).toNat.toUInt64 <<< 52).toBitVec = b
  have hk : b.toNat = (n + 1023).toNat * 2 ^ 52 := by
    subst hb
    simp [Nat.toUInt64, Nat.shiftLeft_eq]
    have : (n + 1023).toNat ≤ 2046 := by lia
    lia
  have hm : (unpackMantissa (spec := .binary64) b).toNat = 0 := by
    simp [unpackMantissa, hk]
  have he : (unpackExponent (spec := .binary64) b).toNat = (n + 1023).toNat := by
    simp [unpackExponent, hk, Nat.shiftRight_eq_div_pow]
    lia
  have hs : (unpackSign (spec := .binary64) b).toNat = 0 := by
    simp [unpackSign, hk, Nat.shiftRight_eq_div_pow]
    lia
  have hm0 : unpackMantissa (spec := .binary64) b = 0#_ := BitVec.eq_of_toNat_eq hm
  have he1 : unpackExponent (spec := .binary64) b ≠ -1#_ := by
    intro h; have := congrArg BitVec.toNat h; rw [he] at this; simp at this; lia
  have he0 : unpackExponent (spec := .binary64) b ≠ 0#_ := by
    intro h; have := congrArg BitVec.toNat h; rw [he] at this; simp at this; lia
  have hs0 : unpackSign (spec := .binary64) b = 0#_ := BitVec.eq_of_toNat_eq hs
  simp only [UnpackedFloat.unpack, he1, he0, ↓reduceIte, hm0, hs0, he]
  congr 1
  · simp [Format.exponentBias]; lia

/-- The unpacked model of `ofBits a` is the unpacked bit pattern. -/
theorem toModel_unpack_ofBits (a : UInt64) :
    (ofBits a).toModel.unpack = UnpackedFloat.unpack .binary64 a.toBitVec := by
  show (Float.Model.ofBits a).unpack = _
  rw [Float.Model.ofBits, toModel_unpack_pack, UnpackedFloat.unpack_pack_unpack]

/-- The unpacked model of `twoPow n`. -/
theorem toModel_unpack_twoPow (n : Int) (h1 : -1022 ≤ n) (h2 : n ≤ 1023) :
    (twoPow n).toModel.unpack = .finite .positive (2 ^ 52) (n - 52) (by decide) := by
  rw [twoPow, toModel_unpack_ofBits, unpack_twoPow_bits n h1 h2]

/-- `twoPow n` is `2 ^ n` for `-1022 ≤ n ≤ 1023`. -/
theorem toReal_twoPow (n : Int) (h1 : -1022 ≤ n) (h2 : n ≤ 1023) :
    (twoPow n).toReal = 2 ^ n := by
  rw [toReal_eq_toReal_unpack, toModel_unpack_twoPow n h1 h2, toReal_finite]
  simp [Sign.applyReal]
  rw [show (2:ℝ) ^ n = 2 ^ (52 : Int) * 2 ^ (n - 52) by rw [← zpow_add₀ two_ne_zero]; congr 1; lia]
  norm_num

/-- `twoPow n` is finite for `-1022 ≤ n ≤ 1023`. -/
theorem isFinite_twoPow (n : Int) (h1 : -1022 ≤ n) (h2 : n ≤ 1023) :
    (twoPow n).isFinite := by
  show (twoPow n).toModel.unpack.isFinite
  rw [toModel_unpack_twoPow n h1 h2]; rfl

/-- Multiplying by `twoPow k` is exact when `k ≥ 0` or the result is at least `2 ^ (-1022)`. -/
theorem toReal_mul_twoPow {x : Float} {k : Int} (h : (x * twoPow k).isFinite)
    (hk₁ : -1022 ≤ k) (hk₂ : k ≤ 1023) (hk : 0 ≤ k ∨ 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ k|) :
    (x * twoPow k).toReal = x.toReal * 2 ^ k :=
  toReal_mul_of_eq_two_zpow h (toReal_twoPow k hk₁ hk₂) hk

/-- Multiplying by `twoPow k` has relative error at most `2 ^ (-53)` or absolute error at most
`2 ^ (-1075)`. -/
theorem abs_toReal_mul_twoPow_sub_le {x : Float} {k : Int} (h : (x * twoPow k).isFinite)
    (hk₁ : -1022 ≤ k) (hk₂ : k ≤ 1023) :
    |(x * twoPow k).toReal - x.toReal * 2 ^ k| ≤ 2 ^ (-53 : Int) * |x.toReal * 2 ^ k| ∨
      |(x * twoPow k).toReal - x.toReal * 2 ^ k| ≤ 2 ^ (-1075 : Int) := by
  have := (abs_toReal_mul_sub_le x _ h).2.2
  rwa [toReal_twoPow k hk₁ hk₂] at this

/-- A product with `twoPow k` below `2 ^ (-1022)` has absolute error at most `2 ^ (-1075)`. -/
theorem abs_toReal_mul_twoPow_sub_le_of_lt {x : Float} {k : Int} (h : (x * twoPow k).isFinite)
    (hk₁ : -1022 ≤ k) (hk₂ : k ≤ 1023) (hs : |x.toReal * 2 ^ k| < 2 ^ (-1022 : Int)) :
    |(x * twoPow k).toReal - x.toReal * 2 ^ k| ≤ 2 ^ (-1075 : Int) := by
  rcases abs_toReal_mul_twoPow_sub_le h hk₁ hk₂ with h' | h'
  · refine h'.trans ?_
    calc (2 : ℝ) ^ (-53 : Int) * |x.toReal * 2 ^ k| ≤ 2 ^ (-53 : Int) * 2 ^ (-1022 : Int) := by
          gcongr
      _ = 2 ^ (-1075 : Int) := by rw [← zpow_add₀ two_ne_zero]; norm_num
  · exact h'

/-- `ldexp x n` is exact when `n ≥ 0` or the result is at least `2 ^ (-1022)`. -/
theorem toReal_ldexp {x : Float} {n : Int} (h : (ldexp x n).isFinite)
    (hn : 0 ≤ n ∨ 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ n|) :
    (ldexp x n).toReal = x.toReal * 2 ^ n := by
  unfold ldexp at h ⊢
  by_cases h₁ : n > 1023
  · simp only [h₁, ↓reduceIte] at h ⊢
    by_cases h₂ : n - 1023 > 1023
    · simp only [h₂, ↓reduceIte] at h ⊢
      have hx₂ := (isFinite_of_isFinite_mul h).1
      have hx₁ := (isFinite_of_isFinite_mul hx₂).1
      rw [toReal_mul_twoPow h (by lia) (by lia) (.inl (by lia)),
        toReal_mul_twoPow hx₂ (by lia) (by lia) (.inl (by lia)),
        toReal_mul_twoPow hx₁ (by lia) (by lia) (.inl (by lia)), mul_assoc, mul_assoc,
        two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]
      by_cases h₃ : n - 1023 - 1023 ≤ 1023
      · congr 2; lia
      · -- the result would overflow unless `x = 0`
        have hm : min (n - 1023 - 1023) 1023 = 1023 := by lia
        rw [hm]
        by_cases hx : x.toReal = 0
        · simp [hx]
        · exfalso
          rw [hm] at h
          have hr := abs_toReal_lt (x * twoPow 1023 * twoPow 1023 * twoPow 1023)
          rw [toReal_mul_twoPow h (by lia) (by lia) (.inl (by lia)),
            toReal_mul_twoPow hx₂ (by lia) (by lia) (.inl (by lia)),
            toReal_mul_twoPow hx₁ (by lia) (by lia) (.inl (by lia)), mul_assoc, mul_assoc,
            two_zpow_mul_two_zpow, two_zpow_mul_two_zpow, abs_mul,
            abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at hr
          have := le_abs_toReal x hx
          have : (2 : ℝ) ^ (1024 : Int) ≤ |x.toReal| * 2 ^ (1023 + (1023 + 1023) : Int) :=
            calc (2 : ℝ) ^ (1024 : Int) ≤ 2 ^ (-1074 : Int) * 2 ^ (1023 + (1023 + 1023) : Int) := by
                  rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              _ ≤ _ := by gcongr
          linarith
    · simp only [h₂, ↓reduceIte] at h ⊢
      have hx₁ := (isFinite_of_isFinite_mul h).1
      rw [toReal_mul_twoPow h (by lia) (by lia) (.inl (by lia)),
        toReal_mul_twoPow hx₁ (by lia) (by lia) (.inl (by lia)), mul_assoc,
        two_zpow_mul_two_zpow]
      congr 2; lia
  · simp only [h₁, ↓reduceIte] at h ⊢
    by_cases h₃ : n < -1022
    · simp only [h₃, ↓reduceIte] at h ⊢
      have hn' : 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ n| := hn.resolve_left (by lia)
      -- every intermediate product is at least the final one
      have hge : ∀ k : Int, n ≤ k → 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ k| := fun k hk => by
        refine hn'.trans ?_
        rw [abs_mul, abs_mul]; gcongr
        · norm_num
      by_cases h₄ : n + 969 < -1022
      · simp only [h₄, ↓reduceIte] at h ⊢
        have hx₂ := (isFinite_of_isFinite_mul h).1
        have hx₁ := (isFinite_of_isFinite_mul hx₂).1
        by_cases h₅ : -1022 ≤ n + 969 + 969
        · have hm : max (n + 969 + 969) (-1022) = n + 969 + 969 := by lia
          rw [hm] at h ⊢
          have e₁ : (x * twoPow (-969)).toReal = x.toReal * 2 ^ (-969 : Int) :=
            toReal_mul_twoPow hx₁ (by lia) (by lia) (.inr (hge _ (by lia)))
          have e₂ : (x * twoPow (-969) * twoPow (-969)).toReal =
              x.toReal * 2 ^ (-969 + -969 : Int) := by
            rw [toReal_mul_twoPow hx₂ (by lia) (by lia)
              (.inr (by rw [e₁, mul_assoc, two_zpow_mul_two_zpow]; exact hge _ (by lia))),
              e₁, mul_assoc, two_zpow_mul_two_zpow]
          rw [toReal_mul_twoPow h (by lia) (by lia)
              (.inr (by rw [e₂, mul_assoc, two_zpow_mul_two_zpow]; exact hge _ (by lia))),
            e₂, mul_assoc, two_zpow_mul_two_zpow]
          congr 2; lia
        · -- the result would be below `2 ^ (-1022)`
          exfalso
          have hr := abs_toReal_lt x
          have : |x.toReal * 2 ^ n| < 2 ^ (-1022 : Int) := by
            rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
            calc |x.toReal| * 2 ^ n < 2 ^ (1024 : Int) * 2 ^ n := by gcongr
              _ = 2 ^ (1024 + n) := two_zpow_mul_two_zpow _ _
              _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by lia)
          linarith
      · simp only [h₄, ↓reduceIte] at h ⊢
        have hx₁ := (isFinite_of_isFinite_mul h).1
        have e₁ : (x * twoPow (-969)).toReal = x.toReal * 2 ^ (-969 : Int) :=
          toReal_mul_twoPow hx₁ (by lia) (by lia) (.inr (hge _ (by lia)))
        rw [toReal_mul_twoPow h (by lia) (by lia)
            (.inr (by rw [e₁, mul_assoc, two_zpow_mul_two_zpow]; exact hge _ (by lia))),
          e₁, mul_assoc, two_zpow_mul_two_zpow]
        congr 2; lia
    · simp only [h₃, ↓reduceIte] at h ⊢
      exact toReal_mul_twoPow h (by lia) (by lia) hn

/-- The combined form of `abs_toReal_mul_twoPow_sub_le`. -/
theorem abs_toReal_mul_twoPow_sub_le' {x : Float} {k : Int} (h : (x * twoPow k).isFinite)
    (hk₁ : -1022 ≤ k) (hk₂ : k ≤ 1023) :
    |(x * twoPow k).toReal - x.toReal * 2 ^ k| ≤
      2 ^ (-53 : Int) * |x.toReal * 2 ^ k| + 2 ^ (-1075 : Int) := by
  rcases abs_toReal_mul_twoPow_sub_le h hk₁ hk₂ with h' | h'
  · linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : Int)]
  · linarith [abs_nonneg (x.toReal * 2 ^ k),
      mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : Int)).le
        (abs_nonneg (x.toReal * 2 ^ k))]

/-- Rounding `y * 2 ^ k`, for `y` within `a` of `b` and `k ≤ K`. -/
theorem abs_toReal_mul_twoPow_sub_le_of_near {y : Float} {k K : Int} {b a : ℝ}
    (h : (y * twoPow k).isFinite) (hk₁ : -1022 ≤ k) (hk₂ : k ≤ K) (hK : K ≤ 1023)
    (hab : |y.toReal - b| ≤ a) :
    |(y * twoPow k).toReal - b * 2 ^ k| ≤
      2 ^ (-53 : Int) * ((|b| + a) * 2 ^ K) + 2 ^ (-1075 : Int) + a * 2 ^ K := by
  have hr := abs_toReal_mul_twoPow_sub_le' h hk₁ (by lia)
  have ht : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) _
  have ht' : (2 : ℝ) ^ k ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hk₂
  have hy : |y.toReal| ≤ |b| + a := by
    have := abs_sub_abs_le_abs_sub y.toReal b; linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans hab
  have h₁ : |y.toReal * 2 ^ k| ≤ (|b| + a) * 2 ^ K := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul hy ht' ht.le (by positivity)
  have h₂ : |y.toReal * 2 ^ k - b * 2 ^ k| ≤ a * 2 ^ K := by
    rw [← sub_mul, abs_mul, abs_of_pos ht]
    exact mul_le_mul hab ht' ht.le ha
  have h₃ := abs_sub_le (y * twoPow k).toReal (y.toReal * 2 ^ k) (b * 2 ^ k)
  have h₄ : (2 : ℝ) ^ (-53 : Int) * |y.toReal * 2 ^ k| ≤
      2 ^ (-53 : Int) * ((|b| + a) * 2 ^ K) :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  linarith

/-- A bound on a multiple of a power of two. -/
theorem abs_mul_two_zpow_le {b B : ℝ} (k : Int) (hb : |b| ≤ B) :
    |b * 2 ^ k| ≤ B * 2 ^ k := by
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Arithmetic for `abs_toReal_ldexp_sub_le_aux₂`: the error after two rounding steps. -/
theorem ldexp_bound₁ {P B s t : ℝ} (ht : 0 < t) (hs : s ≤ 2 ^ (-54 : Int)) (hP : P * s = B)
    (hB : B ≤ 2 ^ (53 : Int) * t) :
    2 ^ (-53 : Int) * ((P + (2 ^ (-53 : Int) * P + t)) * s) + t + (2 ^ (-53 : Int) * P + t) * s ≤
      4 * t := by
  have : 2 ^ (-53 : Int) * ((P + (2 ^ (-53 : Int) * P + t)) * s) + t + (2 ^ (-53 : Int) * P + t) * s
      = 2 ^ (-53 : Int) * (P * s) + 2 ^ (-53 : Int) * 2 ^ (-53 : Int) * (P * s) +
        2 ^ (-53 : Int) * (t * s) + t + 2 ^ (-53 : Int) * (P * s) + t * s := by ring
  rw [this, hP]
  have : t * s ≤ t * 2 ^ (-54 : Int) := mul_le_mul_of_nonneg_left hs ht.le
  norm_num at *
  nlinarith

/-- Arithmetic for `abs_toReal_ldexp_sub_le_aux₂`: the final error. -/
theorem ldexp_bound₂ {B A s t : ℝ} (ht : 0 < t) (hB : B ≤ 2 ^ (53 : Int) * t)
    (hA : A ≤ 4 * t) (hs0 : 0 ≤ s) (hs : s ≤ 2 ^ (-54 : Int)) :
    2 ^ (-53 : Int) * ((B + A) * s) + t + A * s ≤ 2 * t := by
  have h₁ : (B + A) * s ≤ (2 ^ (53 : Int) * t + 4 * t) * 2 ^ (-54 : Int) := by gcongr
  have h₂ : A * s ≤ 4 * t * 2 ^ (-54 : Int) := by gcongr
  norm_num at *
  nlinarith

/-- Arithmetic for `abs_toReal_ldexp_sub_le_aux₂`: the final error, with the exponent
clamped. -/
theorem ldexp_bound₃ {B A s t : ℝ} (ht : 0 < t) (hB : B ≤ 2 ^ (53 : Int) * t)
    (hA : A ≤ 4 * t) (hs0 : 0 ≤ s) (hs : s ≤ 2 ^ (-60 : Int)) :
    2 ^ (-53 : Int) * ((B + A) * s) + t + A * s + 2 * (B * s) ≤ 2 * t := by
  have h₁ : (B + A) * s ≤ (2 ^ (53 : Int) * t + 4 * t) * 2 ^ (-60 : Int) := by gcongr
  have h₂ : A * s ≤ 4 * t * 2 ^ (-60 : Int) := by gcongr
  have h₃ : B * s ≤ 2 ^ (53 : Int) * t * 2 ^ (-60 : Int) := by gcongr
  norm_num at *
  nlinarith

/-- `ldexp x n` for `n + 969 < -1022`, when the first two steps are exact. -/
theorem abs_toReal_ldexp_sub_le_aux₁ {x : Float} {n : Int} (hn : n + 969 < -1022)
    (h : (x * twoPow (-969) * twoPow (-969) * twoPow (max (n + 969 + 969) (-1022))).isFinite)
    (hb : 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ (-969 + -969 : Int)|) :
    |(x * twoPow (-969) * twoPow (-969) * twoPow (max (n + 969 + 969) (-1022))).toReal -
        x.toReal * 2 ^ n| ≤ 2 ^ (-53 : Int) * |x.toReal * 2 ^ n| ∨
      |(x * twoPow (-969) * twoPow (-969) * twoPow (max (n + 969 + 969) (-1022))).toReal -
        x.toReal * 2 ^ n| ≤ 2 ^ (-1074 : Int) := by
  have hx₂ := (isFinite_of_isFinite_mul h).1
  have hx₁ := (isFinite_of_isFinite_mul hx₂).1
  have hbb : x.toReal * 2 ^ (-969 : Int) * 2 ^ (-969 : Int) =
      x.toReal * 2 ^ (-969 + -969 : Int) := by rw [mul_assoc, two_zpow_mul_two_zpow]
  have hb₁ : 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ (-969 : Int)| := by
    refine hb.trans ?_
    rw [abs_mul_two_zpow, abs_mul_two_zpow]; gcongr
    · norm_num
    · norm_num
  have e₁ := toReal_mul_twoPow hx₁ (by lia) (by lia) (.inr hb₁)
  have e₂ : (x * twoPow (-969) * twoPow (-969)).toReal = x.toReal * 2 ^ (-969 + -969 : Int) := by
    rw [toReal_mul_twoPow hx₂ (by lia) (by lia) (.inr (by rw [e₁, hbb]; exact hb)), e₁, hbb]
  have hη : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-1074 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_cases hc : -1022 ≤ n + 969 + 969
  · rw [max_eq_left hc] at h ⊢
    have := abs_toReal_mul_twoPow_sub_le h (by lia) (by lia)
    have hXe : x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (n + 969 + 969) = x.toReal * 2 ^ n := by
      rw [mul_assoc, two_zpow_mul_two_zpow]; congr 2; lia
    rw [e₂, hXe] at this
    exact this.imp_right (le_trans · hη)
  · right
    rw [max_eq_right (by lia)] at h ⊢
    have e₃ := abs_toReal_mul_twoPow_sub_le_of_near h le_rfl le_rfl (by norm_num)
      (b := x.toReal * 2 ^ (-969 + -969 : Int)) (a := 0) (by rw [e₂, sub_self, abs_zero])
    have h₅ := abs_sub_le (x * twoPow (-969) * twoPow (-969) * twoPow (-1022)).toReal
      (x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (-1022 : Int)) (x.toReal * 2 ^ n)
    have h₆ := abs_sub (x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (-1022 : Int)) (x.toReal * 2 ^ n)
    have hbX : |x.toReal * 2 ^ n| ≤ |x.toReal * 2 ^ (-969 + -969 : Int)| * 2 ^ (-1022 : Int) := by
      rw [abs_mul_two_zpow, abs_mul_two_zpow, mul_assoc, two_zpow_mul_two_zpow]
      gcongr
      · norm_num
      · lia
    rw [abs_mul_two_zpow] at h₆
    have hw : |x.toReal * 2 ^ (-969 + -969 : Int)| * 2 ^ (-1022 : Int) ≤ 2 ^ (-1080 : Int) := by
      have hx := abs_toReal_lt x
      rw [abs_mul_two_zpow]
      calc _ ≤ (2 : ℝ) ^ (1024 : Int) * 2 ^ (-969 + -969 : Int) * 2 ^ (-1022 : Int) := by gcongr
        _ = (2 : ℝ) ^ (1024 + (-969 + -969) + -1022 : Int) := by
          rw [two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize |x.toReal * 2 ^ (-969 + -969 : Int)| = B at e₃ hw h₆ hbX
    have hB : 0 ≤ B * 2 ^ (-1022 : Int) := le_trans (abs_nonneg _) hbX
    have hu : (2 : ℝ) ^ (-53 : Int) * ((B + 0) * 2 ^ (-1022 : Int)) ≤ B * 2 ^ (-1022 : Int) := by
      rw [add_zero]
      exact mul_le_of_le_one_left hB (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    have hc : (2 : ℝ) ^ (-1080 : Int) * 3 + 2 ^ (-1075 : Int) ≤ 2 ^ (-1074 : Int) := by
      rw [two_zpow_eq_mul (-1080) (-1075), two_zpow_eq_mul (-1074) (-1075)]
      have ht : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
      generalize (2 : ℝ) ^ (-1075 : Int) = t at ht ⊢
      norm_num; nlinarith
    nlinarith

/-- `ldexp x n` for `n + 969 < -1022`, when the first two steps may round. -/
theorem abs_toReal_ldexp_sub_le_aux₂ {x : Float} {n : Int} (hn : n + 969 < -1022)
    (h : (x * twoPow (-969) * twoPow (-969) * twoPow (max (n + 969 + 969) (-1022))).isFinite)
    (hb : |x.toReal * 2 ^ (-969 + -969 : Int)| < 2 ^ (-1022 : Int)) :
    |(x * twoPow (-969) * twoPow (-969) * twoPow (max (n + 969 + 969) (-1022))).toReal -
        x.toReal * 2 ^ n| ≤ 2 ^ (-1074 : Int) := by
  have hx₂ := (isFinite_of_isFinite_mul h).1
  have hx₁ := (isFinite_of_isFinite_mul hx₂).1
  have hbb : x.toReal * 2 ^ (-969 : Int) * 2 ^ (-969 : Int) =
      x.toReal * 2 ^ (-969 + -969 : Int) := by rw [mul_assoc, two_zpow_mul_two_zpow]
  have hP : |x.toReal * 2 ^ (-969 : Int)| * 2 ^ (-969 : Int) =
      |x.toReal * 2 ^ (-969 + -969 : Int)| := by rw [← abs_mul_two_zpow, hbb]
  have e₁ := abs_toReal_mul_twoPow_sub_le' hx₁ (by lia) (by lia)
  have e₂ := abs_toReal_mul_twoPow_sub_le_of_near hx₂ (by lia) le_rfl (by lia) e₁
  rw [hbb] at e₂
  have e₃ := abs_toReal_mul_twoPow_sub_le_of_near h (le_max_right _ _) le_rfl (by lia) e₂
  have ht : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
  have hB : |x.toReal * 2 ^ (-969 + -969 : Int)| ≤ 2 ^ (53 : Int) * 2 ^ (-1075 : Int) := by
    rw [two_zpow_mul_two_zpow]; exact hb.le
  have hA := ldexp_bound₁ ht (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hP hB
  have hA0 := (abs_nonneg _).trans e₂
  rw [show (2 : ℝ) ^ (-1074 : Int) = 2 * 2 ^ (-1075 : Int) by
    rw [two_zpow_eq_mul (-1074) (-1075)]; norm_num]
  by_cases hc : -1022 ≤ n + 969 + 969
  · rw [max_eq_left hc] at e₃
    have hXe : x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (n + 969 + 969) = x.toReal * 2 ^ n := by
      rw [mul_assoc, two_zpow_mul_two_zpow]; congr 2; lia
    rw [hXe] at e₃
    rw [max_eq_left hc]
    exact e₃.trans (ldexp_bound₂ ht hB hA (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by lia)))
  · have hm : max (n + 969 + 969) (-1022) = -1022 := max_eq_right (by lia)
    rw [hm] at e₃ ⊢
    have h₅ := abs_sub_le (x * twoPow (-969) * twoPow (-969) * twoPow (-1022)).toReal
      (x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (-1022 : Int)) (x.toReal * 2 ^ n)
    have h₆ := abs_sub (x.toReal * 2 ^ (-969 + -969 : Int) * 2 ^ (-1022 : Int)) (x.toReal * 2 ^ n)
    have hbX : |x.toReal * 2 ^ n| ≤ |x.toReal * 2 ^ (-969 + -969 : Int)| * 2 ^ (-1022 : Int) := by
      rw [abs_mul_two_zpow, abs_mul_two_zpow, mul_assoc, two_zpow_mul_two_zpow]
      gcongr
      · norm_num
      · lia
    rw [abs_mul_two_zpow] at h₆
    have := ldexp_bound₃ ht hB hA (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-1022 : Int) ≤ 2 ^ (-60 : Int))
    linarith

/-- A non-finite operand gives a non-finite `ldexp`. -/
theorem isFinite_of_isFinite_ldexp {x : Float} {n : Int} (h : (ldexp x n).isFinite) :
    x.isFinite := by
  unfold ldexp at h
  by_cases h₁ : n > 1023
  · simp only [h₁, ↓reduceIte] at h
    by_cases h₂ : n - 1023 > 1023
    · simp only [h₂, ↓reduceIte] at h
      exact (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul h).1).1).1
    · simp only [h₂, ↓reduceIte] at h
      exact (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul h).1).1
  · simp only [h₁, ↓reduceIte] at h
    by_cases h₃ : n < -1022
    · simp only [h₃, ↓reduceIte] at h
      by_cases h₄ : n + 969 < -1022
      · simp only [h₄, ↓reduceIte] at h
        exact (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul h).1).1).1
      · simp only [h₄, ↓reduceIte] at h
        exact (isFinite_of_isFinite_mul (isFinite_of_isFinite_mul h).1).1
    · simp only [h₃, ↓reduceIte] at h
      exact (isFinite_of_isFinite_mul h).1

/-- `ldexp x n` does not overflow when `|x * 2 ^ n| ≤ 2 ^ 1023`. -/
theorem isFinite_ldexp {x : Float} {n : Int} (hx : x.isFinite)
    (h : |x.toReal * 2 ^ n| ≤ 2 ^ (1023 : Int)) : (ldexp x n).isFinite := by
  have hp : ∀ k : Int, (0 : ℝ) < 2 ^ k := fun k => zpow_pos (by norm_num) k
  -- multiplying a float by `twoPow k` with `k ≤ -54` never overflows
  have hsmall : ∀ {y : Float} {k : Int}, y.isFinite → -1022 ≤ k → k ≤ -54 →
      (y * twoPow k).isFinite := fun {y k} hy hk₁ hk₂ => by
    refine isFinite_mul_of_abs_le hy (isFinite_twoPow k hk₁ (by lia)) ?_
    rw [toReal_twoPow k hk₁ (by lia), abs_mul_two_zpow]
    calc |y.toReal| * 2 ^ k ≤ 2 ^ (1024 : Int) * 2 ^ (-54 : Int) := by
          gcongr
          · exact (abs_toReal_lt y).le
          · norm_num
      _ ≤ _ := by rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- a step with `k ≥ 0` whose value is at most the final one
  have hbig : ∀ {y : Float} {k : Int}, y.isFinite → 0 ≤ k → k ≤ 1023 →
      |y.toReal * 2 ^ k| ≤ 2 ^ (1023 : Int) → (y * twoPow k).isFinite ∧
        (y * twoPow k).toReal = y.toReal * 2 ^ k := fun {y k} hy hk₁ hk₂ hb => by
    have hf : (y * twoPow k).isFinite := by
      refine isFinite_mul_of_abs_le hy (isFinite_twoPow k (by lia) hk₂) ?_
      rwa [toReal_twoPow k (by lia) hk₂]
    exact ⟨hf, toReal_mul_twoPow hf (by lia) hk₂ (.inl hk₁)⟩
  have hle : ∀ (k : Int), k ≤ n → |x.toReal * 2 ^ k| ≤ 2 ^ (1023 : Int) := fun k hk => by
    refine le_trans ?_ h
    rw [abs_mul_two_zpow, abs_mul_two_zpow]; gcongr; norm_num
  unfold ldexp
  by_cases h₁ : n > 1023
  · simp only [h₁, ↓reduceIte]
    obtain ⟨hf₁, e₁⟩ := hbig hx (by norm_num) le_rfl (hle 1023 (by lia))
    by_cases h₂ : n - 1023 > 1023
    · simp only [h₂, ↓reduceIte]
      obtain ⟨hf₂, e₂⟩ := hbig hf₁ (by norm_num) le_rfl
        (by rw [e₁, mul_assoc, two_zpow_mul_two_zpow]; exact hle _ (by lia))
      exact (hbig hf₂ (by lia) (min_le_right _ _)
        (by rw [e₂, e₁, mul_assoc, mul_assoc, two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]
            exact hle _ (by lia))).1
    · simp only [h₂, ↓reduceIte]
      exact (hbig hf₁ (by lia) (by lia)
        (by rw [e₁, mul_assoc, two_zpow_mul_two_zpow]; exact hle _ (by lia))).1
  · simp only [h₁, ↓reduceIte]
    by_cases h₃ : n < -1022
    · simp only [h₃, ↓reduceIte]
      have hf₁ := hsmall hx (by norm_num) (by norm_num) (k := -969)
      by_cases h₄ : n + 969 < -1022
      · simp only [h₄, ↓reduceIte]
        exact hsmall (hsmall hf₁ (by norm_num) (by norm_num)) (le_max_right _ _) (by lia)
      · simp only [h₄, ↓reduceIte]
        exact hsmall hf₁ (by lia) (by lia)
    · simp only [h₃, ↓reduceIte]
      refine isFinite_mul_of_abs_le hx (isFinite_twoPow n (by lia) (by lia)) ?_
      rwa [toReal_twoPow n (by lia) (by lia)]

/-- `ldexp x n` has relative error at most `2 ^ (-53)` or absolute error at most `2 ^ (-1074)`. -/
theorem abs_toReal_ldexp_sub_le {x : Float} {n : Int} (h : (ldexp x n).isFinite) :
    |(ldexp x n).toReal - x.toReal * 2 ^ n| ≤ 2 ^ (-53 : Int) * |x.toReal * 2 ^ n| ∨
      |(ldexp x n).toReal - x.toReal * 2 ^ n| ≤ 2 ^ (-1074 : Int) := by
  by_cases hex : 0 ≤ n ∨ 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ n|
  · left; rw [toReal_ldexp h hex, sub_self, abs_zero]; positivity
  have hn : n < 0 := by have := not_or.1 hex; lia
  have hη : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-1074 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold ldexp at h ⊢
  have h₁ : ¬ n > 1023 := by lia
  simp only [h₁, ↓reduceIte] at h ⊢
  by_cases h₃ : n < -1022
  · simp only [h₃, ↓reduceIte] at h ⊢
    by_cases h₄ : n + 969 < -1022
    · simp only [h₄, ↓reduceIte] at h ⊢
      by_cases hb : 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ (-969 + -969 : Int)|
      · exact abs_toReal_ldexp_sub_le_aux₁ h₄ h hb
      · exact .inr (abs_toReal_ldexp_sub_le_aux₂ h₄ h (lt_of_not_ge hb))
    · simp only [h₄, ↓reduceIte] at h ⊢
      have hx₁ := (isFinite_of_isFinite_mul h).1
      have hXe : x.toReal * 2 ^ n = x.toReal * 2 ^ (-969 : Int) * 2 ^ (n + 969) := by
        rw [mul_assoc, two_zpow_mul_two_zpow]; congr 2; lia
      by_cases hb : 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ (-969 : Int)|
      · have e₁ := toReal_mul_twoPow hx₁ (by lia) (by lia) (.inr hb)
        have := abs_toReal_mul_twoPow_sub_le h (by lia) (by lia)
        rw [e₁, ← hXe] at this
        exact this.imp_right (le_trans · hη)
      · right
        have e₁ := abs_toReal_mul_twoPow_sub_le_of_lt hx₁ (by lia) (by lia) (lt_of_not_ge hb)
        have := abs_toReal_mul_twoPow_sub_le_of_near h (by lia) (by lia : n + 969 ≤ -54)
          (by lia) e₁
        rw [← hXe] at this
        refine this.trans ?_
        calc _ ≤ (2 : ℝ) ^ (-53 : Int) * ((2 ^ (-1022 : Int) + 2 ^ (-1075 : Int)) *
                2 ^ (-54 : Int)) + 2 ^ (-1075 : Int) + 2 ^ (-1075 : Int) * 2 ^ (-54 : Int) := by
              gcongr; exact (lt_of_not_ge hb).le
          _ ≤ _ := by
              rw [two_zpow_eq_mul (-1022) (-1075), two_zpow_eq_mul (-1074) (-1075)]
              have ht : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
              generalize (2 : ℝ) ^ (-1075 : Int) = t at ht ⊢
              norm_num; nlinarith
  · simp only [h₃, ↓reduceIte] at h ⊢
    exact (abs_toReal_mul_twoPow_sub_le h (by lia) (by lia)).imp_right (le_trans · hη)

/-- The exponent field of a float, read from its bits as `exponent?` does. -/
theorem exponentField_eq (x : Float) :
    ((x.toBits >>> 52) &&& 0x7FF).toNat =
      (unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec).toNat :=
  toNat_exponentField _

/-- A float whose exponent field is neither `0` nor all ones is `(2 ^ 52 + f) * 2 ^ (E - 1075)`:
it lies in `[2 ^ (E - 1023), 2 ^ (E - 1022))`. -/
theorem abs_toReal_of_normal {x : Float} (h₁ : ((x.toBits >>> 52) &&& 0x7FF) ≠ 0x7FF)
    (h₀ : ((x.toBits >>> 52) &&& 0x7FF) ≠ 0) :
    x.isFinite ∧
      (2 : ℝ) ^ (((x.toBits >>> 52) &&& 0x7FF).toNat - 1023 : Int) ≤ |x.toReal| ∧
      |x.toReal| < (2 : ℝ) ^ (((x.toBits >>> 52) &&& 0x7FF).toNat - 1023 + 1 : Int) := by
  have hE := exponentField_eq x
  have h₁' : unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec ≠ -1#_ := by
    intro h; apply h₁; apply UInt64.toNat_inj.1; rw [hE, h]; rfl
  have h₀' : unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec ≠ 0#_ := by
    intro h; apply h₀; apply UInt64.toNat_inj.1; rw [hE, h]; rfl
  obtain ⟨hf, hv⟩ := unpack_normal _ h₁' h₀'
  have hM := (unpackMantissa (spec := .binary64) x.toModel.toBits.toBitVec).isLt
  have hbias : (Format.binary64.exponentBias : Int) = 1023 := rfl
  have hmbw : Format.binary64.mantissaBitsWithoutImplicit = 52 := rfl
  have hu : x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toModel.toBits.toBitVec := rfl
  have hf' : x.isFinite := by change x.toModel.unpack.isFinite; rw [hu]; exact hf
  rw [toReal_eq_toReal_unpack, hu, hv, hE]
  generalize (unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec).toNat = E
  generalize (unpackMantissa (spec := .binary64) x.toModel.toBits.toBitVec).toNat = M at hM ⊢
  simp only [hbias] at hM ⊢
  have hsplit : ∀ k : Int, (2 : ℝ) ^ ((E : Int) - 1023 + k) =
      2 ^ (52 + k) * 2 ^ ((E : Int) - (1023 + 52)) := fun k => by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  refine ⟨hf', ?_, ?_⟩
  · have := hsplit 0
    rw [add_zero, add_zero] at this
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (52 : Int) = (52 : Nat) from rfl, zpow_natCast]
    exact_mod_cast Nat.le_add_left _ _
  · rw [hsplit 1]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [show (52 + 1 : Int) = (53 : Nat) by norm_num, zpow_natCast]
    exact_mod_cast (show M + 2 ^ 52 < 2 ^ 53 by lia)

/-- The exponent field is all ones exactly when the unpacked exponent bits are. -/
theorem unpackExponent_eq_allOnes_iff (x : Float) :
    ((x.toBits >>> 52) &&& 0x7FF) = 0x7FF ↔
      unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = -1#_ := by
  rw [← UInt64.toNat_inj, exponentField_eq, ← BitVec.toNat_inj]; rfl

/-- The exponent field is `0` exactly when the unpacked exponent bits are. -/
theorem unpackExponent_eq_zero_iff (x : Float) :
    ((x.toBits >>> 52) &&& 0x7FF) = 0 ↔
      unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = 0#_ := by
  rw [← UInt64.toNat_inj, exponentField_eq, ← BitVec.toNat_inj]; rfl

/-- A float whose exponent field is all ones is infinite or `NaN`. -/
theorem isFinite_iff_exponentField_ne (x : Float) :
    x.isFinite ↔ ((x.toBits >>> 52) &&& 0x7FF) ≠ 0x7FF := by
  have hu : x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toModel.toBits.toBitVec := rfl
  change x.toModel.unpack.isFinite ↔ _
  rw [hu, ne_eq, unpackExponent_eq_allOnes_iff]
  by_cases h : unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = -1#_
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte]
    split <;> simp [UnpackedFloat.isFinite]
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte, not_false_eq_true, iff_true]
    split
    · split <;> rfl
    · rfl

/-- A float whose exponent field is `0` is zero or subnormal: below `2 ^ (-1022)`. -/
theorem abs_toReal_lt_of_exponentField_eq_zero {x : Float}
    (h : ((x.toBits >>> 52) &&& 0x7FF) = 0) : |x.toReal| < 2 ^ (-1022 : Int) := by
  have hu : x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toModel.toBits.toBitVec := rfl
  rw [unpackExponent_eq_zero_iff] at h
  have h₁ : ¬ ((0#11 : BitVec 11) = -1#11) := by decide
  rw [toReal_eq_toReal_unpack, hu]
  simp only [UnpackedFloat.unpack, h, h₁, ↓reduceIte]
  split
  · simp [UnpackedFloat.toReal]
  · rw [toReal_finite, Sign.abs_applyReal, abs_of_nonneg (by positivity)]
    have hM := (unpackMantissa (spec := .binary64) x.toModel.toBits.toBitVec).isLt
    have hb : ((0#Format.binary64.exponentBits).toNat : Int) -
        (Format.binary64.exponentBias + Format.binary64.mantissaBitsWithoutImplicit) + 1 =
        -1074 := rfl
    rw [hb]
    generalize (unpackMantissa (spec := .binary64) x.toModel.toBits.toBitVec).toNat = M at hM ⊢
    have hM' : (M : ℝ) < 2 ^ (52 : Int) := by
      rw [show (52 : Int) = (52 : Nat) from rfl, zpow_natCast]; exact_mod_cast hM
    calc (M : ℝ) * 2 ^ (-1074 : Int) < 2 ^ (52 : Int) * 2 ^ (-1074 : Int) := by gcongr
      _ = 2 ^ (-1022 : Int) := by rw [← zpow_add₀ two_ne_zero]; norm_num

/-- `exponent? x = some e` exactly when `x` is finite and non-zero, and then
`2 ^ e ≤ |x| < 2 ^ (e + 1)`. -/
theorem exponent?_eq_some {x : Float} {e : Int} (h : x.exponent? = some e) :
    x.isFinite ∧ 2 ^ e ≤ |x.toReal| ∧ |x.toReal| < 2 ^ (e + 1) := by
  unfold exponent? at h
  by_cases h₁ : ((x.toBits >>> 52) &&& 0x7FF) = 0x7FF
  · simp [h₁] at h
  have hx : x.isFinite := (isFinite_iff_exponentField_ne x).2 h₁
  by_cases h₀ : ((x.toBits >>> 52) &&& 0x7FF) = 0
  · simp only [h₀, beq_self_eq_true, ↓reduceIte] at h
    have h₁' : ((0 : UInt64) == 0x7FF) = false := by decide
    simp only [h₁', Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : (x == 0) = true
    · simp [hz] at h
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hx0 : x.toReal ≠ 0 := fun h' => hz ((beq_zero_iff hx).2 h')
    have hs := abs_toReal_lt_of_exponentField_eq_zero h₀
    have hl := le_abs_toReal x hx0
    have hp : (0 : ℝ) < 2 ^ (54 : Int) := by positivity
    have hyf : (x * twoPow 54).isFinite := by
      refine isFinite_mul_of_abs_le hx (isFinite_twoPow 54 (by norm_num) (by norm_num)) ?_
      rw [toReal_twoPow 54 (by norm_num) (by norm_num), abs_mul, abs_of_pos hp]
      calc |x.toReal| * 2 ^ (54 : Int) ≤ 2 ^ (-1022 : Int) * 2 ^ (54 : Int) := by gcongr
        _ = 2 ^ (-1022 + 54 : Int) := by rw [zpow_add₀ two_ne_zero]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hy := toReal_mul_twoPow hyf (by norm_num) (by norm_num) (.inl (by norm_num))
    have hyl : 2 ^ (-1022 : Int) ≤ |(x * twoPow 54).toReal| := by
      rw [hy, abs_mul, abs_of_pos hp]
      calc (2 : ℝ) ^ (-1022 : Int) ≤ 2 ^ (-1074 + 54 : Int) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ (-1074 : Int) * 2 ^ (54 : Int) := by rw [zpow_add₀ two_ne_zero]
        _ ≤ _ := by gcongr
    have hy₁ := (isFinite_iff_exponentField_ne _).1 hyf
    have hy₀ : (((x * twoPow 54).toBits >>> 52) &&& 0x7FF) ≠ 0 := fun h' =>
      absurd (abs_toReal_lt_of_exponentField_eq_zero h') (not_lt.2 hyl)
    obtain ⟨-, hlo, hhi⟩ := abs_toReal_of_normal hy₁ hy₀
    subst h
    rw [hy, abs_mul, abs_of_pos hp] at hlo hhi
    generalize (((x * twoPow 54).toBits >>> 52) &&& 0x7FF).toNat = F at hlo hhi ⊢
    have hsplit : ∀ k : Int, (2 : ℝ) ^ ((F : Int) - 1023 + k) =
        2 ^ ((F : Int) - 1077 + k) * 2 ^ (54 : Int) := fun k => by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    refine ⟨hx, ?_, ?_⟩
    · have := hsplit 0
      simp only [add_zero] at this
      rw [this] at hlo
      exact le_of_mul_le_mul_right hlo hp
    · rw [hsplit 1] at hhi
      exact lt_of_mul_lt_mul_right hhi hp.le
  · have := abs_toReal_of_normal h₁ h₀
    simp [h₁, h₀] at h
    subst h
    exact this

/-- A finite non-zero float has an exponent. -/
theorem exists_exponent?_eq_some {x : Float} (hx : x.isFinite) (h0 : x.toReal ≠ 0) :
    ∃ e, x.exponent? = some e := by
  have h₁ := (isFinite_iff_exponentField_ne x).1 hx
  have hz : (x == 0) = false := by
    rw [Bool.eq_false_iff]; exact fun h' => h0 ((beq_zero_iff hx).1 h')
  unfold exponent?
  by_cases h₀ : ((x.toBits >>> 52) &&& 0x7FF) = 0
  · simp [h₀, hz]
  · simp [h₁, h₀]

/-- `exponent? x = none` exactly when `x` is infinite, `NaN` or zero. -/
theorem exponent?_eq_none_iff {x : Float} :
    x.exponent? = none ↔ ¬ x.isFinite ∨ x.toReal = 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨e, he⟩ := exists_exponent?_eq_some h'.1 h'.2
    rw [h] at he; cases he
  · intro h
    cases he : x.exponent? with
    | none => rfl
    | some e =>
      obtain ⟨hx, hl, -⟩ := exponent?_eq_some he
      rcases h with h | h
      · exact absurd hx h
      · rw [h, abs_zero] at hl; exact absurd hl (not_le.2 (zpow_pos (by norm_num) _))

/-- `ldexp x n` is within `2 ^ (-1074)` of `x * 2 ^ n`. -/
theorem abs_toReal_ldexp_sub_le' {x : Float} {n : Int} (h : (ldexp x n).isFinite) :
    |(ldexp x n).toReal - x.toReal * 2 ^ n| ≤ 2 ^ (-1074 : Int) := by
  by_cases hex : 0 ≤ n ∨ 2 ^ (-1022 : Int) ≤ |x.toReal * 2 ^ n|
  · rw [toReal_ldexp h hex, sub_self, abs_zero]; positivity
  have hX : |x.toReal * 2 ^ n| < 2 ^ (-1022 : Int) := lt_of_not_ge (not_or.1 hex).2
  rcases abs_toReal_ldexp_sub_le h with h' | h'
  · refine h'.trans ?_
    calc (2 : ℝ) ^ (-53 : Int) * |x.toReal * 2 ^ n| ≤ 2 ^ (-53 : Int) * 2 ^ (-1022 : Int) := by
          gcongr
      _ ≤ _ := by
          rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact h'


/-- The literal `2` is `2`. -/
theorem toReal_two : (2 : Float).toReal = 2 := by
  rw [show (2 : Float) = twoPow 1 from rfl, toReal_twoPow 1 (by norm_num) (by norm_num)]
  norm_num

/-- `hypotCore a b` is within `1.6 u` of `√(a ^ 2 + b ^ 2)` when `0 ≤ b ≤ a` and
`2 ^ (-507) ≤ a ≤ 2 ^ 500`. -/
theorem abs_hypotCore_sub_le {a b : Float} (h : (hypotCore a b).isFinite) (hb : 0 ≤ b.toReal)
    (hba : b.toReal ≤ a.toReal) (ha₁ : 2 ^ (-507 : Int) ≤ a.toReal)
    (ha₂ : a.toReal ≤ 2 ^ (500 : Int)) :
    |(hypotCore a b).toReal - √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
      8 / 5 * (2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal)) := by
  simp only [hypotCore] at h ⊢
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 1048576 := by
    rw [show (1 / 1048576 : ℝ) = 2 ^ (-20 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ha0 : 0 ≤ a.toReal := hb.trans hba
  -- `η` is tiny next to `a` and `a ^ 2`
  have hη₁ : 2 ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) * (a.toReal * a.toReal) / 256 := by
    have h1 : (2 : ℝ) ^ (-1075 : Int) * 256 ≤
        2 ^ (-53 : Int) * (2 ^ (-507 : Int) * 2 ^ (-507 : Int)) := by
      rw [show (256 : ℝ) = 2 ^ (8 : Int) by norm_num, two_zpow_mul_two_zpow,
        two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 := mul_le_mul ha₁ ha₁ (by positivity) ha0
    have h3 := mul_le_mul_of_nonneg_left h2 hu
    rw [le_div_iff₀ (by norm_num)]
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (-53 : Int) * (2 ^ (-507 : Int) * 2 ^ (-507 : Int)) = c at *
    linarith
  have hη₂ : 2 ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) * a.toReal / 256 := by
    have h1 : (2 : ℝ) ^ (-1075 : Int) * 256 ≤ 2 ^ (-53 : Int) * 2 ^ (-507 : Int) := by
      rw [show (256 : ℝ) = 2 ^ (8 : Int) by norm_num, two_zpow_mul_two_zpow,
        two_zpow_mul_two_zpow]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left ha₁ hu
    rw [le_div_iff₀ (by norm_num)]
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (-53 : Int) * 2 ^ (-507 : Int) = c at *
    linarith
  -- the square root
  obtain ⟨fH, fy, e₁₄⟩ := abs_toReal_sub_sub_le _ _ h
  obtain ⟨fq, hq0, e₃⟩ := abs_toReal_sqrt_sub_le _ fH
  obtain ⟨-, -, fs, e₂⟩ := abs_toReal_fma_sub_le _ _ _ fq
  obtain ⟨-, -, e₁⟩ := abs_toReal_mul_sub_le _ _ fs
  have e₁' := abs_le_add_of_or hu hη e₁
  have e₂' := abs_le_add_of_or hu hη e₂
  rw [abs_mul_self] at e₁'
  have e₃' : |(sqrt (Float.fma a a (b * b))).toReal - √(Float.fma a a (b * b)).toReal| ≤
      2 ^ (-53 : Int) * √(Float.fma a a (b * b)).toReal + 2 ^ (-1075 : Int) := by
    rcases e₃ with e | e
    · linarith
    · have := mul_nonneg hu (Real.sqrt_nonneg (Float.fma a a (b * b)).toReal); linarith
  have hA := abs_hypot_sqrt_sub_le hu hu1 hb hba hη hη₁ hη₂ e₁' e₂' hq0 e₃'
  simp only [mulErr] at fy e₁₄ ⊢
  generalize sqrt (Float.fma a a (b * b)) = H at *
  have hr0 : 0 ≤ √(a.toReal * a.toReal + b.toReal * b.toReal) := Real.sqrt_nonneg _
  have hra : a.toReal ≤ √(a.toReal * a.toReal + b.toReal * b.toReal) :=
    Real.le_sqrt_of_sq_le (by linarith only [mul_self_nonneg b.toReal, sq a.toReal])
  have hr2 : √(a.toReal * a.toReal + b.toReal * b.toReal) *
      √(a.toReal * a.toReal + b.toReal * b.toReal) = a.toReal * a.toReal + b.toReal * b.toReal :=
    Real.mul_self_sqrt (by positivity)
  have hr2a : √(a.toReal * a.toReal + b.toReal * b.toReal) ≤ 2 * a.toReal := by
    calc √(a.toReal * a.toReal + b.toReal * b.toReal)
        ≤ √((2 * a.toReal) * (2 * a.toReal)) := Real.sqrt_le_sqrt (by
          have := mul_le_mul hba hba hb ha0
          linarith only [this, mul_self_nonneg a.toReal])
      _ = 2 * a.toReal := Real.sqrt_mul_self (by linarith)
  generalize √(a.toReal * a.toReal + b.toReal * b.toReal) = r at *
  -- the denominator `2 H` is finite
  have hH2 : |2 * H.toReal| ≤ 2 ^ (1023 : Int) := by
    have hu4 : 4 * 2 ^ (-53 : Int) * r ≤ r := by
      have := mul_le_mul_of_nonneg_right hu1 hr0
      generalize (2 : ℝ) ^ (-53 : Int) = u at this ⊢
      linarith only [this, hr0]
    have hm : (2 : ℝ) ^ (500 : Int) * 8 ≤ 2 ^ (1023 : Int) := by
      rw [show (8 : ℝ) = 2 ^ (3 : Int) by norm_num, two_zpow_mul_two_zpow]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le] at hA ⊢
    generalize (2 : ℝ) ^ (500 : Int) = M at *
    generalize (2 : ℝ) ^ (1023 : Int) = T at *
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    constructor <;> nlinarith
  have fd : (2 * H).isFinite := isFinite_mul_of_abs_le (by decide) fH (by rwa [toReal_two])
  obtain ⟨fx, -, e₁₃⟩ := abs_toReal_div_sub_le _ _ fy fd
  obtain ⟨-, -, e₁₂⟩ := abs_toReal_mul_sub_le _ _ fd
  rw [toReal_two] at e₁₂
  obtain ⟨f₃, fea, e₁₁⟩ := abs_toReal_sub_sub_le _ _ fx
  obtain ⟨f₂, feh, e₁₀⟩ := abs_toReal_add_sub_le _ _ f₃
  obtain ⟨-, -, f₁, e₇⟩ := abs_toReal_fma_sub_le _ _ _ f₂
  obtain ⟨fhh, faa, e₆⟩ := abs_toReal_sub_sub_le _ _ f₁
  obtain ⟨-, -, e₄⟩ := abs_toReal_mul_sub_le _ _ fhh
  obtain ⟨-, -, e₅⟩ := abs_toReal_mul_sub_le _ _ faa
  obtain ⟨-, -, -, e₈⟩ := abs_toReal_fma_sub_le _ _ _ feh
  obtain ⟨-, -, -, e₉⟩ := abs_toReal_fma_sub_le _ _ _ fea
  simp only [toReal_neg] at e₇ e₈ e₉
  have e₄' := abs_le_add_of_or hu hη e₄
  have e₅' := abs_le_add_of_or hu hη e₅
  rw [abs_mul_self] at e₄' e₅'
  have hB := abs_hypot_corr_sub_le hu hu1 hη hr0 hr2 ?_ hA e₄' e₅' e₆
    (abs_le_add_of_or hu hη e₇) (abs_le_add_of_or hu hη e₈) (abs_le_add_of_or hu hη e₉) e₁₀ e₁₁
  · have hr : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) ha₁) hra
    have hηr₁ : 2 ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) * (r * r) / 256 := hη₁.trans (by
      have := mul_le_mul hra hra ha0 hr0
      gcongr)
    have hηr₂ : 2 ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) * r / 256 := hη₂.trans (by gcongr)
    exact abs_hypot_final_sub_le hu hu1 hη hr hηr₁ hηr₂ hA hB (abs_le_add_of_or hu hη e₁₂)
      (abs_le_add_of_or hu hη e₁₃) e₁₄
  · exact hη₁.trans (by
      have := mul_le_mul hra hra ha0 hr0
      gcongr)

/-- `√((a t) ^ 2 + (b t) ^ 2) = √(a ^ 2 + b ^ 2) t` for `t ≥ 0`. -/
theorem sqrt_mul_self_add_mul_self_mul {a b t : ℝ} (ht : 0 ≤ t) :
    √(a * t * (a * t) + b * t * (b * t)) = √(a * a + b * b) * t := by
  rw [show a * t * (a * t) + b * t * (b * t) = (a * a + b * b) * (t * t) by ring,
    Real.sqrt_mul (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)), Real.sqrt_mul_self ht]

/-- `hypot` for `a > 2 ^ 500`: the operands are scaled down by `2 ^ 600`. -/
theorem abs_hypot_down_sub_le {a b : Float} (ha : a.isFinite) (hbf : b.isFinite)
    (hb : 0 ≤ b.toReal) (hba : b.toReal ≤ a.toReal) (ha5 : 2 ^ (500 : Int) < a.toReal)
    (h : (hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600).isFinite) :
    |(hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600).toReal -
        √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
      2 * (2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal)) +
        2 ^ (-1074 : Int) := by
  have ht : (0 : ℝ) < 2 ^ (-600 : Int) := by positivity
  have hT : (0 : ℝ) < 2 ^ (600 : Int) := by positivity
  have htT : (2 : ℝ) ^ (-600 : Int) * 2 ^ (600 : Int) = 1 := by
    rw [two_zpow_mul_two_zpow]; norm_num
  have ha0 : 0 ≤ a.toReal := hb.trans hba
  have hlt := abs_toReal_lt a
  rw [abs_of_nonneg ha0] at hlt
  -- the scaled operands
  have hat_lo : 2 ^ (-1022 : Int) ≤ a.toReal * 2 ^ (-600 : Int) := by
    have : (2 : ℝ) ^ (-1022 : Int) ≤ 2 ^ (500 : Int) * 2 ^ (-600 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right ha5.le ht.le)
  have hat_lo' : 2 ^ (-507 : Int) ≤ a.toReal * 2 ^ (-600 : Int) := by
    have : (2 : ℝ) ^ (-507 : Int) ≤ 2 ^ (500 : Int) * 2 ^ (-600 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right ha5.le ht.le)
  have hat_hi : a.toReal * 2 ^ (-600 : Int) ≤ 2 ^ (500 : Int) := by
    have : (2 : ℝ) ^ (1024 : Int) * 2 ^ (-600 : Int) ≤ 2 ^ (500 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hlt.le ht.le).trans this
  have h500 : (2 : ℝ) ^ (500 : Int) ≤ 2 ^ (1023 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fa : (a * twoPow (-600)).isFinite := isFinite_mul_of_abs_le ha
    (isFinite_twoPow _ (by norm_num) (by norm_num))
    (by rw [toReal_twoPow _ (by norm_num) (by norm_num), abs_of_nonneg (by positivity)]
        exact hat_hi.trans h500)
  have ea : (a * twoPow (-600)).toReal = a.toReal * 2 ^ (-600 : Int) :=
    toReal_mul_twoPow fa (by norm_num) (by norm_num)
      (.inr (by rw [abs_of_nonneg (by positivity)]; exact hat_lo))
  have hbt : b.toReal * 2 ^ (-600 : Int) ≤ a.toReal * 2 ^ (-600 : Int) :=
    mul_le_mul_of_nonneg_right hba ht.le
  have hbt0 : 0 ≤ b.toReal * 2 ^ (-600 : Int) := by positivity
  have fb : (b * twoPow (-600)).isFinite := isFinite_mul_of_abs_le hbf
    (isFinite_twoPow _ (by norm_num) (by norm_num))
    (by rw [toReal_twoPow _ (by norm_num) (by norm_num), abs_of_nonneg hbt0]
        exact (hbt.trans hat_hi).trans h500)
  -- `b * 2 ^ (-600)` is exact or within `η` of a subnormal value
  have hη : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
  have hηε : (2 : ℝ) ^ (-1075 : Int) < 2 ^ (-1074 : Int) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hb' : 0 ≤ (b * twoPow (-600)).toReal ∧ (b * twoPow (-600)).toReal ≤ a.toReal * 2 ^ (-600 : Int)
      ∧ |(b * twoPow (-600)).toReal - b.toReal * 2 ^ (-600 : Int)| ≤ 2 ^ (-1075 : Int) := by
    by_cases hex : 2 ^ (-1022 : Int) ≤ b.toReal * 2 ^ (-600 : Int)
    · have := toReal_mul_twoPow fb (by norm_num) (by norm_num)
        (.inr (by rw [abs_of_nonneg hbt0]; exact hex))
      rw [this, sub_self, abs_zero]; exact ⟨hbt0, hbt, hη.le⟩
    · have hs : |b.toReal * 2 ^ (-600 : Int)| < 2 ^ (-1022 : Int) := by
        rw [abs_of_nonneg hbt0]; exact lt_of_not_ge hex
      have e := abs_toReal_mul_twoPow_sub_le_of_lt fb (by norm_num) (by norm_num) hs
      obtain ⟨el, er⟩ := abs_le.1 e
      refine ⟨?_, ?_, e⟩
      · by_contra hneg
        have := le_abs_toReal _ (ne_of_lt (lt_of_not_ge hneg))
        rw [abs_of_neg (lt_of_not_ge hneg)] at this
        linarith
      · have h1 : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-1022 : Int) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : 2 * (2 : ℝ) ^ (-1022 : Int) ≤ a.toReal * 2 ^ (-600 : Int) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right ha5.le ht.le)
          rw [two_zpow_mul_two_zpow, show (2 : ℝ) * 2 ^ (-1022 : Int) = 2 ^ (1 + -1022 : Int) by
            rw [← two_zpow_mul_two_zpow]; norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h3 : (b * twoPow (-600)).toReal < 2 ^ (-1022 : Int) + 2 ^ (-1075 : Int) := by
          rw [abs_of_nonneg hbt0] at hs; linarith
        generalize (2 : ℝ) ^ (-1022 : Int) = m at *
        generalize (2 : ℝ) ^ (-1075 : Int) = η at *
        linarith
  obtain ⟨hB0, hBA, hBe⟩ := hb'
  have fc := (isFinite_of_isFinite_mul h).1
  have hC := abs_hypotCore_sub_le fc hB0 (by rw [ea]; exact hBA) (by rw [ea]; exact hat_lo')
    (by rw [ea]; exact hat_hi)
  rw [ea] at hC
  have eres := toReal_mul_twoPow h (by norm_num) (by norm_num) (.inl (by norm_num))
  rw [eres]
  have hL := abs_sqrt_add_mul_self_sub_le (s := (b * twoPow (-600)).toReal)
    (t := b.toReal * 2 ^ (-600 : Int)) (mul_self_nonneg (a.toReal * 2 ^ (-600 : Int)))
  rw [sqrt_mul_self_add_mul_self_mul ht.le] at hL
  have hra : a.toReal ≤ √(a.toReal * a.toReal + b.toReal * b.toReal) :=
    Real.le_sqrt_of_sq_le (by linarith only [mul_self_nonneg b.toReal, sq a.toReal])
  have hnum : 8 * (2 ^ (-1075 : Int) * 2 ^ (600 : Int)) ≤ (2 : ℝ) ^ (-53 : Int) * 2 ^ (500 : Int) := by
    rw [show (8 : ℝ) = 2 ^ (3 : Int) by norm_num, two_zpow_mul_two_zpow, two_zpow_mul_two_zpow,
      two_zpow_mul_two_zpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-53 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hu5 := mul_le_mul_of_nonneg_left (ha5.le.trans hra) hu
  generalize √(a.toReal * a.toReal + b.toReal * b.toReal) = r at *
  generalize √(a.toReal * 2 ^ (-600 : Int) * (a.toReal * 2 ^ (-600 : Int)) +
    (b * twoPow (-600)).toReal * (b * twoPow (-600)).toReal) = r' at *
  generalize (hypotCore (a * twoPow (-600)) (b * twoPow (-600))).toReal = c at *
  have e : c * 2 ^ (600 : Int) - r = (c - r * 2 ^ (-600 : Int)) * 2 ^ (600 : Int) := by
    rw [sub_mul, mul_assoc r, htT, mul_one]
  rw [e, abs_mul, abs_of_pos hT]
  have hL' := hL.trans hBe
  obtain ⟨hLl, hLr⟩ := abs_le.1 hL'
  have k1 : |c - r * 2 ^ (-600 : Int)| ≤
      8 / 5 * (2 ^ (-53 : Int) * (r * 2 ^ (-600 : Int))) +
        (8 / 5 * 2 ^ (-53 : Int) + 1) * 2 ^ (-1075 : Int) := by
    have := abs_sub_le c r' (r * 2 ^ (-600 : Int))
    have := mul_le_mul_of_nonneg_left hLr (by positivity : (0 : ℝ) ≤ 8 / 5 * 2 ^ (-53 : Int))
    clear hnum hu5 h500 hlt hat_lo hat_lo' hat_hi hηε
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize r * 2 ^ (-600 : Int) = rt at *
    linarith
  have k2 := mul_le_mul_of_nonneg_right k1 hT.le
  have hr0 : 0 ≤ r := (le_of_lt (lt_of_le_of_lt (by positivity) ha5)).trans (by
    have := hra; linarith)
  generalize (2 : ℝ) ^ (-600 : Int) = t at *
  generalize (2 : ℝ) ^ (600 : Int) = T at *
  generalize (2 : ℝ) ^ (-53 : Int) = u at *
  generalize (2 : ℝ) ^ (-1075 : Int) = η at *
  generalize (2 : ℝ) ^ (500 : Int) = M at *
  generalize (2 : ℝ) ^ (-1074 : Int) = ε at *
  have : 8 / 5 * (u * (r * t)) * T = 8 / 5 * (u * r) := by
    rw [show 8 / 5 * (u * (r * t)) * T = 8 / 5 * (u * r) * (t * T) by ring, htT, mul_one]
  clear h500 hlt hat_lo hat_lo' hat_hi
  have hηT : 0 ≤ η * T := by positivity
  have k3 := mul_le_mul_of_nonneg_right hu1 hηT
  have k4 : (8 / 5 * (u * (r * t)) + (8 / 5 * u + 1) * η) * T =
      8 / 5 * (u * r) + 8 / 5 * (u * (η * T)) + η * T := by
    rw [← this]; ring
  linarith
/-- `hypot` for `0 < a < 2 ^ (-500)`: the operands are scaled up by `2 ^ 600`. -/
theorem abs_hypot_up_sub_le {a b : Float} (ha : a.isFinite) (hbf : b.isFinite)
    (hb : 0 ≤ b.toReal) (hba : b.toReal ≤ a.toReal) (ha0 : a.toReal ≠ 0)
    (ha5 : a.toReal < 2 ^ (-500 : Int))
    (h : (hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).isFinite) :
    |(hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).toReal -
        √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
      2 * (2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal)) +
        2 ^ (-1074 : Int) := by
  have ht : (0 : ℝ) < 2 ^ (-600 : Int) := by positivity
  have hT : (0 : ℝ) < 2 ^ (600 : Int) := by positivity
  have hTt : (2 : ℝ) ^ (600 : Int) * 2 ^ (-600 : Int) = 1 := by
    rw [two_zpow_mul_two_zpow]; norm_num
  have ha0' : 0 ≤ a.toReal := hb.trans hba
  have hamin := le_abs_toReal a ha0
  rw [abs_of_nonneg ha0'] at hamin
  have haT_hi : a.toReal * 2 ^ (600 : Int) ≤ 2 ^ (500 : Int) := by
    have : (2 : ℝ) ^ (-500 : Int) * 2 ^ (600 : Int) ≤ 2 ^ (500 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_right ha5.le hT.le).trans this
  have haT_lo : 2 ^ (-507 : Int) ≤ a.toReal * 2 ^ (600 : Int) := by
    have : (2 : ℝ) ^ (-507 : Int) ≤ 2 ^ (-1074 : Int) * 2 ^ (600 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right hamin hT.le)
  have h500 : (2 : ℝ) ^ (500 : Int) ≤ 2 ^ (1023 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hbT : b.toReal * 2 ^ (600 : Int) ≤ a.toReal * 2 ^ (600 : Int) :=
    mul_le_mul_of_nonneg_right hba hT.le
  have hbT0 : 0 ≤ b.toReal * 2 ^ (600 : Int) := by positivity
  have fa : (a * twoPow 600).isFinite := isFinite_mul_of_abs_le ha
    (isFinite_twoPow _ (by norm_num) (by norm_num))
    (by rw [toReal_twoPow _ (by norm_num) (by norm_num), abs_of_nonneg (by positivity)]
        exact haT_hi.trans h500)
  have fb : (b * twoPow 600).isFinite := isFinite_mul_of_abs_le hbf
    (isFinite_twoPow _ (by norm_num) (by norm_num))
    (by rw [toReal_twoPow _ (by norm_num) (by norm_num), abs_of_nonneg hbT0]
        exact (hbT.trans haT_hi).trans h500)
  have ea := toReal_mul_twoPow fa (by norm_num) (by norm_num) (.inl (by norm_num))
  have eb := toReal_mul_twoPow fb (by norm_num) (by norm_num) (.inl (by norm_num))
  have fc := (isFinite_of_isFinite_mul h).1
  have hC := abs_hypotCore_sub_le fc (by rw [eb]; exact hbT0) (by rw [ea, eb]; exact hbT)
    (by rw [ea]; exact haT_lo) (by rw [ea]; exact haT_hi)
  rw [ea, eb, sqrt_mul_self_add_mul_self_mul hT.le] at hC
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hηε : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-1074 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr0 : 0 ≤ √(a.toReal * a.toReal + b.toReal * b.toReal) := Real.sqrt_nonneg _
  -- the final scaling is exact or within `η`
  have hres : |(hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).toReal -
      (hypotCore (a * twoPow 600) (b * twoPow 600)).toReal * 2 ^ (-600 : Int)| ≤
      2 ^ (-1075 : Int) := by
    by_cases hex : 2 ^ (-1022 : Int) ≤
        |(hypotCore (a * twoPow 600) (b * twoPow 600)).toReal * 2 ^ (-600 : Int)|
    · rw [toReal_mul_twoPow h (by norm_num) (by norm_num) (.inr hex), sub_self, abs_zero]
      exact hη
    · exact abs_toReal_mul_twoPow_sub_le_of_lt h (by norm_num) (by norm_num) (lt_of_not_ge hex)
  generalize (hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).toReal = z at *
  generalize (hypotCore (a * twoPow 600) (b * twoPow 600)).toReal = c at *
  generalize √(a.toReal * a.toReal + b.toReal * b.toReal) = r at *
  have e : c * 2 ^ (-600 : Int) - r = (c - r * 2 ^ (600 : Int)) * 2 ^ (-600 : Int) := by
    rw [sub_mul, mul_assoc r, hTt, mul_one]
  have k1 : |c * 2 ^ (-600 : Int) - r| ≤ 8 / 5 * (2 ^ (-53 : Int) * r) := by
    rw [e, abs_mul, abs_of_pos ht]
    have := mul_le_mul_of_nonneg_right hC ht.le
    rw [show 8 / 5 * (2 ^ (-53 : Int) * (r * 2 ^ (600 : Int))) * 2 ^ (-600 : Int) =
      8 / 5 * (2 ^ (-53 : Int) * r) * (2 ^ (600 : Int) * 2 ^ (-600 : Int)) by ring, hTt,
      mul_one] at this
    exact this
  have := abs_sub_le z (c * 2 ^ (-600 : Int)) r
  have hur : 0 ≤ 2 ^ (-53 : Int) * r := mul_nonneg hu hr0
  generalize (2 : ℝ) ^ (-53 : Int) * r = ur at *
  generalize (2 : ℝ) ^ (-1075 : Int) = η at *
  generalize (2 : ℝ) ^ (-1074 : Int) = ε at *
  generalize c * 2 ^ (-600 : Int) = ct at *
  linarith

/-- The scaling cases of `hypot`, for `0 ≤ b ≤ a`: the result is within `2 u` (plus the
underflow term) of `√(a ^ 2 + b ^ 2)`. -/
theorem abs_hypot_cases_sub_le {a b : Float} (ha : a.isFinite) (hbf : b.isFinite)
    (hb : 0 ≤ b.toReal) (hba : b.toReal ≤ a.toReal)
    (h : (if a == 0 then 0
      else if a > twoPow 500 then
        hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600
      else if a < twoPow (-500) then
        hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)
      else hypotCore a b).isFinite) :
    |(if a == 0 then 0
      else if a > twoPow 500 then
        hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600
      else if a < twoPow (-500) then
        hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)
      else hypotCore a b).toReal - √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
      2 * (2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal)) +
        2 ^ (-1074 : Int) := by
  have hr0 : 0 ≤ √(a.toReal * a.toReal + b.toReal * b.toReal) := Real.sqrt_nonneg _
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hε : (0 : ℝ) ≤ 2 ^ (-1074 : Int) := by positivity
  have hur : 0 ≤ 2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal) :=
    mul_nonneg hu hr0
  have fP := isFinite_twoPow 500 (by norm_num) (by norm_num)
  have fM := isFinite_twoPow (-500) (by norm_num) (by norm_num)
  by_cases h0 : (a == 0) = true
  · have ha0 := (beq_zero_iff ha).1 h0
    have hb0 : b.toReal = 0 := le_antisymm (ha0 ▸ hba) hb
    simp only [h0, ↓reduceIte, toReal_zero, ha0, hb0, mul_zero, add_zero, Real.sqrt_zero,
      sub_zero, abs_zero] at h ⊢
    positivity
  have ha0 : a.toReal ≠ 0 := fun e => h0 ((beq_zero_iff ha).2 e)
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hP : a > twoPow 500
  · simp only [hP, ↓reduceIte] at h ⊢
    have := (lt_iff_toReal_lt fP ha).1 hP
    rw [toReal_twoPow _ (by norm_num) (by norm_num)] at this
    exact abs_hypot_down_sub_le ha hbf hb hba this h
  simp only [hP, ↓reduceIte] at h ⊢
  have hP' : a.toReal ≤ 2 ^ (500 : Int) := by
    have := mt (lt_iff_toReal_lt fP ha).2 hP
    rw [toReal_twoPow _ (by norm_num) (by norm_num)] at this
    exact le_of_not_gt this
  by_cases hM : a < twoPow (-500)
  · simp only [hM, ↓reduceIte] at h ⊢
    have := (lt_iff_toReal_lt ha fM).1 hM
    rw [toReal_twoPow _ (by norm_num) (by norm_num)] at this
    exact abs_hypot_up_sub_le ha hbf hb hba ha0 this h
  simp only [hM, ↓reduceIte] at h ⊢
  have hM' : 2 ^ (-507 : Int) ≤ a.toReal := by
    have := mt (lt_iff_toReal_lt ha fM).2 hM
    rw [toReal_twoPow _ (by norm_num) (by norm_num)] at this
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (le_of_not_gt this)
  have := abs_hypotCore_sub_le h hb hba hM' hP'
  generalize 2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal) = ur at *
  generalize (2 : ℝ) ^ (-1074 : Int) = ε at *
  linarith

/-- `hypot x y` is within `2 u` (plus the underflow term `2 ^ (-1074)`) of `√(x ^ 2 + y ^ 2)`,
whenever the result is finite. -/
theorem abs_hypot_sub_le {x y : Float} (hx : x.isFinite) (hy : y.isFinite)
    (h : (hypot x y).isFinite) :
    |(hypot x y).toReal - √(x.toReal * x.toReal + y.toReal * y.toReal)| ≤
      2 * (2 ^ (-53 : Int) * √(x.toReal * x.toReal + y.toReal * y.toReal)) +
        2 ^ (-1074 : Int) := by
  have hx' := (isFinite_iff x).1 hx
  have hy' := (isFinite_iff y).1 hy
  simp only [hypot, hx'.1, hx'.2, hy'.1, hy'.2, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte] at h ⊢
  have fx : x.abs.isFinite := by rw [isFinite_abs]; exact hx
  have fy : y.abs.isFinite := by rw [isFinite_abs]; exact hy
  have ex : x.toReal * x.toReal = x.abs.toReal * x.abs.toReal := by
    rw [toReal_abs, abs_mul_abs_self]
  have ey : y.toReal * y.toReal = y.abs.toReal * y.abs.toReal := by
    rw [toReal_abs, abs_mul_abs_self]
  rw [ex, ey]
  by_cases hc : x.abs < y.abs
  · simp only [hc, ↓reduceIte] at h ⊢
    have := (lt_iff_toReal_lt fx fy).1 hc
    rw [add_comm (x.abs.toReal * x.abs.toReal)]
    exact abs_hypot_cases_sub_le fy fx (by rw [toReal_abs]; exact abs_nonneg _) this.le h
  · simp only [hc, ↓reduceIte] at h ⊢
    have := le_of_not_gt (mt (lt_iff_toReal_lt fx fy).2 hc)
    exact abs_hypot_cases_sub_le fx fy (by rw [toReal_abs]; exact abs_nonneg _) this h


/-- The rounding error `x y - fl(x y)` of a finite product is at most `2 ^ 1018` in absolute
value. -/
theorem abs_mul_sub_toReal_mul_le {x y : Float} (h : (x * y).isFinite) :
    |x.toReal * y.toReal - (x * y).toReal| ≤ 2 ^ (1018 : Int) := by
  obtain ⟨-, -, herr⟩ := abs_toReal_mul_sub_le x y h
  have hp := abs_toReal_lt (x * y)
  have hc : (2 : ℝ) ^ (-53 : Int) * (2 * 2 ^ (1024 : Int)) ≤ 2 ^ (1018 : Int) := by
    rw [show (2 : ℝ) * 2 ^ (1024 : Int) = 2 ^ (1 + 1024 : Int) by
      rw [zpow_add₀ two_ne_zero]; norm_num, two_zpow_mul_two_zpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (1018 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu0 : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  rw [abs_sub_comm]
  rcases herr with herr | herr
  · generalize x.toReal * y.toReal = P at *
    generalize (x * y).toReal = q at *
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (1024 : Int) = T at *
    generalize (2 : ℝ) ^ (1018 : Int) = E at *
    clear hη
    have h1 : |P| ≤ |q| + |q - P| := by
      have := abs_sub_abs_le_abs_sub P q; rw [abs_sub_comm] at this; linarith
    have h2 : u * |P| ≤ 1 / 2 * |P| := mul_le_mul_of_nonneg_right hu (abs_nonneg P)
    have h3 : |P| ≤ 2 * T := by linarith
    have h4 : u * |P| ≤ u * (2 * T) := mul_le_mul_of_nonneg_left h3 hu0
    linarith
  · exact herr.trans hη

/-- The error term `mulErr x y` of a finite product is finite and at most `2 ^ 1022` in absolute
value. -/
theorem isFinite_mulErr {x y : Float} (h : (x * y).isFinite) :
    (mulErr x y).isFinite ∧ |(mulErr x y).toReal| ≤ 2 ^ (1022 : Int) := by
  obtain ⟨hx, hy, -⟩ := abs_toReal_mul_sub_le x y h
  have hE := abs_mul_sub_toReal_mul_le h
  have fn : (-(x * y)).isFinite := by rw [isFinite_neg]; exact h
  have hE' : |x.toReal * y.toReal + (-(x * y)).toReal| ≤ 2 ^ (1018 : Int) := by
    rw [toReal_neg, ← sub_eq_add_neg]; exact hE
  have ff := isFinite_fma_of_abs_le hx hy fn
    (hE'.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have e : mulErr x y = Float.fma x y (-(x * y)) := rfl
  rw [e]
  refine ⟨ff, ?_⟩
  obtain ⟨-, -, -, hf⟩ := abs_toReal_fma_sub_le x y (-(x * y)) ff
  have hu : (2 : ℝ) ^ (-53 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (1018 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc : (2 : ℝ) ^ (1018 : Int) * 2 ≤ 2 ^ (1022 : Int) := by
    rw [show (2 : ℝ) ^ (1018 : Int) * 2 = 2 ^ (1018 + 1 : Int) by
      rw [zpow_add₀ two_ne_zero]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hE0 := abs_nonneg (x.toReal * y.toReal + (-(x * y)).toReal)
  have hm : 2 ^ (-53 : Int) * |x.toReal * y.toReal + (-(x * y)).toReal| ≤
      1 * 2 ^ (1018 : Int) := mul_le_mul hu hE' hE0 (by norm_num)
  have h1 := abs_sub_abs_le_abs_sub (Float.fma x y (-(x * y))).toReal
    (x.toReal * y.toReal + (-(x * y)).toReal)
  generalize |(Float.fma x y (-(x * y))).toReal - (x.toReal * y.toReal + (-(x * y)).toReal)| = d
    at *
  generalize |x.toReal * y.toReal + (-(x * y)).toReal| = a at *
  generalize (2 : ℝ) ^ (-53 : Int) = u at *
  generalize (2 : ℝ) ^ (-1075 : Int) = η at *
  generalize (2 : ℝ) ^ (1018 : Int) = E at *
  generalize (2 : ℝ) ^ (1022 : Int) = F at *
  rcases hf with hf | hf <;> linarith

/-- The recovered error `mulErr a c - mulErr b d` of two finite products is finite. -/
theorem isFinite_mulErr_sub_mulErr {a b c d : Float} (h₁ : (a * c).isFinite)
    (h₂ : (b * d).isFinite) : (mulErr a c - mulErr b d).isFinite := by
  obtain ⟨f₁, e₁⟩ := isFinite_mulErr h₁
  obtain ⟨f₂, e₂⟩ := isFinite_mulErr h₂
  refine isFinite_sub_of_abs_le f₁ f₂ ((abs_sub _ _).trans ?_)
  have : (2 : ℝ) ^ (1022 : Int) + 2 ^ (1022 : Int) = 2 ^ (1023 : Int) := by
    rw [show (1023 : Int) = 1022 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  generalize (2 : ℝ) ^ (1022 : Int) = F at *
  generalize (2 : ℝ) ^ (1023 : Int) = G at *
  linarith

/-- The recovered error `mulErr a c + mulErr b d` of two finite products is finite. -/
theorem isFinite_mulErr_add_mulErr {a b c d : Float} (h₁ : (a * c).isFinite)
    (h₂ : (b * d).isFinite) : (mulErr a c + mulErr b d).isFinite := by
  obtain ⟨f₁, e₁⟩ := isFinite_mulErr h₁
  obtain ⟨f₂, e₂⟩ := isFinite_mulErr h₂
  refine isFinite_add_of_abs_le f₁ f₂ ((abs_add_le _ _).trans ?_)
  have : (2 : ℝ) ^ (1022 : Int) + 2 ^ (1022 : Int) = 2 ^ (1023 : Int) := by
    rw [show (1023 : Int) = 1022 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  generalize (2 : ℝ) ^ (1022 : Int) = F at *
  generalize (2 : ℝ) ^ (1023 : Int) = G at *
  linarith

end Float
