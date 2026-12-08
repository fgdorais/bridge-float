/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Model.Pack
public import BridgeFloat.Model.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding error in the reals

`UnpackedFloat.toReal` is the real value of an unpacked float. Rounding `± M * 2 ^ e` to a format
with `p` mantissa bits has relative error at most `2 ^ (-p)`, except when `e` is below the format's
minimum exponent, where the absolute error is at most `2 ^ (minExponent - 1)` (half the smallest
subnormal).
-/

public section
namespace Float.Model.UnpackedFloat

/-- Applies a sign to a real number. -/
@[expose] def Sign.applyReal : Sign → ℝ → ℝ
  | .positive, x => x
  | .negative, x => -x

/-- A sign does not change the absolute value. -/
theorem Sign.abs_applyReal (s : Sign) (x : ℝ) : |s.applyReal x| = |x| := by
  cases s <;> simp [Sign.applyReal]

/-- A sign distributes over a difference. -/
theorem Sign.applyReal_sub (s : Sign) (x y : ℝ) :
    s.applyReal x - s.applyReal y = s.applyReal (x - y) := by
  cases s <;> simp [Sign.applyReal]; ring

/-- The real value of an unpacked float: `± m * 2 ^ e` for a finite float, `0` otherwise. -/
@[expose] noncomputable def toReal : UnpackedFloat → ℝ
  | .finite s m e _ => s.applyReal (m * 2 ^ e)
  | _ => 0

/-- Rounding `M * 2 ^ e` with `e ≤ t`, where `t` is the target exponent: the result is finite and
canonical, with value `± R * 2 ^ t` where `R` is the mantissa rounded after `t - e` shifts. -/
theorem toReal_roundWithAccuracy_exact (spec : Format) (s : Sign) (M : Nat) (e : Int) (hM : 0 < M)
    (t : Int) (ht : spec.targetExponent (totalExponent M e) = t) (he : e ≤ t)
    (k : Nat) (hk : (t - e).toNat = k)
    (R : Nat) (hR : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R) :
    (roundWithAccuracy spec s M e .exact).toReal = s.applyReal (R * 2 ^ t) ∧
    Canonical spec (roundWithAccuracy spec s M e .exact) ∧
    (roundWithAccuracy spec s M e .exact).isFinite := by
  have hres := roundWithAccuracy_exact spec s M e hM t ht he k hk R hR
  revert hres
  cases roundWithAccuracy spec s M e .exact with
  | zero s' =>
    intro ⟨h1, h2⟩
    subst h1; subst h2
    simp only [Canonical, isFinite, toReal, Nat.cast_zero, zero_mul, and_true]
    cases s' <;> simp [Sign.applyReal]
  | finite s' F E _ =>
    intro ⟨h1, h2, h3, h4⟩
    subst h1
    refine ⟨?_, h4, rfl⟩
    simp only [toReal]
    congr 1
    rw [← h3]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2
    lia
  | _ => intro h; exact h.elim

/-- The error of rounding `± M * 2 ^ e` to the format `spec`: relative error at most `2 ^ (-p)`,
or, only when `e` is below the minimum exponent, absolute error at most `2 ^ (minExponent - 1)`. -/
theorem roundWithAccuracy_exact_error (spec : Format) (s : Sign) (M : Nat) (e : Int) (hM : 0 < M)
    (he : e ≤ spec.targetExponent (totalExponent M e)) :
    Canonical spec (roundWithAccuracy spec s M e .exact) ∧
    (roundWithAccuracy spec s M e .exact).isFinite ∧
    (|(roundWithAccuracy spec s M e .exact).toReal - s.applyReal (M * 2 ^ e)| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |s.applyReal (M * 2 ^ e)| ∨
      (|(roundWithAccuracy spec s M e .exact).toReal - s.applyReal (M * 2 ^ e)| ≤
        2 ^ (spec.minExponent - 1) ∧ e < spec.minExponent)) := by
  generalize ht : spec.targetExponent (totalExponent M e) = t at he
  generalize hk : (t - e).toNat = k
  generalize hR : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R
  -- the value of the result is `± R * 2 ^ t`
  obtain ⟨hv, hc, hf⟩ := toReal_roundWithAccuracy_exact spec s M e hM t ht he k hk R hR
  refine ⟨hc, hf, ?_⟩
  rw [hv, Sign.applyReal_sub, Sign.abs_applyReal, Sign.abs_applyReal]
  have ⟨hR1, hR2⟩ := ExtendedMantissa.roundedMantissa_shiftRight_exact M k
  rw [hR] at hR1 hR2
  have hk' : (k : Int) = t - e := by rw [← hk]; exact Int.toNat_of_nonneg (by lia)
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hx : |(M : ℝ) * 2 ^ e| = M * 2 ^ e := abs_of_nonneg (by positivity)
  -- `|R * 2 ^ t - M * 2 ^ e| = |R * 2 ^ k - M| * 2 ^ e`
  have hfac : (R : ℝ) * 2 ^ t - M * 2 ^ e = ((R : ℝ) * 2 ^ k - M) * 2 ^ e := by
    rw [show t = e + k by lia, zpow_add₀ (by norm_num), zpow_natCast]; ring
  have hbound : |(R : ℝ) * 2 ^ k - M| ≤ ((2 ^ k / 2 : Nat) : ℝ) := by
    rw [abs_le]; constructor
    · have : ((M : Nat) : ℝ) ≤ ((R * 2 ^ k + 2 ^ k / 2 : Nat) : ℝ) := by exact_mod_cast hR2
      push_cast at this ⊢; linarith
    · have : ((R * 2 ^ k : Nat) : ℝ) ≤ ((M + 2 ^ k / 2 : Nat) : ℝ) := by exact_mod_cast hR1
      push_cast at this ⊢; linarith
  rw [hfac, abs_mul, abs_of_pos h2e, hx]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · left
    subst hk0
    have : |(R : ℝ) * 2 ^ 0 - M| = 0 := by
      apply le_antisymm (by simpa using hbound) (abs_nonneg _)
    rw [this, zero_mul]; positivity
  · -- `2 ^ k / 2 = 2 ^ (k - 1)`, so the error is at most `2 ^ (t - 1)`
    have hhalf : ((2 ^ k / 2 : Nat) : ℝ) * 2 ^ e = 2 ^ (t - 1) := by
      rw [show 2 ^ k = 2 ^ (k - 1) * 2 by rw [← Nat.pow_succ]; congr 1; lia,
        Nat.mul_div_cancel _ (by decide)]
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; lia
    have herr : |(R : ℝ) * 2 ^ k - M| * 2 ^ e ≤ 2 ^ (t - 1) :=
      hhalf ▸ mul_le_mul_of_nonneg_right hbound h2e.le
    have ht' : t = max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := ht.symm
    by_cases hn : (M.log2 : Int) + 1 + e - spec.mantissaBits ≥ spec.minExponent
    · left
      refine herr.trans ?_
      have hL : ((2 ^ M.log2 : Nat) : ℝ) ≤ M := by exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hM)
      have : (2 : ℝ) ^ (t - 1) = 2 ^ (-(spec.mantissaBits : Int)) * (2 ^ M.log2 * 2 ^ e) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        congr 1; lia
      rw [this]
      push_cast at hL
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL h2e.le) (by positivity)
    · right
      exact ⟨herr.trans (le_of_eq (by congr 1; lia)), by lia⟩

/-- What an `Accuracy` says about the infinitely precise value `y` of an approximation `M`, in
units of the last place of `M`: `exact` means `y = M`, and `inexact o` means `M ≤ y ≤ M + 1` with
`o` comparing `y` and `M + 1 / 2`. -/
@[expose] def Accuracy.Approximates : Accuracy → Nat → ℝ → Prop
  | .exact, M, y => y = M
  | .inexact .lt, M, y => M ≤ y ∧ y ≤ M + 1 / 2
  | .inexact .eq, M, y => y = M + 1 / 2
  | .inexact .gt, M, y => M + 1 / 2 ≤ y ∧ y ≤ M + 1

/-- An approximation `M` of `y` is within one unit below `y`. -/
theorem Accuracy.Approximates.bounds {acc : Accuracy} {M : Nat} {y : ℝ}
    (h : acc.Approximates M y) : (M : ℝ) ≤ y ∧ y ≤ M + 1 := by
  rcases acc with _ | (_ | _ | _) <;> simp only [Approximates] at h
  · subst h; constructor <;> linarith
  · constructor <;> linarith [h.1, h.2]
  · subst h; constructor <;> linarith
  · constructor <;> linarith [h.1, h.2]

/-- Rounding `M` with accuracy `acc` after `k` shifts is within half a unit (of `2 ^ k`) of the
infinitely precise value `y`. -/
theorem abs_roundedMantissa_shiftRight_sub_le (M : Nat) (acc : Accuracy) (k : Nat) (y : ℝ)
    (hy : acc.Approximates M y) :
    |((ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k).roundedMantissa : ℝ) * 2 ^ k - y| ≤
      2 ^ k / 2 := by
  rw [ExtendedMantissa.roundedMantissa_shiftRight_eq]
  have ⟨h1, h2⟩ := ExtendedMantissa.roundedMantissa_shiftRight_exact (4 * M + acc.offset) (k + 2)
  generalize (ExtendedMantissa.ofMantissaAndAccuracy (4 * M + acc.offset) .exact >>>
    (k + 2)).roundedMantissa = R at h1 h2 ⊢
  have hc := acc.offset_lt
  have ⟨hy1, hy2⟩ := hy.bounds
  rw [abs_le]
  cases k with
  | zero =>
    simp only [Nat.zero_add, Nat.reduceDiv, Nat.reducePow] at h1 h2
    simp only [pow_zero, mul_one]
    rcases acc with _ | (_ | _ | _) <;>
      simp only [Accuracy.Approximates, Accuracy.offset] at hy hc h1 h2
    · have : R = M := by lia
      subst this; subst hy; constructor <;> linarith
    · have : R = M := by lia
      subst this; constructor <;> linarith [hy.1, hy.2]
    · have : R = M ∨ R = M + 1 := by lia
      subst hy; rcases this with h | h <;> subst h <;> push_cast <;> constructor <;> linarith
    · have : R = M + 1 := by lia
      subst this; push_cast; constructor <;> linarith [hy.1, hy.2]
  | succ k =>
    have hP : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.pow_succ]; lia
    rw [hP, Nat.mul_left_comm] at h1 h2
    have hr : (R : ℝ) * 2 ^ (k + 1) = 2 * ((R * 2 ^ k : Nat) : ℝ) := by push_cast; ring
    have hq : (2 : ℝ) ^ (k + 1) / 2 = ((2 ^ k : Nat) : ℝ) := by push_cast; ring
    rw [hr, hq]
    generalize R * 2 ^ k = X at h1 h2
    generalize 2 ^ k = P at h1 h2
    have h3 : 2 * X ≤ M + P := by lia
    have h4 : 2 * X ≥ M + 1 - P ∨ acc = .exact := by
      rcases acc with _ | (_ | _ | _) <;> simp only [Accuracy.offset] at h2 <;> first
        | exact .inr rfl | exact .inl (by lia)
    have h5 : ((2 * X : Nat) : ℝ) ≤ M + P := by exact_mod_cast h3
    push_cast at h5
    constructor
    · rcases h4 with h4 | h4
      · have : ((M + 1 : Nat) : ℝ) ≤ ((2 * X + P : Nat) : ℝ) := by exact_mod_cast (by lia)
        push_cast at this; linarith
      · subst h4
        simp only [Accuracy.Approximates] at hy
        simp only [Accuracy.offset] at h2
        have : ((4 * M : Nat) : ℝ) ≤ ((8 * X + 4 * P : Nat) : ℝ) := by exact_mod_cast (by lia)
        push_cast at this; linarith
    · linarith

/-- The error of rounding `± y * 2 ^ e`, given an approximation `M` of `y` with accuracy `acc`
and `e` at most the target exponent: relative error at most `2 ^ (-p)` or absolute error at most
`2 ^ (minExponent - 1)`. -/
theorem roundWithAccuracy_error (spec : Format) (s : Sign) (M : Nat) (e : Int) (acc : Accuracy)
    (y : ℝ) (hy : acc.Approximates M y) (hN : 0 < 4 * M + acc.offset)
    (he : e ≤ spec.targetExponent (totalExponent M e)) :
    Canonical spec (roundWithAccuracy spec s M e acc) ∧
    (roundWithAccuracy spec s M e acc).isFinite ∧
    (|(roundWithAccuracy spec s M e acc).toReal - s.applyReal (y * 2 ^ e)| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |s.applyReal (y * 2 ^ e)| ∨
      |(roundWithAccuracy spec s M e acc).toReal - s.applyReal (y * 2 ^ e)| ≤
        2 ^ (spec.minExponent - 1)) := by
  have hp := spec.two_le_mantissaBits
  have ht := targetExponent_four_mul_add spec M acc.offset e acc.offset_lt hN he
  have hbound := abs_roundedMantissa_shiftRight_sub_le M acc (spec.targetExponent
    (totalExponent M e) - e).toNat y hy
  rw [roundWithAccuracy_eq_exact spec s M e acc hN he]
  have ht' : spec.targetExponent (totalExponent M e) =
      max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := rfl
  generalize spec.targetExponent (totalExponent M e) = t at he ht ht' hbound
  generalize hk : (t - e).toNat = k at hbound
  generalize hR : (ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k).roundedMantissa = R
    at hbound
  rw [ExtendedMantissa.roundedMantissa_shiftRight_eq] at hR
  obtain ⟨hv, hc, hf⟩ := toReal_roundWithAccuracy_exact spec s (4 * M + acc.offset) (e - 2) hN t
    ht (by lia) (k + 2) (by lia) R hR
  refine ⟨hc, hf, ?_⟩
  have ⟨hy1, _⟩ := hy.bounds
  have hy0 : 0 ≤ y := le_trans (by positivity) hy1
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  rw [hv, Sign.applyReal_sub, Sign.abs_applyReal, Sign.abs_applyReal,
    abs_of_nonneg (by positivity : 0 ≤ y * 2 ^ e)]
  have hfac : (R : ℝ) * 2 ^ t - y * 2 ^ e = ((R : ℝ) * 2 ^ k - y) * 2 ^ e := by
    rw [show t = e + k by lia, zpow_add₀ (by norm_num), zpow_natCast]; ring
  have herr : |(R : ℝ) * 2 ^ t - y * 2 ^ e| ≤ 2 ^ (t - 1) := by
    rw [hfac, abs_mul, abs_of_pos h2e]
    calc |(R : ℝ) * 2 ^ k - y| * 2 ^ e ≤ 2 ^ k / 2 * 2 ^ e :=
          mul_le_mul_of_nonneg_right hbound h2e.le
      _ = 2 ^ (t - 1) := by
          rw [show t - 1 = e + k + (-1) by lia, zpow_add₀ (by norm_num),
            zpow_add₀ (by norm_num), zpow_natCast, zpow_neg_one]; ring
  by_cases hmin : t = spec.minExponent
  · right; rw [← hmin]; exact herr
  · left
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; simp only [Nat.log2_zero] at ht'; lia
      · exact h
    have hL : ((2 ^ M.log2 : Nat) : ℝ) ≤ y :=
      le_trans (by exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hM)) hy1
    refine herr.trans ?_
    have : (2 : ℝ) ^ (t - 1) = 2 ^ (-(spec.mantissaBits : Int)) * (2 ^ M.log2 * 2 ^ e) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; lia
    rw [this]
    push_cast at hL
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL h2e.le) (by positivity)

/-- Rounding error of `round`: as for `roundWithAccuracy`, the absolute error bound applies only
when `e` is below the minimum exponent. -/
theorem round_error (spec : Format) (s : Sign) (M : Nat) (e : Int) (hM : 0 < M) :
    Canonical spec (round spec s M e) ∧ (round spec s M e).isFinite ∧
    (|(round spec s M e).toReal - s.applyReal (M * 2 ^ e)| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |s.applyReal (M * 2 ^ e)| ∨
      (|(round spec s M e).toReal - s.applyReal (M * 2 ^ e)| ≤
        2 ^ (spec.minExponent - 1) ∧ e < spec.minExponent)) := by
  rw [round_eq]
  generalize hd : (e - spec.targetExponent (totalExponent M e)).toNat = d
  have hd' : (d : Int) = max (e - spec.targetExponent (totalExponent M e)) 0 := by
    rw [← hd]; lia
  have hM' : 0 < M <<< d := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hM (Nat.two_pow_pos d)
  have htot := totalExponent_shiftLeft M d e hM
  have hval : ((M <<< d : Nat) : ℝ) * 2 ^ (e - d) = M * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num), zpow_natCast]; push_cast
    field_simp
  have hmin := spec.minExponent_le_targetExponent (totalExponent M e)
  obtain ⟨h1, h2, h3⟩ := roundWithAccuracy_exact_error spec s (M <<< d) (e - d) hM'
    (by rw [htot]; lia)
  refine ⟨h1, h2, ?_⟩
  rw [hval] at h3
  rcases h3 with h3 | ⟨h3, h4⟩
  · exact .inl h3
  · exact .inr ⟨h3, by lia⟩

/-- `normalize` rounds `N * 2 ^ E`; at or above the minimum exponent the error is relative. -/
theorem normalize_error (spec : Format) (N : Int) (E : Int) (zs : Sign)
    (hE : spec.minExponent ≤ E) :
    Canonical spec (normalize spec N E zs) ∧ (normalize spec N E zs).isFinite ∧
    |(normalize spec N E zs).toReal - N * 2 ^ E| ≤
      2 ^ (-(spec.mantissaBits : Int)) * |(N : ℝ) * 2 ^ E| := by
  simp only [normalize]
  split
  · rename_i h
    have hN : N < 0 := Int.compare_eq_lt.mp h
    have hv : Sign.negative.applyReal (((-N).toNat : Nat) * 2 ^ E) = N * 2 ^ E := by
      simp only [Sign.applyReal]
      rw [show (((-N).toNat : Nat) : ℝ) = -N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
      ring
    obtain ⟨h1, h2, h3⟩ := round_error spec .negative (-N).toNat E (by lia)
    rw [hv] at h3
    exact ⟨h1, h2, h3.elim id fun h => absurd h.2 (by lia)⟩
  · rename_i h
    have hN : N = 0 := Int.compare_eq_eq.mp h
    subst hN
    simp [Canonical, isFinite, toReal]
  · rename_i h
    have hN : 0 < N := Int.compare_eq_gt.mp h
    have hv : Sign.positive.applyReal ((N.toNat : Nat) * 2 ^ E) = N * 2 ^ E := by
      simp only [Sign.applyReal]
      rw [show ((N.toNat : Nat) : ℝ) = N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
    obtain ⟨h1, h2, h3⟩ := round_error spec .positive N.toNat E (by lia)
    rw [hv] at h3
    exact ⟨h1, h2, h3.elim id fun h => absurd h.2 (by lia)⟩

end Float.Model.UnpackedFloat
