/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Rounding.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparisons

On canonical finite floats, `UnpackedFloat.compare` is the comparison of the real values: the
exponent of a canonical float is that of its leading bit unless it is subnormal, so comparing
exponents first and mantissas second compares values.
-/

public section

namespace Float.Model.UnpackedFloat

/-- A canonical finite float above the minimum exponent is normal: its mantissa has exactly `p`
bits. -/
theorem le_mantissa_of_canonical {spec : Format} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : Canonical spec (.finite s m e hm)) (he : spec.minExponent < e) :
    2 ^ (spec.mantissaBits - 1) ≤ m := by
  have hp := spec.two_le_mantissaBits
  simp only [Canonical, Format.targetExponent, totalExponent] at h
  have : m.log2 = spec.mantissaBits - 1 := by lia
  rw [← this]; exact Nat.log2_self_le (by lia)

/-- For canonical positive floats, a smaller exponent means a smaller value. -/
theorem value_lt_of_exponent_lt {spec : Format} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂} (hc₁ : Canonical spec (.finite s₁ m₁ e₁ h₁))
    (hc₂ : Canonical spec (.finite s₂ m₂ e₂ h₂)) (he : e₁ < e₂) :
    (m₁ : ℝ) * 2 ^ e₁ < m₂ * 2 ^ e₂ := by
  have hp := spec.two_le_mantissaBits
  have hmin := minExponent_le_of_canonical hc₁
  have hm₂ : ((2 ^ (spec.mantissaBits - 1) : Nat) : ℝ) ≤ m₂ := by
    exact_mod_cast le_mantissa_of_canonical hc₂ (by lia)
  have hm₁ : (m₁ : ℝ) < ((2 ^ spec.mantissaBits : Nat) : ℝ) := by
    exact_mod_cast mantissa_lt_of_canonical hc₁
  push_cast at hm₁ hm₂
  calc (m₁ : ℝ) * 2 ^ e₁ < 2 ^ spec.mantissaBits * 2 ^ e₁ :=
        mul_lt_mul_of_pos_right hm₁ (zpow_pos (by norm_num) _)
    _ = 2 ^ (spec.mantissaBits - 1) * 2 ^ (e₁ + 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        congr 1; lia
    _ ≤ m₂ * 2 ^ (e₁ + 1) := mul_le_mul_of_nonneg_right hm₂ (by positivity)
    _ ≤ m₂ * 2 ^ e₂ :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by lia)) (by positivity)

/-- For canonical positive floats, comparing exponents, then mantissas, compares values. -/
theorem compare_then_eq {spec : Format} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂} (hc₁ : Canonical spec (.finite s₁ m₁ e₁ h₁))
    (hc₂ : Canonical spec (.finite s₂ m₂ e₂ h₂)) :
    (compare e₁ e₂).then (compare m₁ m₂) = compare ((m₁ : ℝ) * 2 ^ e₁) (m₂ * 2 ^ e₂) := by
  rcases lt_trichotomy e₁ e₂ with he | he | he
  · rw [compare_lt_iff_lt.2 he, compare_lt_iff_lt.2 (value_lt_of_exponent_lt hc₁ hc₂ he)]; rfl
  · subst he
    rw [compare_eq_iff_eq.2 rfl]
    have h2 : (0 : ℝ) < 2 ^ e₁ := zpow_pos (by norm_num) _
    rcases lt_trichotomy m₁ m₂ with hm | hm | hm
    · have : (m₁ : ℝ) < m₂ := by exact_mod_cast hm
      rw [compare_lt_iff_lt.2 hm, compare_lt_iff_lt.2 (mul_lt_mul_of_pos_right this h2)]; rfl
    · subst hm; rw [compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]; rfl
    · have : (m₂ : ℝ) < m₁ := by exact_mod_cast hm
      rw [compare_gt_iff_gt.2 hm, compare_gt_iff_gt.2 (mul_lt_mul_of_pos_right this h2)]; rfl
  · rw [compare_gt_iff_gt.2 he, compare_gt_iff_gt.2 (value_lt_of_exponent_lt hc₂ hc₁ he)]; rfl

/-- Negating both sides swaps a comparison. -/
theorem swap_compare_eq_compare_neg (x y : ℝ) : (compare x y).swap = compare (-x) (-y) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_gt_iff_gt.2 (neg_lt_neg h)]; rfl
  · subst h; rw [compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]; rfl
  · rw [compare_gt_iff_gt.2 h, compare_lt_iff_lt.2 (neg_lt_neg h)]; rfl

/-- On canonical finite floats, `compare` compares the real values. -/
theorem compare_eq_compare_toReal (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite) :
    a.compare b = some (compare a.toReal b.toReal) := by
  have pos : ∀ (m : Nat) (e : Int), 0 < m → (0 : ℝ) < m * 2 ^ e := fun m e hm => by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  cases a with
  | notANumber | infinity => simp [isFinite] at hfa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ => simp [UnpackedFloat.compare, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      cases s₂
      · simp only [UnpackedFloat.compare, toReal, Sign.applyReal]
        rw [compare_gt_iff_gt.2 (by linarith [pos m₂ e₂ h₂])]
      · simp only [UnpackedFloat.compare, toReal, Sign.applyReal]
        rw [compare_lt_iff_lt.2 (pos m₂ e₂ h₂)]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ =>
      cases s₁
      · simp only [UnpackedFloat.compare, toReal, Sign.applyReal]
        rw [compare_lt_iff_lt.2 (by linarith [pos m₁ e₁ h₁])]
      · simp only [UnpackedFloat.compare, toReal, Sign.applyReal]
        rw [compare_gt_iff_gt.2 (pos m₁ e₁ h₁)]
    | finite s₂ m₂ e₂ h₂ =>
      have hthen := compare_then_eq ha hb
      cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.compare, toReal, Sign.applyReal]
      · rw [hthen, swap_compare_eq_compare_neg]
      · rw [compare_lt_iff_lt.2 (by linarith [pos m₁ e₁ h₁, pos m₂ e₂ h₂])]
      · rw [compare_gt_iff_gt.2 (by linarith [pos m₁ e₁ h₁, pos m₂ e₂ h₂])]
      · rw [hthen]

/-- On canonical finite floats, `le` compares the real values. -/
theorem le_eq_decide_toReal_le (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite) :
    a.le b = decide (a.toReal ≤ b.toReal) := by
  simp only [UnpackedFloat.le, compare_eq_compare_toReal spec a b ha hb hfa hfb, Option.any_some]
  cases h : compare a.toReal b.toReal
  · simp [(compare_lt_iff_lt.1 h).le, Ordering.isLE]
  · simp [(compare_eq_iff_eq.1 h).le, Ordering.isLE]
  · simp [compare_gt_iff_gt.1 h, Ordering.isLE]

/-- `maximum` returns one of its operands. -/
theorem maximum_eq_or (a b : UnpackedFloat) : a.maximum b = a ∨ a.maximum b = b := by
  unfold maximum
  split <;> simp
  rcases Bool.eq_false_or_eq_true (a.le b) with h | h <;> simp [h]

/-- `minimum` returns one of its operands. -/
theorem minimum_eq_or (a b : UnpackedFloat) : a.minimum b = a ∨ a.minimum b = b := by
  unfold minimum
  split <;> simp
  rcases Bool.eq_false_or_eq_true (a.le b) with h | h <;> simp [h]

/-- On canonical finite floats, `maximum` is the maximum of the real values. -/
theorem toReal_maximum (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite) :
    (a.maximum b).toReal = max a.toReal b.toReal := by
  have hle := le_eq_decide_toReal_le spec a b ha hb hfa hfb
  cases a with
  | notANumber | infinity => simp [isFinite] at hfa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ => cases s₁ <;> simp [maximum, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      simp only [maximum, hle]; split <;> rename_i h <;> simp at h
      · exact (max_eq_right h).symm
      · exact (max_eq_left h.le).symm
  | finite s₁ m₁ e₁ h₁ =>
    simp only [maximum]
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | _ =>
      simp only [hle]; split <;> rename_i h <;> simp at h
      · exact (max_eq_right h).symm
      · exact (max_eq_left h.le).symm

/-- On canonical finite floats, `minimum` is the minimum of the real values. -/
theorem toReal_minimum (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite) :
    (a.minimum b).toReal = min a.toReal b.toReal := by
  have hle := le_eq_decide_toReal_le spec a b ha hb hfa hfb
  cases a with
  | notANumber | infinity => simp [isFinite] at hfa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ => cases s₁ <;> simp [minimum, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      simp only [minimum, hle]; split <;> rename_i h <;> simp at h
      · exact (min_eq_left h).symm
      · exact (min_eq_right h.le).symm
  | finite s₁ m₁ e₁ h₁ =>
    simp only [minimum]
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | _ =>
      simp only [hle]; split <;> rename_i h <;> simp at h
      · exact (min_eq_left h).symm
      · exact (min_eq_right h.le).symm

end Float.Model.UnpackedFloat
