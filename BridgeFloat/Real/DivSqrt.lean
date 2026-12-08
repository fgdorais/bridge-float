/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Ops
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Division and square root on unpacked floats

`div` and `sqrt` compute a mantissa with a few more bits than the format keeps, together with an
`Accuracy` that locates the infinitely precise value between that mantissa and the next one. The
rounded result then has relative error at most `2 ^ (-p)` or absolute error at most
`2 ^ (minExponent - 1)`.
-/

public section

namespace Float.Model.UnpackedFloat

/-- `accuracyOfFraction r d` is the accuracy of `q` as an approximation of `q + r / d`. -/
theorem approximates_accuracyOfFraction (q r d : Nat) (hr : r < d) :
    (accuracyOfFraction r d).Approximates q (q + r / d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (by lia : 0 < d)
  have hr' : (r : ℝ) / d < 1 := (div_lt_one hd).2 (by exact_mod_cast hr)
  have hr0 : (0 : ℝ) ≤ r / d := by positivity
  simp only [accuracyOfFraction]
  split
  · rename_i h; subst h; simp [Accuracy.Approximates]
  · cases h : compare (2 * r) d <;> simp only [Accuracy.Approximates]
    · have : 2 * r < d := Nat.compare_eq_lt.mp h
      have : (2 * r : ℝ) < d := by exact_mod_cast this
      have : (r : ℝ) / d ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
      constructor <;> linarith
    · have : 2 * r = d := Nat.compare_eq_eq.mp h
      have : (2 * r : ℝ) = d := by exact_mod_cast this
      have : (r : ℝ) / d = 1 / 2 := by rw [div_eq_iff hd.ne']; linarith
      linarith
    · have : d < 2 * r := Nat.compare_eq_gt.mp h
      have : (d : ℝ) < 2 * r := by exact_mod_cast this
      have : 1 / 2 ≤ (r : ℝ) / d := by rw [le_div_iff₀ hd]; linarith
      constructor <;> linarith

/-- A non-zero remainder gives an inexact accuracy. -/
theorem offset_accuracyOfFraction_pos (r d : Nat) (hr : r ≠ 0) :
    0 < (accuracyOfFraction r d).offset := by
  simp only [accuracyOfFraction, hr, ↓reduceIte]
  cases compare (2 * r) d <;> simp [Accuracy.offset]

/-- `log2 a ≤ log2 (a / b) + log2 b + 1` for `a ≠ 0` and `b ≠ 0`. -/
theorem log2_le_log2_div_add (a b : Nat) (ha : a ≠ 0) (hb : 0 < b) :
    a.log2 ≤ (a / b).log2 + b.log2 + 1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt ha]
  have h1 : a < b * (a / b + 1) := by
    have := Nat.div_add_mod a b; have := Nat.mod_lt a hb
    rw [Nat.mul_add, Nat.mul_one]; lia
  have h2 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
  have h3 : a / b + 1 ≤ 2 ^ ((a / b).log2 + 1) := Nat.lt_log2_self
  calc a < b * (a / b + 1) := h1
    _ ≤ 2 ^ (b.log2 + 1) * 2 ^ ((a / b).log2 + 1) := Nat.mul_le_mul h2.le h3
    _ = 2 ^ ((a / b).log2 + b.log2 + 1).succ := by rw [← Nat.pow_add]; congr 1; lia

/-- `log2 (M * 2 ^ d) = log2 M + d` for `M ≠ 0`. -/
theorem log2_mul_two_pow (M d : Nat) (hM : M ≠ 0) : (M * 2 ^ d).log2 = M.log2 + d := by
  have h0 : M * 2 ^ d ≠ 0 := Nat.mul_ne_zero hM (Nat.ne_of_gt (Nat.two_pow_pos d))
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt h0]
    calc M * 2 ^ d < 2 ^ (M.log2 + 1) * 2 ^ d :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos d)
      _ = 2 ^ (M.log2 + d).succ := by rw [← Nat.pow_add]; congr 1; lia
  · rw [Nat.le_log2 h0, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hM)

/-- The target exponent is monotone. -/
theorem _root_.Float.Model.Format.targetExponent_mono (spec : Format) {T T' : Int} (h : T ≤ T') :
    spec.targetExponent T ≤ spec.targetExponent T' := by
  simp only [Format.targetExponent]; lia

/-- The real value of a finite unpacked float. -/
theorem toReal_finite (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    (finite s m e hm).toReal = s.applyReal (m * 2 ^ e) := rfl

/-- The sign of a quotient is the quotient of the signs. -/
theorem Sign.applyReal_div (s₁ s₂ : Sign) (x y : ℝ) :
    (s₁ / s₂).applyReal (x / y) = s₁.applyReal x / s₂.applyReal y := by
  cases s₁ <;> cases s₂
  · show Sign.applyReal .positive (x / y) = _
    simp only [Sign.applyReal]; ring
  · show Sign.applyReal .negative (x / y) = _
    simp only [Sign.applyReal]; ring
  · show Sign.applyReal .negative (x / y) = _
    simp only [Sign.applyReal]; ring
  · rfl

/-- Standard model for `div`: the quotient of two finite floats with a non-zero divisor is finite
and canonical, with relative error at most `2 ^ (-p)` or absolute error at most
`2 ^ (minExponent - 1)`. -/
theorem div_error (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hfa : a.isFinite) (hfb : b.isFinite) (hb : b.toReal ≠ 0) :
    (div spec a b).isFinite ∧ Canonical spec (div spec a b) ∧
    (|(div spec a b).toReal - a.toReal / b.toReal| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |a.toReal / b.toReal| ∨
      |(div spec a b).toReal - a.toReal / b.toReal| ≤ 2 ^ (spec.minExponent - 1)) := by
  cases b with
  | notANumber => simp [isFinite] at hfb
  | infinity => simp [isFinite] at hfb
  | zero s₂ => simp [toReal] at hb
  | finite s₂ m₂ e₂ h₂ =>
  cases a with
  | notANumber => simp [isFinite] at hfa
  | infinity => simp [isFinite] at hfa
  | zero s₁ => simp [div, isFinite, Canonical, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    simp only [div, divCore]
    generalize hte : min (e₁ - e₂) (spec.targetExponent
      (totalExponent m₁ e₁ - totalExponent m₂ e₂)) = te
    have hte1 : te ≤ e₁ - e₂ := hte ▸ min_le_left ..
    have hte2 : te ≤ spec.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂) :=
      hte ▸ min_le_right ..
    generalize hsh : (e₁ - e₂ - te).toNat = sh
    have hsh' : (sh : Int) = e₁ - e₂ - te := by rw [← hsh]; lia
    rw [Nat.shiftLeft_eq]
    have hm0 : m₁ * 2 ^ sh ≠ 0 := Nat.mul_ne_zero (by lia) (Nat.ne_of_gt (Nat.two_pow_pos sh))
    have hN : 0 < 4 * (m₁ * 2 ^ sh / m₂) +
        (accuracyOfFraction (m₁ * 2 ^ sh % m₂) m₂).offset := by
      rcases Nat.eq_zero_or_pos (m₁ * 2 ^ sh / m₂) with hq | hq
      · have : m₁ * 2 ^ sh % m₂ ≠ 0 := by
          have := Nat.div_add_mod (m₁ * 2 ^ sh) m₂; rw [hq] at this; lia
        have := offset_accuracyOfFraction_pos _ m₂ this; lia
      · lia
    have he : te ≤ spec.targetExponent (totalExponent (m₁ * 2 ^ sh / m₂) te) := by
      refine hte2.trans (spec.targetExponent_mono ?_)
      have h1 := log2_le_log2_div_add (m₁ * 2 ^ sh) m₂ hm0 h₂
      rw [log2_mul_two_pow m₁ sh (by lia)] at h1
      simp only [totalExponent]; lia
    have hy := approximates_accuracyOfFraction (m₁ * 2 ^ sh / m₂) (m₁ * 2 ^ sh % m₂) m₂
      (Nat.mod_lt _ h₂)
    obtain ⟨c, f, err⟩ := roundWithAccuracy_error spec (s₁ / s₂) _ te _ _ hy hN he
    refine ⟨f, c, ?_⟩
    have hm₂ : (0 : ℝ) < m₂ := by exact_mod_cast h₂
    have hv : (s₁ / s₂).applyReal ((((m₁ * 2 ^ sh / m₂ : Nat) : ℝ) +
        ((m₁ * 2 ^ sh % m₂ : Nat) : ℝ) / m₂) * 2 ^ te) =
        (finite s₁ m₁ e₁ h₁).toReal / (finite s₂ m₂ e₂ h₂).toReal := by
      rw [toReal_finite, toReal_finite, ← Sign.applyReal_div]
      congr 1
      have hdm : ((m₁ * 2 ^ sh / m₂ : Nat) : ℝ) * m₂ + ((m₁ * 2 ^ sh % m₂ : Nat) : ℝ) =
          m₁ * 2 ^ sh := by exact_mod_cast (by rw [Nat.mul_comm (_ / _)]; exact Nat.div_add_mod ..)
      have h2 : (2 : ℝ) ^ e₁ = 2 ^ sh * 2 ^ te * 2 ^ e₂ := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        congr 1; lia
      rw [h2]
      field_simp
      linear_combination hdm
    rw [hv] at err
    exact err

/-- `a ≤ Nat.sqrt n` when `a * a ≤ n`. -/
theorem le_natSqrt {a n : Nat} (h : a * a ≤ n) : a ≤ n.sqrt := by
  apply Nat.le_of_not_lt
  intro hlt
  have := Nat.lt_succ_sqrt n
  have : n.sqrt.succ * n.sqrt.succ ≤ a * a := Nat.mul_le_mul hlt hlt
  lia

/-- The integer square root has at least half the bits. -/
theorem log2_div_two_le_log2_sqrt (n : Nat) (hn : n ≠ 0) : n.log2 / 2 ≤ n.sqrt.log2 := by
  have h1 : 2 ^ (n.log2 / 2) * 2 ^ (n.log2 / 2) ≤ n := by
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) (Nat.log2_self_le hn)
  have h2 := le_natSqrt h1
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h2))).2 h2

/-- The accuracy computed by `sqrtCore` for the integer square root `r` of `n`. -/
theorem approximates_sqrt (n : Nat) :
    (if n - n.sqrt * n.sqrt = 0 then Accuracy.exact
      else .inexact (if n - n.sqrt * n.sqrt ≤ n.sqrt then .lt else .gt)).Approximates n.sqrt
      (Real.sqrt n) := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  generalize n.sqrt = r at h1 h2
  have hr : (0 : ℝ) ≤ r := by positivity
  split
  · rename_i h
    have : n = r * r := by lia
    subst this
    simp only [Accuracy.Approximates]; push_cast
    exact Real.sqrt_mul_self hr
  · split <;> rename_i h0 h <;> simp only [Accuracy.Approximates]
    · have h3 : ((r * r : Nat) : ℝ) ≤ n := by exact_mod_cast h1
      have h4 : (n : ℝ) ≤ r * r + r := by exact_mod_cast (by lia : n ≤ r * r + r)
      push_cast at h3
      refine ⟨(Real.le_sqrt hr (by positivity)).2 (by nlinarith),
        (Real.sqrt_le_left (by positivity)).2 (by nlinarith)⟩
    · have h3 : (r * r + r + 1 : ℝ) ≤ n := by exact_mod_cast (by lia : r * r + r + 1 ≤ n)
      have h4 : (n : ℝ) ≤ (r + 1) * (r + 1) := by
        exact_mod_cast (by simp only [Nat.succ_eq_add_one] at h2; lia : n ≤ (r + 1) * (r + 1))
      refine ⟨(Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith),
        (Real.sqrt_le_left (by positivity)).2 (by nlinarith)⟩

/-- Standard model for `sqrt`: the square root of a finite float with non-negative value is
finite and canonical, with relative error at most `2 ^ (-p)` or absolute error at most
`2 ^ (minExponent - 1)`. -/
theorem sqrt_error (spec : Format) (a : UnpackedFloat) (hfa : a.isFinite) (ha : 0 ≤ a.toReal) :
    (sqrt spec a).isFinite ∧ Canonical spec (sqrt spec a) ∧
    (|(sqrt spec a).toReal - Real.sqrt a.toReal| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |Real.sqrt a.toReal| ∨
      |(sqrt spec a).toReal - Real.sqrt a.toReal| ≤ 2 ^ (spec.minExponent - 1)) := by
  cases a with
  | notANumber => simp [isFinite] at hfa
  | infinity => simp [isFinite] at hfa
  | zero s => simp [sqrt, isFinite, Canonical, toReal]
  | finite s m e hm =>
    cases s with
    | negative =>
      have : (0 : ℝ) < m * 2 ^ e := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                       positivity
      simp only [toReal, Sign.applyReal] at ha; linarith
    | positive =>
    simp only [sqrt, sqrtCore]
    generalize hte : min (e.ediv 2) (spec.targetExponent ((totalExponent m e + 1).ediv 2)) = te
    simp only [← Int.div_def] at hte
    have hte1 : te ≤ e / 2 := hte ▸ min_le_left ..
    have hte2 : te ≤ spec.targetExponent ((totalExponent m e + 1) / 2) := hte ▸ min_le_right ..
    generalize hsh : (e - 2 * te).toNat = sh
    have hsh' : (sh : Int) = e - 2 * te := by rw [← hsh]; lia
    rw [Nat.shiftLeft_eq]
    have hm0 : m * 2 ^ sh ≠ 0 := Nat.mul_ne_zero (by lia) (Nat.ne_of_gt (Nat.two_pow_pos sh))
    have hr0 : 0 < (m * 2 ^ sh).sqrt := le_natSqrt (by lia : 1 * 1 ≤ m * 2 ^ sh)
    have he : te ≤ spec.targetExponent (totalExponent (m * 2 ^ sh).sqrt te) := by
      refine hte2.trans (spec.targetExponent_mono ?_)
      have h1 := log2_div_two_le_log2_sqrt (m * 2 ^ sh) hm0
      rw [log2_mul_two_pow m sh (by lia)] at h1
      simp only [totalExponent]; lia
    obtain ⟨c, f, err⟩ := roundWithAccuracy_error spec .positive _ te _ _
      (approximates_sqrt (m * 2 ^ sh)) (by lia) he
    refine ⟨f, c, ?_⟩
    have hv : Sign.positive.applyReal (Real.sqrt ((m * 2 ^ sh : Nat) : ℝ) * 2 ^ te) =
        Real.sqrt (finite .positive m e hm).toReal := by
      simp only [toReal_finite, Sign.applyReal]
      have h2 : (2 : ℝ) ^ e = 2 ^ sh * (2 ^ te) ^ 2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; lia
      rw [h2, ← mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
      push_cast; ring_nf
    rw [hv] at err
    exact err

/-- A finite float is non-zero. -/
theorem toReal_finite_ne_zero (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    (finite s m e hm).toReal ≠ 0 := by
  have : (0 : ℝ) < m * 2 ^ e := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  cases s <;> simp only [toReal, Sign.applyReal] <;> linarith

/-- A finite quotient by a finite divisor has a finite dividend and a non-zero divisor. -/
theorem isFinite_of_isFinite_div (spec : Format) (a b : UnpackedFloat)
    (hf : (div spec a b).isFinite) (hb : b.isFinite) : a.isFinite ∧ b.toReal ≠ 0 := by
  cases a <;> cases b <;> simp_all [div, isFinite] <;> exact toReal_finite_ne_zero _ _ _ _

/-- A finite square root has a finite, non-negative operand. -/
theorem isFinite_of_isFinite_sqrt (spec : Format) (a : UnpackedFloat)
    (hf : (sqrt spec a).isFinite) : a.isFinite ∧ 0 ≤ a.toReal := by
  cases a with
  | notANumber => simp [sqrt, isFinite] at hf
  | infinity s => cases s <;> simp [sqrt, isFinite] at hf
  | zero s => simp [isFinite, toReal]
  | finite s m e hm =>
    cases s with
    | negative => simp [sqrt, isFinite] at hf
    | positive => simp only [isFinite, toReal, Sign.applyReal, true_and]; positivity

end Float.Model.UnpackedFloat
