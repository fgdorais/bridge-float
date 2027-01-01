/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Float64.Scale
public import BridgeFloat.Real.Rounding.Hypot
public import BatteriesComplexFloat.ComplexFloat.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `hypot`

Error bound for `ComplexFloat.hypot x y` of batteries-complex-float, the `Float`
approximation of `√(x ^ 2 + y ^ 2)` that scales its operands to avoid overflow and underflow: if
`x`, `y` and the result are finite, it is within `2 u √(x ^ 2 + y ^ 2) + 2 ^ (-1074)` of the exact
value, where `u = 2 ^ (-53)`.
-/

public section

open Float.Model Float.Model.UnpackedFloat BridgeFloat

namespace Float

/-- `ComplexFloat.hypotCore a b` is within `1.6 u` of `√(a ^ 2 + b ^ 2)` when `0 ≤ b ≤ a` and
`2 ^ (-507) ≤ a ≤ 2 ^ 500`. -/
theorem abs_hypotCore_sub_le {a b : Float} (h : (ComplexFloat.hypotCore a b).isFinite)
    (hb : 0 ≤ b.toReal) (hba : b.toReal ≤ a.toReal) (ha₁ : 2 ^ (-507 : Int) ≤ a.toReal)
    (ha₂ : a.toReal ≤ 2 ^ (500 : Int)) :
    |(ComplexFloat.hypotCore a b).toReal - √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
      8 / 5 * (2 ^ (-53 : Int) * √(a.toReal * a.toReal + b.toReal * b.toReal)) := by
  simp only [ComplexFloat.hypotCore] at h ⊢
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
    (h : (ComplexFloat.hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600).isFinite) :
    |(ComplexFloat.hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600).toReal -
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
  generalize (ComplexFloat.hypotCore (a * twoPow (-600)) (b * twoPow (-600))).toReal = c at *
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
    (h : (ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).isFinite) :
    |(ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).toReal -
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
  have hres : |(ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)).toReal -
      (ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600)).toReal * 2 ^ (-600 : Int)| ≤
      2 ^ (-1075 : Int) := by
    by_cases hex : 2 ^ (-1022 : Int) ≤
        |(ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600)).toReal * 2 ^ (-600 : Int)|
    · rw [toReal_mul_twoPow h (by norm_num) (by norm_num) (.inr hex), sub_self, abs_zero]
      exact hη
    · exact abs_toReal_mul_twoPow_sub_le_of_lt h (by norm_num) (by norm_num) (lt_of_not_ge hex)
  generalize (ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) *
    twoPow (-600)).toReal = z at *
  generalize (ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600)).toReal = c at *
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
        ComplexFloat.hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600
      else if a < twoPow (-500) then
        ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)
      else ComplexFloat.hypotCore a b).isFinite) :
    |(if a == 0 then 0
      else if a > twoPow 500 then
        ComplexFloat.hypotCore (a * twoPow (-600)) (b * twoPow (-600)) * twoPow 600
      else if a < twoPow (-500) then
        ComplexFloat.hypotCore (a * twoPow 600) (b * twoPow 600) * twoPow (-600)
      else ComplexFloat.hypotCore a b).toReal - √(a.toReal * a.toReal + b.toReal * b.toReal)| ≤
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
    (h : (ComplexFloat.hypot x y).isFinite) :
    |(ComplexFloat.hypot x y).toReal - √(x.toReal * x.toReal + y.toReal * y.toReal)| ≤
      2 * (2 ^ (-53 : Int) * √(x.toReal * x.toReal + y.toReal * y.toReal)) +
        2 ^ (-1074 : Int) := by
  have hx' := (isFinite_iff x).1 hx
  have hy' := (isFinite_iff y).1 hy
  simp only [ComplexFloat.hypot, hx'.1, hx'.2, hy'.1, hy'.2, Bool.or_false, Bool.false_eq_true,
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

end Float
