/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/Float64/MulErr.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Basic
public import BatteriesComplexFloat.ComplexFloat32.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rounding error of a product

`mulErr x y` of Batteries is the rounding error `x y - fl(x y)` of a product, computed with
`fma`. This file bounds that error and shows that it, and the sum and difference of two of them,
are finite when the products are.
-/

public section

open Float.Model Float.Model.UnpackedFloat BridgeFloat

namespace Float32

/-- The rounding error `x y - fl(x y)` of a finite product is at most `2 ^ 122` in absolute
value. -/
theorem abs_mul_sub_toReal_mul_le {x y : Float32} (h : (x * y).isFinite) :
    |x.toReal * y.toReal - (x * y).toReal| ≤ 2 ^ (122 : Int) := by
  obtain ⟨-, -, herr⟩ := abs_toReal_mul_sub_le x y h
  have hp := abs_toReal_lt (x * y)
  have hc : (2 : ℝ) ^ (-24 : Int) * (2 * 2 ^ (128 : Int)) ≤ 2 ^ (122 : Int) := by
    rw [show (2 : ℝ) * 2 ^ (128 : Int) = 2 ^ (1 + 128 : Int) by
      rw [zpow_add₀ two_ne_zero]; norm_num, two_zpow_mul_two_zpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : (2 : ℝ) ^ (-150 : Int) ≤ 2 ^ (122 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : (2 : ℝ) ^ (-24 : Int) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu0 : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  rw [abs_sub_comm]
  rcases herr with herr | herr
  · generalize x.toReal * y.toReal = P at *
    generalize (x * y).toReal = q at *
    generalize (2 : ℝ) ^ (-24 : Int) = u at *
    generalize (2 : ℝ) ^ (128 : Int) = T at *
    generalize (2 : ℝ) ^ (122 : Int) = E at *
    clear hη
    have h1 : |P| ≤ |q| + |q - P| := by
      have := abs_sub_abs_le_abs_sub P q; rw [abs_sub_comm] at this; linarith
    have h2 : u * |P| ≤ 1 / 2 * |P| := mul_le_mul_of_nonneg_right hu (abs_nonneg P)
    have h3 : |P| ≤ 2 * T := by linarith
    have h4 : u * |P| ≤ u * (2 * T) := mul_le_mul_of_nonneg_left h3 hu0
    linarith
  · exact herr.trans hη

/-- The error term `mulErr x y` of a finite product is finite and at most `2 ^ 126` in absolute
value. -/
theorem isFinite_mulErr {x y : Float32} (h : (x * y).isFinite) :
    (mulErr x y).isFinite ∧ |(mulErr x y).toReal| ≤ 2 ^ (126 : Int) := by
  obtain ⟨hx, hy, -⟩ := abs_toReal_mul_sub_le x y h
  have hE := abs_mul_sub_toReal_mul_le h
  have fn : (-(x * y)).isFinite := by rw [isFinite_neg]; exact h
  have hE' : |x.toReal * y.toReal + (-(x * y)).toReal| ≤ 2 ^ (122 : Int) := by
    rw [toReal_neg, ← sub_eq_add_neg]; exact hE
  have ff := isFinite_fma_of_abs_le hx hy fn
    (hE'.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have e : mulErr x y = Float32.fma x y (-(x * y)) := rfl
  rw [e]
  refine ⟨ff, ?_⟩
  obtain ⟨-, -, -, hf⟩ := abs_toReal_fma_sub_le x y (-(x * y)) ff
  have hu : (2 : ℝ) ^ (-24 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : (2 : ℝ) ^ (-150 : Int) ≤ 2 ^ (122 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc : (2 : ℝ) ^ (122 : Int) * 2 ≤ 2 ^ (126 : Int) := by
    rw [show (2 : ℝ) ^ (122 : Int) * 2 = 2 ^ (122 + 1 : Int) by
      rw [zpow_add₀ two_ne_zero]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hE0 := abs_nonneg (x.toReal * y.toReal + (-(x * y)).toReal)
  have hm : 2 ^ (-24 : Int) * |x.toReal * y.toReal + (-(x * y)).toReal| ≤
      1 * 2 ^ (122 : Int) := mul_le_mul hu hE' hE0 (by norm_num)
  have h1 := abs_sub_abs_le_abs_sub (Float32.fma x y (-(x * y))).toReal
    (x.toReal * y.toReal + (-(x * y)).toReal)
  generalize |(Float32.fma x y (-(x * y))).toReal - (x.toReal * y.toReal + (-(x * y)).toReal)| = d
    at *
  generalize |x.toReal * y.toReal + (-(x * y)).toReal| = a at *
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  generalize (2 : ℝ) ^ (122 : Int) = E at *
  generalize (2 : ℝ) ^ (126 : Int) = F at *
  rcases hf with hf | hf <;> linarith

/-- The recovered error `mulErr a c - mulErr b d` of two finite products is finite. -/
theorem isFinite_mulErr_sub_mulErr {a b c d : Float32} (h₁ : (a * c).isFinite)
    (h₂ : (b * d).isFinite) : (mulErr a c - mulErr b d).isFinite := by
  obtain ⟨f₁, e₁⟩ := isFinite_mulErr h₁
  obtain ⟨f₂, e₂⟩ := isFinite_mulErr h₂
  refine isFinite_sub_of_abs_le f₁ f₂ ((abs_sub _ _).trans ?_)
  have : (2 : ℝ) ^ (126 : Int) + 2 ^ (126 : Int) = 2 ^ (127 : Int) := by
    rw [show (127 : Int) = 126 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  generalize (2 : ℝ) ^ (126 : Int) = F at *
  generalize (2 : ℝ) ^ (127 : Int) = G at *
  linarith

/-- The recovered error `mulErr a c + mulErr b d` of two finite products is finite. -/
theorem isFinite_mulErr_add_mulErr {a b c d : Float32} (h₁ : (a * c).isFinite)
    (h₂ : (b * d).isFinite) : (mulErr a c + mulErr b d).isFinite := by
  obtain ⟨f₁, e₁⟩ := isFinite_mulErr h₁
  obtain ⟨f₂, e₂⟩ := isFinite_mulErr h₂
  refine isFinite_add_of_abs_le f₁ f₂ ((abs_add_le _ _).trans ?_)
  have : (2 : ℝ) ^ (126 : Int) + 2 ^ (126 : Int) = 2 ^ (127 : Int) := by
    rw [show (127 : Int) = 126 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  generalize (2 : ℝ) ^ (126 : Int) = F at *
  generalize (2 : ℝ) ^ (127 : Int) = G at *
  linarith

end Float32
