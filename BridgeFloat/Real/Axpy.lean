/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiply-add

Real lemmas for the error of `a x + y`, rounded after the product and after the sum, and of
`y + (q₁ + q₂)`, where `q₁` and `q₂` are rounded products and their sum is rounded too.
-/

public section

namespace BridgeFloat

/-- One rounded product, then one rounded sum: if `p` is `q` with error at most `u |q| + η` and
`f` is `p + y` with relative error `u`, then `f` is `q + y` with error at most
`((1 + u) ^ 2 - 1) (|q| + |y|) + (1 + u) η`. -/
theorem abs_mul_add_step {u η q p y f : ℝ} (hu : 0 ≤ u)
    (hp : |p - q| ≤ u * |q| + η) (hf : |f - (p + y)| ≤ u * |p + y|) :
    |f - (q + y)| ≤ ((1 + u) ^ 2 - 1) * (|q| + |y|) + (1 + u) * η := by
  have k₁ : |f - (q + y)| ≤ |f - (p + y)| + |p - q| := by
    have := abs_add_le (f - (p + y)) (p - q)
    rwa [show f - (p + y) + (p - q) = f - (q + y) by ring] at this
  have k₂ : |p + y| ≤ (1 + u) * |q| + η + |y| := by
    have := abs_add_le p y
    have := abs_sub_abs_le_abs_sub p q
    linarith
  have k₃ := mul_le_mul_of_nonneg_left k₂ hu
  have k₄ : 0 ≤ u * u * |q| := by positivity
  have k₅ : 0 ≤ u * u * |y| := by positivity
  have k₆ : 0 ≤ u * |y| := by positivity
  nlinarith

/-- Two rounded products, a rounded sum of them, then a rounded sum with `y`: if `pᵢ` is `qᵢ`
with error at most `u |qᵢ| + η`, `d` is `p₁ + p₂` and `f` is `y + d` with relative error `u`, then
`f` is `y + (q₁ + q₂)` with error at most `((1 + u) ^ 3 - 1) (|y| + |q₁| + |q₂|) + 2 (1 + u) ^ 2 η`.
-/
theorem abs_two_mul_add_step {u η q₁ q₂ p₁ p₂ d y f : ℝ} (hu : 0 ≤ u)
    (h₁ : |p₁ - q₁| ≤ u * |q₁| + η) (h₂ : |p₂ - q₂| ≤ u * |q₂| + η)
    (hd : |d - (p₁ + p₂)| ≤ u * |p₁ + p₂|) (hf : |f - (y + d)| ≤ u * |y + d|) :
    |f - (y + (q₁ + q₂))| ≤
      ((1 + u) ^ 3 - 1) * (|y| + |q₁| + |q₂|) + 2 * (1 + u) ^ 2 * η := by
  have e₁ : |p₁ + p₂ - (q₁ + q₂)| ≤ u * (|q₁| + |q₂|) + 2 * η := by
    have := abs_add_le (p₁ - q₁) (p₂ - q₂)
    rw [show p₁ - q₁ + (p₂ - q₂) = p₁ + p₂ - (q₁ + q₂) by ring] at this
    linarith
  have hq : |q₁ + q₂| ≤ |q₁| + |q₂| := abs_add_le q₁ q₂
  have a₁ : |p₁ + p₂| ≤ (1 + u) * (|q₁| + |q₂|) + 2 * η := by
    have := abs_sub_abs_le_abs_sub (p₁ + p₂) (q₁ + q₂)
    linarith
  have e₂ : |d - (q₁ + q₂)| ≤ ((1 + u) ^ 2 - 1) * (|q₁| + |q₂|) + 2 * (1 + u) * η := by
    have := abs_add_le (d - (p₁ + p₂)) (p₁ + p₂ - (q₁ + q₂))
    rw [show d - (p₁ + p₂) + (p₁ + p₂ - (q₁ + q₂)) = d - (q₁ + q₂) by ring] at this
    have := mul_le_mul_of_nonneg_left a₁ hu
    nlinarith
  have a₂ : |y + d| ≤ |y| + (1 + u) ^ 2 * (|q₁| + |q₂|) + 2 * (1 + u) * η := by
    have := abs_add_le y d
    have := abs_sub_abs_le_abs_sub d (q₁ + q₂)
    nlinarith
  have k : |f - (y + (q₁ + q₂))| ≤ |f - (y + d)| + |d - (q₁ + q₂)| := by
    have := abs_add_le (f - (y + d)) (d - (q₁ + q₂))
    rwa [show f - (y + d) + (d - (q₁ + q₂)) = f - (y + (q₁ + q₂)) by ring] at this
  have k₂ := mul_le_mul_of_nonneg_left a₂ hu
  have hW : 0 ≤ |q₁| + |q₂| := by positivity
  have k₃ : 0 ≤ u * u * |y| := by positivity
  have k₄ : 0 ≤ u * u * u * |y| := by positivity
  have k₅ : 0 ≤ u * |y| := by positivity
  rw [add_assoc |y|]
  generalize |q₁| + |q₂| = W at *
  nlinarith

end BridgeFloat
