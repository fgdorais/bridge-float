/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.BLAS.Sum
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix-vector products

Real lemmas for the error of the two loop orders of `gemv`: a dot product whose terms are
themselves perturbed (the column sweep `s + (α x₁) a₁ + (α x₂) a₂ + ⋯`), and a scaled dot product
added to a start (`b + α (a₁ x₁ + a₂ x₂ + ⋯)`).
-/

public section

namespace BridgeFloat

/-- A scaled dot product added to a start: if `D` is `T` with error at most `(g - 1) S + E`,
where `|T| ≤ S`, `p` is `α D` with error at most `u |α D| + η` and `f` is `b + p` with relative
error `u`, then `f` is `b + α T` with error at most
`((1 + u) ^ 2 g - 1) (|b| + |α| S) + (1 + u) η + (1 + u) ^ 2 |α| E`. -/
theorem abs_add_mul_dot_step {u η g S E T D α p b f : ℝ} (hu : 0 ≤ u) (hg : 1 ≤ g)
    (hT : |T| ≤ S) (hD : |D - T| ≤ (g - 1) * S + E) (hp : |p - α * D| ≤ u * |α * D| + η)
    (hf : |f - (b + p)| ≤ u * |b + p|) :
    |f - (b + α * T)| ≤
      ((1 + u) ^ 2 * g - 1) * (|b| + |α| * S) + (1 + u) * η + (1 + u) ^ 2 * |α| * E := by
  have hf' : |f - (p + b)| ≤ u * |p + b| := by rwa [add_comm p b]
  have k₁ : |f - (α * D + b)| ≤ ((1 + u) ^ 2 - 1) * (|α * D| + |b|) + (1 + u) * η := by
    have := abs_add_le (f - (p + b)) (p - α * D)
    rw [show f - (p + b) + (p - α * D) = f - (α * D + b) by ring] at this
    have k₂ : |p + b| ≤ (1 + u) * |α * D| + η + |b| := by
      have := abs_add_le p b
      have := abs_sub_abs_le_abs_sub p (α * D)
      linarith
    have := mul_le_mul_of_nonneg_left k₂ hu
    have : 0 ≤ u * u * |α * D| := by positivity
    have : 0 ≤ u * |b| := by positivity
    have : 0 ≤ u * u * |b| := by positivity
    nlinarith
  have k₂ : |f - (b + α * T)| ≤ |f - (α * D + b)| + |α| * |D - T| := by
    have := abs_add_le (f - (α * D + b)) (α * (D - T))
    rwa [show f - (α * D + b) + α * (D - T) = f - (b + α * T) by ring, abs_mul] at this
  have hA : 0 ≤ |α| := abs_nonneg α
  have k₃ : |α * D| ≤ |α| * (g * S + E) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have := abs_sub_abs_le_abs_sub D T
    linarith
  have hv : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
  have k₄ := mul_le_mul_of_nonneg_left k₃ hv
  have k₅ := mul_le_mul_of_nonneg_left hD hA
  have k₆ : ((1 + u) ^ 2 - 1) * |b| ≤ ((1 + u) ^ 2 * g - 1) * |b| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg b)
  have e : ((1 + u) ^ 2 * g - 1) * (|b| + |α| * S) + (1 + u) * η + (1 + u) ^ 2 * |α| * E =
      ((1 + u) ^ 2 * g - 1) * |b| + ((1 + u) ^ 2 - 1) * (|α| * (g * S + E)) +
        |α| * ((g - 1) * S + E) + (1 + u) * η := by ring
  rw [e]; linarith

end BridgeFloat
