/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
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

/-- Summing perturbed terms with an error `e a` of their own: if each `f a` is `g a` with error at
most `u |g a| + e a`, then `∑ f` is `∑ g` with error at most `u ∑ |g| + ∑ e`, and
`∑ |f| ≤ (1 + u) ∑ |g| + ∑ e`. -/
theorem abs_sum_map_sub_le_add {α : Type*} (l : List α) (f g e : α → ℝ) {u : ℝ}
    (h : ∀ a ∈ l, |f a - g a| ≤ u * |g a| + e a) :
    |(l.map f).sum - (l.map g).sum| ≤ u * (l.map fun a => |g a|).sum + (l.map e).sum ∧
      (l.map fun a => |f a|).sum ≤ (1 + u) * (l.map fun a => |g a|).sum + (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    have hfa : |f a| ≤ |g a| + |f a - g a| := by
      have := abs_sub_abs_le_abs_sub (f a) (g a); linarith
    have k : |f a + (l.map f).sum - (g a + (l.map g).sum)| ≤
        |f a - g a| + |(l.map f).sum - (l.map g).sum| := by
      have := abs_add_le (f a - g a) ((l.map f).sum - (l.map g).sum)
      rwa [show f a - g a + ((l.map f).sum - (l.map g).sum) =
        f a + (l.map f).sum - (g a + (l.map g).sum) by ring] at this
    constructor
    · rw [mul_add]; linarith
    · rw [mul_add]; linarith

/-- Chaining the error of a sum of perturbed terms, with an absolute part: if `F` is `s + Q` with
error at most `(G - 1) (|s| + B) + E`, `Q` is `P` with error at most `u W + R` and
`B ≤ (1 + u) W + R`, then `F` is `s + P` with error at most `(G (1 + u) - 1) (|s| + W) + G R + E`.
-/
theorem abs_sum_chain_add {F s Q P B W G u E R : ℝ} (hG : 1 ≤ G) (hu : 0 ≤ u)
    (hS : |F - (s + Q)| ≤ (G - 1) * (|s| + B) + E) (hD : |Q - P| ≤ u * W + R)
    (hB : B ≤ (1 + u) * W + R) :
    |F - (s + P)| ≤ (G * (1 + u) - 1) * (|s| + W) + G * R + E := by
  have k₁ : |F - (s + P)| ≤ |F - (s + Q)| + |Q - P| := by
    have := abs_add_le (F - (s + Q)) (Q - P)
    rwa [show F - (s + Q) + (Q - P) = F - (s + P) by ring] at this
  have k₂ : (G - 1) * B ≤ (G - 1) * ((1 + u) * W + R) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have k₃ : 0 ≤ G * u * |s| := by positivity
  nlinarith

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
