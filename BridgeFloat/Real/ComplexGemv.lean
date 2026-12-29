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
# Complex products, part by part

Real lemmas for the error of one part of the textbook complex product, `p₁ + p₂` with
`pᵢ` rounded products and their sum rounded, and of a part of `(α x) a` when `α x` is itself
such a product.
-/

public section

namespace BridgeFloat

/-- Monotonicity of sums over a list. -/
theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    linarith

/-- Two rounded products, then a rounded sum: if `pᵢ` is `qᵢ` with error at most `u |qᵢ| + η`
and `d` is `p₁ + p₂` with relative error `u`, then `d` is `q₁ + q₂` with error at most
`((1 + u) ^ 2 - 1) (|q₁| + |q₂|) + 2 (1 + u) η`. -/
theorem abs_two_mul_sum_step {u η q₁ q₂ p₁ p₂ d : ℝ} (hu : 0 ≤ u)
    (h₁ : |p₁ - q₁| ≤ u * |q₁| + η) (h₂ : |p₂ - q₂| ≤ u * |q₂| + η)
    (hd : |d - (p₁ + p₂)| ≤ u * |p₁ + p₂|) :
    |d - (q₁ + q₂)| ≤ ((1 + u) ^ 2 - 1) * (|q₁| + |q₂|) + 2 * (1 + u) * η := by
  have e₁ : |p₁ + p₂ - (q₁ + q₂)| ≤ u * (|q₁| + |q₂|) + 2 * η := by
    have := abs_add_le (p₁ - q₁) (p₂ - q₂)
    rw [show p₁ - q₁ + (p₂ - q₂) = p₁ + p₂ - (q₁ + q₂) by ring] at this
    linarith
  have hq : |q₁ + q₂| ≤ |q₁| + |q₂| := abs_add_le q₁ q₂
  have a₁ : |p₁ + p₂| ≤ (1 + u) * (|q₁| + |q₂|) + 2 * η := by
    have := abs_sub_abs_le_abs_sub (p₁ + p₂) (q₁ + q₂)
    linarith
  have := abs_add_le (d - (p₁ + p₂)) (p₁ + p₂ - (q₁ + q₂))
  rw [show d - (p₁ + p₂) + (p₁ + p₂ - (q₁ + q₂)) = d - (q₁ + q₂) by ring] at this
  have := mul_le_mul_of_nonneg_left a₁ hu
  nlinarith

/-- One part of `(α x) a` when `α x` is computed: if `t = (t₁, t₂)` is `τ = (τ₁, τ₂)` part by part
with error at most `v A + E`, where `|τ₁| + |τ₂| ≤ A`, and `c` is `t₁ b₁ + t₂ b₂` with error at
most `v (|t₁ b₁| + |t₂ b₂|) + E`, then `c` is `τ₁ b₁ + τ₂ b₂` with error at most
`(2 v + 2 v ^ 2) A B + (1 + 2 v) E B + E`, where `B = |b₁| + |b₂|`. -/
theorem abs_mul_mul_part_step {v E A τ₁ τ₂ t₁ t₂ b₁ b₂ c : ℝ} (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hA : |τ₁| + |τ₂| ≤ A) (h₁ : |t₁ - τ₁| ≤ v * A + E) (h₂ : |t₂ - τ₂| ≤ v * A + E)
    (hc : |c - (t₁ * b₁ + t₂ * b₂)| ≤ v * (|t₁ * b₁| + |t₂ * b₂|) + E) :
    |c - (τ₁ * b₁ + τ₂ * b₂)| ≤
      (2 * v + 2 * v ^ 2) * A * (|b₁| + |b₂|) + (1 + 2 * v) * E * (|b₁| + |b₂|) + E := by
  have hB₁ := abs_nonneg b₁
  have hB₂ := abs_nonneg b₂
  have ht₁ : |t₁| ≤ |τ₁| + v * A + E := by
    have := abs_sub_abs_le_abs_sub t₁ τ₁; linarith
  have ht₂ : |t₂| ≤ |τ₂| + v * A + E := by
    have := abs_sub_abs_le_abs_sub t₂ τ₂; linarith
  have hA₀ : 0 ≤ A := (add_nonneg (abs_nonneg τ₁) (abs_nonneg τ₂)).trans hA
  -- the computed product against the exact product of the computed `t`
  have k₁ : |t₁ * b₁| + |t₂ * b₂| ≤ ((1 + 2 * v) * A + 2 * E) * (|b₁| + |b₂|) := by
    rw [abs_mul, abs_mul]
    have m₁ : |t₁| ≤ (1 + 2 * v) * A + 2 * E := by
      have := abs_nonneg τ₂; nlinarith
    have m₂ : |t₂| ≤ (1 + 2 * v) * A + 2 * E := by
      have := abs_nonneg τ₁; nlinarith
    have := mul_le_mul_of_nonneg_right m₁ hB₁
    have := mul_le_mul_of_nonneg_right m₂ hB₂
    nlinarith
  -- the exact product of the computed `t` against the exact product of `τ`
  have k₂ : |t₁ * b₁ + t₂ * b₂ - (τ₁ * b₁ + τ₂ * b₂)| ≤ (v * A + E) * (|b₁| + |b₂|) := by
    have := abs_add_le ((t₁ - τ₁) * b₁) ((t₂ - τ₂) * b₂)
    rw [show (t₁ - τ₁) * b₁ + (t₂ - τ₂) * b₂ = t₁ * b₁ + t₂ * b₂ - (τ₁ * b₁ + τ₂ * b₂) by ring,
      abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right h₁ hB₁
    have := mul_le_mul_of_nonneg_right h₂ hB₂
    nlinarith
  have k₃ := abs_add_le (c - (t₁ * b₁ + t₂ * b₂)) (t₁ * b₁ + t₂ * b₂ - (τ₁ * b₁ + τ₂ * b₂))
  rw [show c - (t₁ * b₁ + t₂ * b₂) + (t₁ * b₁ + t₂ * b₂ - (τ₁ * b₁ + τ₂ * b₂)) =
    c - (τ₁ * b₁ + τ₂ * b₂) by ring] at k₃
  have k₄ := mul_le_mul_of_nonneg_left k₁ hv
  have e : (2 * v + 2 * v ^ 2) * A * (|b₁| + |b₂|) + (1 + 2 * v) * E * (|b₁| + |b₂|) + E =
      v * (((1 + 2 * v) * A + 2 * E) * (|b₁| + |b₂|)) + E + (v * A + E) * (|b₁| + |b₂|) := by
    ring
  rw [e]; linarith

/-- One part of `y + α D` when `D` is a computed dot product: if `D = (D₁, D₂)` is `T = (T₁, T₂)`
part by part with error at most `(g - 1) S + E'`, where `|T₁| + |T₂| ≤ S`, `w` is `D₁ b₁ + D₂ b₂`
with error at most `((1 + u) ^ 2 - 1) (|D₁ b₁| + |D₂ b₂|) + E` and `f` is `y + w` with relative
error `u`, then `f` is `y + (T₁ b₁ + T₂ b₂)` with error at most
`((1 + u) ^ 3 g - 1) (|y| + S B) + (1 + u) ^ 3 E' B + (1 + u) E`, where `B = |b₁| + |b₂|`. -/
theorem abs_add_mul_dot_part_step {u g S E' E D₁ D₂ T₁ T₂ b₁ b₂ w y f : ℝ} (hu : 0 ≤ u)
    (hg : 1 ≤ g) (hT : |T₁| + |T₂| ≤ S) (h₁ : |D₁ - T₁| ≤ (g - 1) * S + E')
    (h₂ : |D₂ - T₂| ≤ (g - 1) * S + E')
    (hw : |w - (D₁ * b₁ + D₂ * b₂)| ≤ ((1 + u) ^ 2 - 1) * (|D₁ * b₁| + |D₂ * b₂|) + E)
    (hf : |f - (y + w)| ≤ u * |y + w|) :
    |f - (y + (T₁ * b₁ + T₂ * b₂))| ≤
      ((1 + u) ^ 3 * g - 1) * (|y| + S * (|b₁| + |b₂|)) + (1 + u) ^ 3 * E' * (|b₁| + |b₂|) +
        (1 + u) * E := by
  have hB₁ := abs_nonneg b₁
  have hB₂ := abs_nonneg b₂
  have hT₁ := abs_nonneg T₁
  have hT₂ := abs_nonneg T₂
  generalize hδ : (g - 1) * S + E' = δ at h₁ h₂
  have m₁ : |D₁| ≤ S + δ := by have := abs_sub_abs_le_abs_sub D₁ T₁; linarith
  have m₂ : |D₂| ≤ S + δ := by have := abs_sub_abs_le_abs_sub D₂ T₂; linarith
  have k₁ : |D₁ * b₁| + |D₂ * b₂| ≤ (S + δ) * (|b₁| + |b₂|) := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right m₁ hB₁
    have := mul_le_mul_of_nonneg_right m₂ hB₂
    linarith
  have k₂ : |D₁ * b₁ + D₂ * b₂ - (T₁ * b₁ + T₂ * b₂)| ≤ δ * (|b₁| + |b₂|) := by
    have := abs_add_le ((D₁ - T₁) * b₁) ((D₂ - T₂) * b₂)
    rw [show (D₁ - T₁) * b₁ + (D₂ - T₂) * b₂ = D₁ * b₁ + D₂ * b₂ - (T₁ * b₁ + T₂ * b₂) by ring,
      abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right h₁ hB₁
    have := mul_le_mul_of_nonneg_right h₂ hB₂
    linarith
  have kX : |T₁ * b₁ + T₂ * b₂| ≤ S * (|b₁| + |b₂|) := by
    have := abs_add_le (T₁ * b₁) (T₂ * b₂)
    rw [abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right (show |T₁| ≤ S by linarith) hB₁
    have := mul_le_mul_of_nonneg_right (show |T₂| ≤ S by linarith) hB₂
    linarith
  generalize T₁ * b₁ + T₂ * b₂ = X at *
  generalize |b₁| + |b₂| = B at *
  have hv : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
  have eW : |w - X| ≤ ((1 + u) ^ 2 - 1) * ((S + δ) * B) + E + δ * B := by
    have := abs_add_le (w - (D₁ * b₁ + D₂ * b₂)) (D₁ * b₁ + D₂ * b₂ - X)
    rw [show w - (D₁ * b₁ + D₂ * b₂) + (D₁ * b₁ + D₂ * b₂ - X) = w - X by ring] at this
    have := mul_le_mul_of_nonneg_left k₁ hv
    linarith
  have hyw : |y + w| ≤ |y| + S * B + (((1 + u) ^ 2 - 1) * ((S + δ) * B) + E + δ * B) := by
    have := abs_add_le y w
    have := abs_sub_abs_le_abs_sub w X
    linarith
  have k₃ := abs_add_le (f - (y + w)) (w - X)
  rw [show f - (y + w) + (w - X) = f - (y + X) by ring] at k₃
  have k₄ := mul_le_mul_of_nonneg_left hyw hu
  have hy : u * |y| ≤ ((1 + u) ^ 3 * g - 1) * |y| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y)
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 3 * g := le_mul_of_one_le_right (by positivity) hg
    nlinarith
  subst hδ
  have e : ((1 + u) ^ 3 * g - 1) * (|y| + S * B) + (1 + u) ^ 3 * E' * B + (1 + u) * E =
      ((1 + u) ^ 3 * g - 1) * |y| + u * (S * B + (((1 + u) ^ 2 - 1) * ((S + ((g - 1) * S + E')) *
        B) + E + ((g - 1) * S + E') * B)) + (((1 + u) ^ 2 - 1) * ((S + ((g - 1) * S + E')) * B) +
        E + ((g - 1) * S + E') * B) := by ring
  rw [e]; nlinarith

end BridgeFloat
