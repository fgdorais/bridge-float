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
# Recursive summation

Real lemmas for the error of a left-to-right sum: one step of the induction, and sums over a list
of perturbed terms.
-/

public section

namespace BridgeFloat

/-- One step of recursive summation: if `c` is `a + x` with relative error `u`, and `f` is
`c + r` with error at most `(g - 1) (|c| + R)`, then `f` is `a + x + r` with error at most
`((1 + u) g - 1) (|a| + |x| + R)`. -/
theorem abs_sum_step {u g a x c f r R : ℝ} (hu : 0 ≤ u) (hg : 1 ≤ g) (hR : 0 ≤ R)
    (hc : |c - (a + x)| ≤ u * |a + x|) (hf : |f - (c + r)| ≤ (g - 1) * (|c| + R)) :
    |f - (a + x + r)| ≤ ((1 + u) * g - 1) * (|a| + |x| + R) := by
  have ht : |a + x| ≤ |a| + |x| := abs_add_le a x
  have h1 : u * |a + x| ≤ u * (|a| + |x|) := mul_le_mul_of_nonneg_left ht hu
  have hc' : |c| ≤ (1 + u) * (|a| + |x|) := by
    have := abs_sub_abs_le_abs_sub c (a + x)
    nlinarith
  have h2 : (g - 1) * |c| ≤ (g - 1) * ((1 + u) * (|a| + |x|)) :=
    mul_le_mul_of_nonneg_left hc' (by linarith)
  have h3 : (g - 1) * R ≤ ((1 + u) * g - 1) * R :=
    mul_le_mul_of_nonneg_right (by nlinarith) hR
  have h4 : |f - (a + x + r)| ≤ |f - (c + r)| + |c - (a + x)| := by
    have := abs_add_le (f - (c + r)) (c - (a + x))
    rwa [show f - (c + r) + (c - (a + x)) = f - (a + x + r) by ring] at this
  have e1 : (g - 1) * (|c| + R) = (g - 1) * |c| + (g - 1) * R := by ring
  have e2 : ((1 + u) * g - 1) * (|a| + |x| + R) =
      (g - 1) * ((1 + u) * (|a| + |x|)) + u * (|a| + |x|) + ((1 + u) * g - 1) * R := by ring
  linarith

/-- Summing perturbed terms: if each `f a` is `g a` with error at most `u |g a| + η`, then
`∑ f` is `∑ g` with error at most `u ∑ |g| + n η`, and `∑ |f| ≤ (1 + u) ∑ |g| + n η`. -/
theorem abs_sum_map_sub_le {α : Type*} (l : List α) (f g : α → ℝ) {u η : ℝ}
    (h : ∀ a ∈ l, |f a - g a| ≤ u * |g a| + η) :
    |(l.map f).sum - (l.map g).sum| ≤ u * (l.map fun a => |g a|).sum + l.length * η ∧
      (l.map fun a => |f a|).sum ≤ (1 + u) * (l.map fun a => |g a|).sum + l.length * η := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have hfa : |f a| ≤ |g a| + |f a - g a| := by
      have := abs_sub_abs_le_abs_sub (f a) (g a); linarith
    have k : |f a + (l.map f).sum - (g a + (l.map g).sum)| ≤
        |f a - g a| + |(l.map f).sum - (l.map g).sum| := by
      have := abs_add_le (f a - g a) ((l.map f).sum - (l.map g).sum)
      rwa [show f a - g a + ((l.map f).sum - (l.map g).sum) =
        f a + (l.map f).sum - (g a + (l.map g).sum) by ring] at this
    constructor
    · have e : u * (|g a| + (l.map fun a => |g a|).sum) + ((l.length : ℝ) + 1) * η =
          u * |g a| + η + (u * (l.map fun a => |g a|).sum + l.length * η) := by ring
      rw [e]; linarith
    · have e : (1 + u) * (|g a| + (l.map fun a => |g a|).sum) + ((l.length : ℝ) + 1) * η =
          |g a| + (u * |g a| + η) + ((1 + u) * (l.map fun a => |g a|).sum + l.length * η) := by
        ring
      rw [e]; linarith

/-- Summing terms perturbed relative to weights: if `|g a| ≤ w a` and each `f a` is `g a` with
error at most `v w a`, then `∑ f` is `∑ g` with error at most `v ∑ w`, and
`∑ |f| ≤ (1 + v) ∑ w`. -/
theorem abs_sum_map_sub_le_weight {α : Type*} (l : List α) (f g w : α → ℝ) {v : ℝ}
    (hg : ∀ a ∈ l, |g a| ≤ w a) (h : ∀ a ∈ l, |f a - g a| ≤ v * w a) :
    |(l.map f).sum - (l.map g).sum| ≤ v * (l.map w).sum ∧
      (l.map fun a => |f a|).sum ≤ (1 + v) * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem a hb))
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    have hga := hg a List.mem_cons_self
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
    · have e : (1 + v) * (w a + (l.map w).sum) = w a + v * w a + (1 + v) * (l.map w).sum := by
        ring
      rw [e]; linarith

/-- Chaining the error of a sum of perturbed terms: if `F` is `s + Q` with error at most
`(G - 1) (|s| + B)`, `Q` is `P` with error at most `(c - 1) W` and `B ≤ c W`, then `F` is
`s + P` with error at most `(G c - 1) (|s| + W)`. -/
theorem abs_sum_chain {F s Q P B W G c : ℝ} (hG : 1 ≤ G) (hc : 1 ≤ c)
    (hS : |F - (s + Q)| ≤ (G - 1) * (|s| + B)) (hD : |Q - P| ≤ (c - 1) * W) (hB : B ≤ c * W) :
    |F - (s + P)| ≤ (G * c - 1) * (|s| + W) := by
  have k₁ : |F - (s + P)| ≤ |F - (s + Q)| + |Q - P| := by
    have := abs_add_le (F - (s + Q)) (Q - P)
    rwa [show F - (s + Q) + (Q - P) = F - (s + P) by ring] at this
  have k₂ : (G - 1) * (|s| + B) ≤ (G - 1) * (|s| + c * W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃ : (G - 1) * |s| ≤ (G * c - 1) * |s| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg s)
  have e : (G * c - 1) * (|s| + W) = (G * c - 1) * |s| + (G - 1) * (c * W) + (c - 1) * W := by
    ring
  have e' : (G - 1) * (|s| + c * W) = (G - 1) * |s| + (G - 1) * (c * W) := by ring
  rw [e]; linarith

end BridgeFloat
