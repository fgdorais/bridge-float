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

Real lemmas for the error of a left-to-right sum: one step of the induction, sums over a list
of perturbed terms, and chaining the error of a sum of perturbed terms.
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

/-- Summing perturbed terms: if each `f a` is `g a` with error at most `u |g a| + η`, then
`∑ f` is `∑ g` with error at most `u ∑ |g| + n η`, and `∑ |f| ≤ (1 + u) ∑ |g| + n η`. -/
theorem abs_sum_map_sub_le {α : Type*} (l : List α) (f g : α → ℝ) {u η : ℝ}
    (h : ∀ a ∈ l, |f a - g a| ≤ u * |g a| + η) :
    |(l.map f).sum - (l.map g).sum| ≤ u * (l.map fun a => |g a|).sum + l.length * η ∧
      (l.map fun a => |f a|).sum ≤ (1 + u) * (l.map fun a => |g a|).sum + l.length * η := by
  have := abs_sum_map_sub_le_add l f g (fun _ => η) h
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using this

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

/-- Chaining the error of a sum of perturbed terms: if `F` is `s + Q` with error at most
`(G - 1) (|s| + B)`, `Q` is `P` with error at most `(c - 1) W` and `B ≤ c W`, then `F` is
`s + P` with error at most `(G c - 1) (|s| + W)`. -/
theorem abs_sum_chain {F s Q P B W G c : ℝ} (hG : 1 ≤ G) (hc : 1 ≤ c)
    (hS : |F - (s + Q)| ≤ (G - 1) * (|s| + B)) (hD : |Q - P| ≤ (c - 1) * W) (hB : B ≤ c * W) :
    |F - (s + P)| ≤ (G * c - 1) * (|s| + W) := by
  have := abs_sum_chain_add (F := F) (s := s) (Q := Q) (P := P) (B := B) (W := W) (u := c - 1)
    (R := 0) (E := 0) hG (by linarith) (by rwa [add_zero]) (by rwa [add_zero])
    (by rwa [add_sub_cancel, add_zero])
  rwa [add_sub_cancel, mul_zero, add_zero, add_zero] at this

end BridgeFloat
