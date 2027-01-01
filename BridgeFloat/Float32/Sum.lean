/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/Float64/Sum.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Basic
public import BridgeFloat.Real.BLAS.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums and dot products of `Float32`s

Error bounds for recursive summation `((s + x₁) + x₂) + ⋯` and for the dot product
`((s + x₁ y₁) + x₂ y₂) + ⋯`, as `List.foldl`, in the order of reference BLAS. With
`u = 2 ^ (-24)`, `η = 2 ^ (-150)` and `n` terms, if the result is finite:

* the sum is within `((1 + u) ^ n - 1) (|s| + ∑ |xᵢ|)` of `s + ∑ xᵢ`;
* the dot product is within `((1 + u) ^ (n + 1) - 1) (|s| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of
  `s + ∑ xᵢ yᵢ`.

No overflow hypotheses are needed: a finite result has finite partial sums and terms.
-/

public section

namespace Float32

open BridgeFloat

/-- A finite sum has a finite start and finite terms. -/
theorem isFinite_of_isFinite_foldl_add {s : Float32} {xs : List Float32}
    (h : (xs.foldl (· + ·) s).isFinite) : s.isFinite ∧ ∀ x ∈ xs, x.isFinite := by
  induction xs generalizing s with
  | nil => exact ⟨h, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := ih (s := s + x) h
    obtain ⟨hs, hx⟩ := isFinite_of_isFinite_add h₁
    refine ⟨hs, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact h₂ y hy

/-- Recursive summation: if `xs.foldl (· + ·) s` is finite, it is within
`((1 + u) ^ n - 1) (|s| + ∑ |xᵢ|)` of `s + ∑ xᵢ`, where `n` is the number of terms and
`u = 2 ^ (-24)`. -/
theorem abs_toReal_foldl_add_sub_le (s : Float32) (xs : List Float32)
    (h : (xs.foldl (· + ·) s).isFinite) :
    |(xs.foldl (· + ·) s).toReal - (s.toReal + (xs.map toReal).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ xs.length - 1) *
        (|s.toReal| + (xs.map fun x => |x.toReal|).sum) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (s + x) h
    have hsx := (isFinite_of_isFinite_foldl_add (xs := xs) h).1
    have hc := (abs_toReal_add_sub_le s x hsx).2.2
    have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ xs.length := one_le_pow₀ (by linarith)
    have hR : (0 : ℝ) ≤ (xs.map fun x => |x.toReal|).sum :=
      List.sum_nonneg (fun _ hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _)
    have := abs_sum_step hu hg hR hc ih'
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, pow_succ]
    rw [show s.toReal + (x.toReal + (xs.map toReal).sum) =
      s.toReal + x.toReal + (xs.map toReal).sum by ring,
      show |s.toReal| + (|x.toReal| + (xs.map fun x => |x.toReal|).sum) =
      |s.toReal| + |x.toReal| + (xs.map fun x => |x.toReal|).sum by ring,
      mul_comm ((1 + 2 ^ (-24 : Int)) ^ xs.length)]
    exact this

/-- The dot product in the order of reference BLAS: if
`ps.foldl (fun t p => t + p.1 * p.2) s` is finite, it is within
`((1 + u) ^ (n + 1) - 1) (|s| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of `s + ∑ xᵢ yᵢ`, where `n` is the
number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_toReal_foldl_add_mul_sub_le (s : Float32) (ps : List (Float32 × Float32))
    (h : (ps.foldl (fun t p => t + p.1 * p.2) s).isFinite) :
    |(ps.foldl (fun t p => t + p.1 * p.2) s).toReal -
        (s.toReal + (ps.map fun p => p.1.toReal * p.2.toReal).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) - 1) *
          (|s.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have e : ps.foldl (fun t p => t + p.1 * p.2) s =
      (ps.map fun p => p.1 * p.2).foldl (· + ·) s := by rw [List.foldl_map]
  rw [e] at h ⊢
  have hS := abs_toReal_foldl_add_sub_le s _ h
  have hf := (isFinite_of_isFinite_foldl_add h).2
  obtain ⟨hD, hA⟩ := abs_sum_map_sub_le ps (fun p => (p.1 * p.2).toReal)
    (fun p => p.1.toReal * p.2.toReal) (u := 2 ^ (-24 : Int)) (η := 2 ^ (-150 : Int))
    (fun p hp => by
      have hm := (abs_toReal_mul_sub_le p.1 p.2 (hf _ (List.mem_map_of_mem hp))).2.2
      rcases hm with hm | hm
      · linarith
      · have := mul_nonneg hu (abs_nonneg (p.1.toReal * p.2.toReal)); linarith)
  simp only [List.map_map, Function.comp_def, List.length_map] at hS hD hA ⊢
  have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ ps.length := one_le_pow₀ (by linarith)
  rw [pow_succ]
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) ^ ps.length = G at *
  generalize ((ps.map fun p => p.1 * p.2).foldl (· + ·) s).toReal = F at *
  generalize (ps.map fun p => (p.1 * p.2).toReal).sum = Q at *
  generalize (ps.map fun p => p.1.toReal * p.2.toReal).sum = P at *
  generalize (ps.map fun p => |(p.1 * p.2).toReal|).sum = B at *
  generalize (ps.map fun p => |p.1.toReal * p.2.toReal|).sum = A at *
  generalize (ps.length : ℝ) = N at *
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  have k₁ : |F - (s.toReal + P)| ≤ |F - (s.toReal + Q)| + |Q - P| := by
    have := abs_add_le (F - (s.toReal + Q)) (Q - P)
    rwa [show F - (s.toReal + Q) + (Q - P) = F - (s.toReal + P) by ring] at this
  have k₂ : (G - 1) * (|s.toReal| + B) ≤ (G - 1) * (|s.toReal| + ((1 + u) * A + N * η)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃ : 0 ≤ G * u * |s.toReal| := by
    have := abs_nonneg s.toReal; have : 0 ≤ G := by linarith
    positivity
  have e₁ : (G * (1 + u) - 1) * (|s.toReal| + A) + G * N * η =
      (G - 1) * (|s.toReal| + ((1 + u) * A + N * η)) + (u * A + N * η) + G * u * |s.toReal| := by
    ring
  rw [e₁]
  linarith

/-- A recursive sum of computed terms: if `(cs.map c).foldl (· + ·) s` is finite and each `c p`
is `g p` with error at most `k₁ W p + k₂ N p + k₃`, where `|g p| ≤ W p`, the sum is within
`((1 + u) ^ n (1 + k₁) - 1) (|s| + ∑ W) + (1 + u) ^ n k₂ ∑ N + (1 + u) ^ n n k₃` of
`s + ∑ g`, where `n` is the number of terms and `u = 2 ^ (-24)`. -/
theorem abs_toReal_foldl_add_map_sub_le {β : Type*} (s : Float32) (ps : List β) (c : β → Float32)
    (g W N : β → ℝ) {k₁ k₂ k₃ : ℝ} (hk : 0 ≤ k₁) (h : ((ps.map c).foldl (· + ·) s).isFinite)
    (hg : ∀ p ∈ ps, |g p| ≤ W p)
    (he : ∀ p ∈ ps, |(c p).toReal - g p| ≤ k₁ * W p + k₂ * N p + k₃) :
    |((ps.map c).foldl (· + ·) s).toReal - (s.toReal + (ps.map g).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ ps.length * (1 + k₁) - 1) * (|s.toReal| + (ps.map W).sum) +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * k₂ * (ps.map N).sum +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * k₃ := by
  have hS := abs_toReal_foldl_add_sub_le s _ h
  simp only [List.map_map, Function.comp_def, List.length_map] at hS
  obtain ⟨hD, hB⟩ := abs_sum_map_sub_le_add ps (fun p => (c p).toReal) g
    (fun p => k₁ * W p + k₂ * N p + k₃) (u := 0) (fun p hp => by simpa using he p hp)
  have hE : (ps.map fun p => k₁ * W p + k₂ * N p + k₃).sum =
      k₁ * (ps.map W).sum + k₂ * (ps.map N).sum + ps.length * k₃ := by
    clear h hS hD hB he hg
    induction ps with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  have hW := sum_map_le_sum_map ps (fun p => |g p|) W hg
  rw [hE] at hD hB
  simp only [zero_mul, zero_add] at hD hB
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ ps.length :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
                    linarith)
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) ^ ps.length = G at *
  generalize ((ps.map c).foldl (· + ·) s).toReal = F at *
  generalize (ps.map fun p => (c p).toReal).sum = Q at *
  generalize (ps.map g).sum = P at *
  generalize (ps.map fun p => |(c p).toReal|).sum = B at *
  generalize (ps.map W).sum = SW at *
  generalize (ps.map N).sum = SN at *
  generalize (ps.length : ℝ) = n at *
  have k₁' : |F - (s.toReal + P)| ≤ |F - (s.toReal + Q)| + |Q - P| := by
    have := abs_add_le (F - (s.toReal + Q)) (Q - P)
    rwa [show F - (s.toReal + Q) + (Q - P) = F - (s.toReal + P) by ring] at this
  have k₂' : (G - 1) * (|s.toReal| + B) ≤
      (G - 1) * (|s.toReal| + (SW + (k₁ * SW + k₂ * SN + n * k₃))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃' : 0 ≤ G * k₁ * |s.toReal| := by
    have : 0 ≤ G := by linarith
    positivity
  have e : (G * (1 + k₁) - 1) * (|s.toReal| + SW) + G * k₂ * SN + G * n * k₃ =
      (G - 1) * (|s.toReal| + (SW + (k₁ * SW + k₂ * SN + n * k₃))) +
        (k₁ * SW + k₂ * SN + n * k₃) + G * k₁ * |s.toReal| := by ring
  rw [e]; linarith

/-- The absolute value of a sum of products is at most the sum of their absolute values. -/
theorem abs_sum_map_mul_le (ps : List (Float32 × Float32)) :
    |(ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      (ps.map fun p => |p.1.toReal * p.2.toReal|).sum := by
  induction ps with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

end Float32
