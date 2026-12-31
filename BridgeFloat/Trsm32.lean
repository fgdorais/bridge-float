/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/Trsm.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Trsv32
public import BridgeFloat.Real.Trsm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# trsm

Error bounds for one element of `trsm`, the solution of a triangular system with several
right-hand sides `op(A) X = α B` or `X op(A) = α B`, as the reference BLAS computes it. Each
element is computed as an element of `trsv` is, with `α` applied in one of two ways:

* for `A X = α B`, `Aᵀ X = α B` and `X A = α B`, the right-hand side is scaled first: the element
  is `(fl(α b) - x₁ y₁ - x₂ y₂ - ⋯) / a`, or without the division when the diagonal is unit;
* for `X Aᵀ = α B`, the system is solved first and the solution scaled last: the element is
  `fl(α ((b - x₁ y₁ - ⋯) / a))`, where the `yⱼ` are the solved values before scaling.

The products are given as a list of pairs, so the same lemmas cover both loop orders and both
triangles. With `u = 2 ^ (-24)`, `η = 2 ^ (-150)`, `n` terms and `S = ∑ |xⱼ yⱼ|`, if the result is
finite:

* scaled first, unit diagonal: the element is within
  `((1 + u) ^ (n + 2) - 1) (|α b| + S) + (1 + u) ^ (n + 1) (n + 1) η` of `α b - ∑ xⱼ yⱼ`;
* scaled first, otherwise: `|α b - ∑ xⱼ yⱼ - a y| ≤ ((1 + u) ^ (n + 3) - 1) (|α b| + S) +
  (1 + u) ^ (n + 2) (n + 1) η + |a| η`;
* scaled last, unit diagonal: the element is within
  `|α| ((1 + u) ^ (n + 2) - 1) (|b| + S) + |α| (1 + u) ^ (n + 1) n η + η` of `α (b - ∑ xⱼ yⱼ)`;
* scaled last, otherwise: `|α (b - ∑ xⱼ yⱼ) - a y| ≤ |α| ((1 + u) ^ (n + 3) - 1) (|b| + S) +
  |α| (1 + u) ^ (n + 2) n η + ((1 + u) |α| + 1) |a| η`.

When `α = 0` the reference BLAS sets the result to zero, which is exact.
-/

public section

namespace Float32

open BridgeFloat

/-- The sum of the products is at most the sum of their absolute values. -/
theorem abs_sum_map_mul_le (ps : List (Float32 × Float32)) :
    |(ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      (ps.map fun p => |p.1.toReal * p.2.toReal|).sum := by
  induction ps with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- A finite `ps.foldl (fun t p => t - p.1 * p.2) s` has a finite start `s`. -/
theorem isFinite_of_isFinite_foldl_sub_mul {s : Float32} {ps : List (Float32 × Float32)}
    (h : (ps.foldl (fun t p => t - p.1 * p.2) s).isFinite) : s.isFinite := by
  have e : ps.foldl (fun t p => t - p.1 * p.2) s =
      (ps.map fun p => p.1 * p.2).foldl (· - ·) s := by rw [List.foldl_map]
  rw [e] at h
  exact (isFinite_of_isFinite_foldl_sub h).1

/-- One element of `trsm` with the right-hand side scaled first and a unit diagonal: if
`y = ps.foldl (fun t p => t - p.1 * p.2) (α * b)` is finite, it is within
`((1 + u) ^ (n + 2) - 1) (|α b| + ∑ |xⱼ yⱼ|) + (1 + u) ^ (n + 1) (n + 1) η` of `α b - ∑ xⱼ yⱼ`,
where `pⱼ = (xⱼ, yⱼ)`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsm_unit_sub_le (α b : Float32) (ps : List (Float32 × Float32))
    (h : (ps.foldl (fun t p => t - p.1 * p.2) (α * b)).isFinite) :
    |(ps.foldl (fun t p => t - p.1 * p.2) (α * b)).toReal -
        (α.toReal * b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|α.toReal * b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * (ps.length + 1) * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hZ := abs_toReal_foldl_sub_mul_sub_le (α * b) ps h
  have hs := abs_le_add_of_or hu hη
    (abs_toReal_mul_sub_le α b (isFinite_of_isFinite_foldl_sub_mul h)).2.2
  have hS : 0 ≤ (ps.map fun p => |p.1.toReal * p.2.toReal|).sum :=
    List.sum_nonneg fun _ hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := one_le_pow₀ (by linarith)
  have hG' : (1 + 2 ^ (-24 : Int) : ℝ) ^ ps.length ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) :=
    pow_le_pow_right₀ (by linarith) (by lia)
  have key := abs_add_abs_scaled_start_le hu hG hS hZ hs
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 2) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) by ring]
  have hn : (0 : ℝ) ≤ ps.length := by positivity
  generalize (ps.foldl (fun t p => t - p.1 * p.2) (α * b)).toReal = Y at *
  generalize (α * b).toReal = s at *
  generalize α.toReal * b.toReal = P at *
  generalize (ps.map fun p => p.1.toReal * p.2.toReal).sum = T at *
  generalize (ps.map fun p => |p.1.toReal * p.2.toReal|).sum = S at *
  generalize (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) = G at *
  generalize (1 + 2 ^ (-24 : Int) : ℝ) ^ ps.length = G₀ at *
  generalize (ps.length : ℝ) = n at *
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  have k := abs_add_le (Y - (s - T)) (s - P)
  rw [show Y - (s - T) + (s - P) = Y - (P - T) by ring] at k
  have : G₀ * n * η ≤ G * n * η := by
    have := mul_nonneg hn hη
    nlinarith
  nlinarith

/-- One element of `trsm` with the right-hand side scaled first and a non-unit diagonal `a`: if
`y = ps.foldl (fun t p => t - p.1 * p.2) (α * b) / a` is finite and `a` is finite, then
`|α b - ∑ xⱼ yⱼ - a y| ≤ ((1 + u) ^ (n + 3) - 1) (|α b| + ∑ |xⱼ yⱼ|) + (1 + u) ^ (n + 2) (n + 1) η +
|a| η`, where `pⱼ = (xⱼ, yⱼ)`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_trsm_residual_le (α b a : Float32) (ps : List (Float32 × Float32))
    (h : (ps.foldl (fun t p => t - p.1 * p.2) (α * b) / a).isFinite) (ha : a.isFinite) :
    |α.toReal * b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum -
        a.toReal * (ps.foldl (fun t p => t - p.1 * p.2) (α * b) / a).toReal| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) *
          (|α.toReal * b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (ps.length + 1) * 2 ^ (-150 : Int) +
        |a.toReal| * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hR := abs_trsv_residual_le (α * b) a ps h ha
  have hz := (abs_toReal_div_sub_le _ _ h ha).1
  have hs := abs_le_add_of_or hu hη
    (abs_toReal_mul_sub_le α b (isFinite_of_isFinite_foldl_sub_mul hz)).2.2
  have hS : 0 ≤ (ps.map fun p => |p.1.toReal * p.2.toReal|).sum :=
    List.sum_nonneg fun _ hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have hG' : (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) ≤
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := pow_le_pow_right₀ (by linarith) (by lia)
  rw [add_assoc] at hR
  have key := abs_add_abs_scaled_start_le hu hG hS hR hs
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 3) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) by ring]
  have hn : (0 : ℝ) ≤ ps.length := by positivity
  generalize a.toReal * (ps.foldl (fun t p => t - p.1 * p.2) (α * b) / a).toReal = Y at *
  generalize (α * b).toReal = s at *
  generalize α.toReal * b.toReal = P at *
  generalize (ps.map fun p => p.1.toReal * p.2.toReal).sum = T at *
  generalize (ps.map fun p => |p.1.toReal * p.2.toReal|).sum = S at *
  generalize (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 2) = G at *
  generalize (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) = G₀ at *
  generalize |a.toReal| = A at *
  generalize (ps.length : ℝ) = n at *
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  have k := abs_add_le (s - T - Y) (P - s)
  rw [show s - T - Y + (P - s) = P - T - Y by ring, abs_sub_comm P s] at k
  have : G₀ * n * η ≤ G * n * η := by
    have := mul_nonneg hn hη
    nlinarith
  nlinarith

/-- One element of `trsm` with the solution scaled last and a unit diagonal: if
`y = α * ps.foldl (fun t p => t - p.1 * p.2) b` is finite, it is within
`|α| ((1 + u) ^ (n + 2) - 1) (|b| + ∑ |xⱼ yⱼ|) + |α| (1 + u) ^ (n + 1) n η + η` of
`α (b - ∑ xⱼ yⱼ)`, where `pⱼ = (xⱼ, yⱼ)`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_trsmRightT_unit_sub_le (α b : Float32) (ps : List (Float32 × Float32))
    (h : (α * ps.foldl (fun t p => t - p.1 * p.2) b).isFinite) :
    |(α * ps.foldl (fun t p => t - p.1 * p.2) b).toReal -
        α.toReal * (b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum)| ≤
      |α.toReal| * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        |α.toReal| * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) +
        2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  obtain ⟨-, hz, hy⟩ := abs_toReal_mul_sub_le _ _ h
  have hy' := abs_le_add_of_or hu hη hy
  have hZ := abs_toReal_foldl_sub_mul_sub_le b ps hz
  have hW : |b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      |b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_map_mul_le ps))
  have key := abs_scale_after_sub_le hu hZ hW hy'
  refine key.trans (le_of_eq ?_)
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 2) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) by ring,
    show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ ps.length by ring]
  ring

/-- One element of `trsm` with the solution scaled last and a non-unit diagonal `a`: if
`y = α * (ps.foldl (fun t p => t - p.1 * p.2) b / a)` is finite and `a` is finite, then
`|α (b - ∑ xⱼ yⱼ) - a y| ≤ |α| ((1 + u) ^ (n + 3) - 1) (|b| + ∑ |xⱼ yⱼ|) +
|α| (1 + u) ^ (n + 2) n η + ((1 + u) |α| + 1) |a| η`, where `pⱼ = (xⱼ, yⱼ)` (the `yⱼ` before
scaling), `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsmRightT_residual_le (α b a : Float32) (ps : List (Float32 × Float32))
    (h : (α * (ps.foldl (fun t p => t - p.1 * p.2) b / a)).isFinite) (ha : a.isFinite) :
    |α.toReal * (b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum) -
        a.toReal * (α * (ps.foldl (fun t p => t - p.1 * p.2) b / a)).toReal| ≤
      |α.toReal| * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) *
          (|b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        |α.toReal| * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * ps.length * 2 ^ (-150 : Int) +
        ((1 + 2 ^ (-24 : Int)) * |α.toReal| + 1) * |a.toReal| * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  obtain ⟨-, hq, hy⟩ := abs_toReal_mul_sub_le _ _ h
  have hy' := abs_le_add_of_or hu hη hy
  have hR := abs_trsv_residual_le b a ps hq ha
  have hW : |b.toReal - (ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      |b.toReal| + (ps.map fun p => |p.1.toReal * p.2.toReal|).sum :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_map_mul_le ps))
  have key := abs_scale_after_residual_le hu hR hW hy'
  refine key.trans (le_of_eq ?_)
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 3) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) by ring,
    show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 2) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) by ring]
  ring

end Float32
