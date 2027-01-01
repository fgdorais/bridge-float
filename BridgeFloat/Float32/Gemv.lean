/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/Float64/Gemv.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Axpy
public import BridgeFloat.Float32.Sum
public import BridgeFloat.Real.BLAS.Gemv
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# gemv

Error bounds for one element of `gemv`, in the two loop orders of the reference BLAS, with the
row of the matrix and the vector as a list of pairs. With `u = 2 ^ (-24)`, `η = 2 ^ (-150)` and
`n` terms, if the result is finite:

* `gemv` (no transpose) sweeps the columns: `((s + (α * x₁) * a₁) + (α * x₂) * a₂) + ⋯` is within
  `((1 + u) ^ (n + 2) - 1) (|s| + ∑ |α xᵢ aᵢ|) + (1 + u) ^ (n + 1) η ∑ |aᵢ| + (1 + u) ^ n n η`
  of `s + α ∑ xᵢ aᵢ`;
* `gemvT` (transpose) takes a dot product first: `b + α * ((0 + a₁ * x₁) + a₂ * x₂ + ⋯)` is within
  `((1 + u) ^ (n + 3) - 1) (|b| + |α| ∑ |aᵢ xᵢ|) + (1 + u) η + (1 + u) ^ (n + 2) |α| n η` of
  `b + α ∑ aᵢ xᵢ`.

Here `s` and `b` are the start, `β y` as the reference BLAS computes it (exact when `β` is `0`
or `1`). No overflow hypotheses are needed: a finite result has finite intermediate values.
-/

public section

namespace Float32

open BridgeFloat

/-- One element of `gemv` without transpose: if `ps.foldl (fun t p => t + α * p.1 * p.2) s` is
finite, it is within
`((1 + u) ^ (n + 2) - 1) (|s| + ∑ |α xᵢ aᵢ|) + (1 + u) ^ (n + 1) η ∑ |aᵢ| + (1 + u) ^ n n η`
of `s + ∑ α xᵢ aᵢ`, where `pᵢ = (xᵢ, aᵢ)`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_toReal_gemv_sub_le (α s : Float32) (ps : List (Float32 × Float32))
    (h : (ps.foldl (fun t p => t + α * p.1 * p.2) s).isFinite) :
    |(ps.foldl (fun t p => t + α * p.1 * p.2) s).toReal -
        (s.toReal + (ps.map fun p => α.toReal * p.1.toReal * p.2.toReal).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|s.toReal| + (ps.map fun p => |α.toReal * p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * 2 ^ (-150 : Int) *
          (ps.map fun p => |p.2.toReal|).sum +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have e : ps.foldl (fun t p => t + α * p.1 * p.2) s =
      (ps.map fun p => (α * p.1, p.2)).foldl (fun t p => t + p.1 * p.2) s := by
    rw [List.foldl_map]
  rw [e] at h ⊢
  have hS := abs_toReal_foldl_add_mul_sub_le s _ h
  have e' : (ps.map fun p => (α * p.1, p.2)).foldl (fun t p => t + p.1 * p.2) s =
      ((ps.map fun p => (α * p.1, p.2)).map fun p => p.1 * p.2).foldl (· + ·) s := by
    simp only [List.foldl_map]
  have hf := (isFinite_of_isFinite_foldl_add (e' ▸ h)).2
  have term : ∀ p ∈ ps, |(α * p.1).toReal * p.2.toReal - α.toReal * p.1.toReal * p.2.toReal| ≤
      2 ^ (-24 : Int) * |α.toReal * p.1.toReal * p.2.toReal| +
        2 ^ (-150 : Int) * |p.2.toReal| := fun p hp => by
    have m : (α * p.1) * p.2 ∈ ((ps.map fun p => (α * p.1, p.2)).map fun p => p.1 * p.2) :=
      List.mem_map.2 ⟨(α * p.1, p.2), List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩
    have k := abs_toReal_mul_sub_le_add _ _ (isFinite_of_isFinite_mul (hf _ m)).1
    have k' := mul_le_mul_of_nonneg_right k (abs_nonneg p.2.toReal)
    rw [← abs_mul, sub_mul] at k'
    rw [abs_mul (α.toReal * p.1.toReal) p.2.toReal]
    linarith
  obtain ⟨hD, hB⟩ := abs_sum_map_sub_le_add ps _ _ _ term
  rw [List.sum_map_mul_left] at hD hB
  simp only [List.map_map, Function.comp_def, List.length_map] at hS hD hB ⊢
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := one_le_pow₀ (by linarith)
  have := abs_sum_chain_add hG hu hS hD hB
  rw [show ps.length + 2 = ps.length + 1 + 1 by rfl, pow_succ]
  linarith

/-- One element of `gemv` with transpose: if `b + α * ps.foldl (fun t p => t + p.1 * p.2) 0` is
finite, it is within
`((1 + u) ^ (n + 3) - 1) (|b| + |α| ∑ |aᵢ xᵢ|) + (1 + u) η + (1 + u) ^ (n + 2) |α| n η`
of `b + α ∑ aᵢ xᵢ`, where `pᵢ = (aᵢ, xᵢ)`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_toReal_gemvT_sub_le (b α : Float32) (ps : List (Float32 × Float32))
    (h : (b + α * ps.foldl (fun t p => t + p.1 * p.2) 0).isFinite) :
    |(b + α * ps.foldl (fun t p => t + p.1 * p.2) 0).toReal -
        (b.toReal + α.toReal * (ps.map fun p => p.1.toReal * p.2.toReal).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) *
          (|b.toReal| + |α.toReal| * (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * |α.toReal| * ps.length *
          2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  obtain ⟨-, hp, hf⟩ := abs_toReal_add_sub_le _ _ h
  have hm := abs_toReal_mul_sub_le_add _ _ hp
  have hD := abs_toReal_foldl_add_mul_sub_le 0 ps (abs_toReal_mul_sub_le _ _ hp).2.1
  rw [toReal_zero, abs_zero, zero_add, zero_add] at hD
  have hT : |(ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      (ps.map fun p => |p.1.toReal * p.2.toReal|).sum := by
    clear h hp hf hm hD
    induction ps with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := one_le_pow₀ (by linarith)
  have hD' : |(ps.foldl (fun t (p : Float32 × Float32) => t + p.1 * p.2) (0 : Float32)).toReal -
      (ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) - 1) *
          (ps.map fun p => |p.1.toReal * p.2.toReal|).sum +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int) := hD
  have := abs_add_mul_dot_step hu hg hT hD' hm hf
  have e₁ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) : ℝ) =
      (1 + 2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := by ring
  have e₂ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) : ℝ) * |α.toReal| * ps.length *
      2 ^ (-150 : Int) = (1 + 2 ^ (-24 : Int)) ^ 2 * |α.toReal| *
        ((1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int)) := by ring
  rw [e₁, e₂]
  exact this

end Float32
