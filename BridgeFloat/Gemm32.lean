/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/Gemm.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Gemv32
public import BridgeFloat.Real.Gemm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# gemm

Error bounds for one element of `gemm`. The forms without transpose of `A` sweep the columns as
`gemv` does: `((s + (α * b₁) * a₁) + (α * b₂) * a₂) + ⋯` from `s = β c`, and
`Float32.abs_toReal_gemv_sub_le` bounds them. The forms with `A` transposed take a dot product
`D = (0 + a₁ * b₁) + a₂ * b₂ + ⋯` first, then compute `α * D + β * c`, or `α * D` when `β = 0`.
With `u = 2 ^ (-24)`, `η = 2 ^ (-150)` and `n` terms, if the result is finite:

* `α * D + β * c` is within
  `((1 + u) ^ (n + 3) - 1) (|α| ∑ |aᵢ bᵢ| + |β c|) + (1 + u) ^ (n + 2) |α| n η + 2 (1 + u) η` of
  `α ∑ aᵢ bᵢ + β c`;
* `α * D` is within `((1 + u) ^ (n + 2) - 1) |α| ∑ |aᵢ bᵢ| + (1 + u) ^ (n + 1) |α| n η + η` of
  `α ∑ aᵢ bᵢ`.

No overflow hypotheses are needed: a finite result has finite intermediate values.
-/

public section

namespace Float32

open BridgeFloat

/-- The absolute value of a sum of products is at most the sum of their absolute values. -/
theorem abs_sum_map_mul_le (ps : List (Float32 × Float32)) :
    |(ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      (ps.map fun p => |p.1.toReal * p.2.toReal|).sum := by
  induction ps with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- One element of `gemm` with `A` transposed and `β = 0`: if
`α * ps.foldl (fun t p => t + p.1 * p.2) 0` is finite, it is within
`((1 + u) ^ (n + 2) - 1) |α| ∑ |aᵢ bᵢ| + (1 + u) ^ (n + 1) |α| n η + η` of `α ∑ aᵢ bᵢ`, where
`pᵢ = (aᵢ, bᵢ)`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_toReal_gemmT_zero_sub_le (α : Float32) (ps : List (Float32 × Float32))
    (h : (α * ps.foldl (fun t p => t + p.1 * p.2) 0).isFinite) :
    |(α * ps.foldl (fun t p => t + p.1 * p.2) 0).toReal -
        α.toReal * (ps.map fun p => p.1.toReal * p.2.toReal).sum| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|α.toReal| * (ps.map fun p => |p.1.toReal * p.2.toReal|).sum) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * |α.toReal| * ps.length * 2 ^ (-150 : Int) +
        2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hm := abs_toReal_mul_sub_le_add _ _ h
  have hD := abs_toReal_foldl_add_mul_sub_le 0 ps (abs_toReal_mul_sub_le _ _ h).2.1
  rw [toReal_zero, abs_zero, zero_add, zero_add] at hD
  have := abs_mul_dot_step hu (abs_sum_map_mul_le ps) hD hm
  have e₁ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) : ℝ) =
      (1 + 2 ^ (-24 : Int)) * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := by ring
  have e₂ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) : ℝ) * |α.toReal| * ps.length *
      2 ^ (-150 : Int) = (1 + 2 ^ (-24 : Int)) * |α.toReal| *
        ((1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int)) := by ring
  rw [e₁, e₂]
  exact this

/-- One element of `gemm` with `A` transposed: if
`α * ps.foldl (fun t p => t + p.1 * p.2) 0 + β * c` is finite, it is within
`((1 + u) ^ (n + 3) - 1) (|α| ∑ |aᵢ bᵢ| + |β c|) + (1 + u) ^ (n + 2) |α| n η + 2 (1 + u) η` of
`α ∑ aᵢ bᵢ + β c`, where `pᵢ = (aᵢ, bᵢ)`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_toReal_gemmT_sub_le (α β c : Float32) (ps : List (Float32 × Float32))
    (h : (α * ps.foldl (fun t p => t + p.1 * p.2) 0 + β * c).isFinite) :
    |(α * ps.foldl (fun t p => t + p.1 * p.2) 0 + β * c).toReal -
        (α.toReal * (ps.map fun p => p.1.toReal * p.2.toReal).sum + β.toReal * c.toReal)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) *
          (|α.toReal| * (ps.map fun p => |p.1.toReal * p.2.toReal|).sum +
            |β.toReal * c.toReal|) +
        (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * |α.toReal| * ps.length * 2 ^ (-150 : Int) +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  obtain ⟨hp, hq, hf⟩ := abs_toReal_add_sub_le _ _ h
  have hm := abs_toReal_mul_sub_le_add _ _ hp
  have hc := abs_toReal_mul_sub_le_add _ _ hq
  have hD := abs_toReal_foldl_add_mul_sub_le 0 ps (abs_toReal_mul_sub_le _ _ hp).2.1
  rw [toReal_zero, abs_zero, zero_add, zero_add] at hD
  have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := one_le_pow₀ (by linarith)
  have := abs_mul_dot_add_mul_step hu hg (abs_sum_map_mul_le ps) hD hm hc hf
  have e₁ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) : ℝ) =
      (1 + 2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) := by ring
  have e₂ : ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) : ℝ) * |α.toReal| * ps.length *
      2 ^ (-150 : Int) = (1 + 2 ^ (-24 : Int)) ^ 2 * |α.toReal| *
        ((1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * 2 ^ (-150 : Int)) := by ring
  rw [e₁, e₂]
  exact this

end Float32
