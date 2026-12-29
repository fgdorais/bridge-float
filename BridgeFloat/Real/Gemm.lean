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
# Matrix-matrix products

Real lemmas for the error of the transposed forms of `gemm`, which scale a dot product and then
add a scaled element of `C`: `α D` and `α D + β c`, real and part by part for complex numbers.
-/

public section

namespace BridgeFloat

/-- A scaled dot product: if `D` is `T` with error at most `(g - 1) S + E`, where `|T| ≤ S`, and
`p` is `α D` with error at most `u |α D| + η`, then `p` is `α T` with error at most
`((1 + u) g - 1) |α| S + (1 + u) |α| E + η`. -/
theorem abs_mul_dot_step {u η g S E T D α p : ℝ} (hu : 0 ≤ u) (hT : |T| ≤ S)
    (hD : |D - T| ≤ (g - 1) * S + E) (hp : |p - α * D| ≤ u * |α * D| + η) :
    |p - α * T| ≤ ((1 + u) * g - 1) * (|α| * S) + (1 + u) * |α| * E + η := by
  have hA : 0 ≤ |α| := abs_nonneg α
  have k₁ : |p - α * T| ≤ |p - α * D| + |α| * |D - T| := by
    have := abs_add_le (p - α * D) (α * (D - T))
    rwa [show p - α * D + α * (D - T) = p - α * T by ring, abs_mul] at this
  have k₂ : |α * D| ≤ |α| * (g * S + E) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have := abs_sub_abs_le_abs_sub D T
    linarith
  have k₃ := mul_le_mul_of_nonneg_left k₂ hu
  have k₄ := mul_le_mul_of_nonneg_left hD hA
  have e : ((1 + u) * g - 1) * (|α| * S) + (1 + u) * |α| * E + η =
      u * (|α| * (g * S + E)) + η + |α| * ((g - 1) * S + E) := by ring
  rw [e]; linarith

/-- A scaled dot product plus a scaled element: if `D` is `T` with error at most
`(g - 1) S + E`, where `|T| ≤ S`, `p` is `α D` and `q` is `β c` with error at most
`u |α D| + η` and `u |β c| + η`, and `f` is `p + q` with relative error `u`, then `f` is
`α T + β c` with error at most `((1 + u) ^ 2 g - 1) (|α| S + |β c|) + (1 + u) ^ 2 |α| E +
2 (1 + u) η`. -/
theorem abs_mul_dot_add_mul_step {u η g S E T D α p β c q f : ℝ} (hu : 0 ≤ u) (hg : 1 ≤ g)
    (hT : |T| ≤ S) (hD : |D - T| ≤ (g - 1) * S + E) (hp : |p - α * D| ≤ u * |α * D| + η)
    (hq : |q - β * c| ≤ u * |β * c| + η) (hf : |f - (p + q)| ≤ u * |p + q|) :
    |f - (α * T + β * c)| ≤ ((1 + u) ^ 2 * g - 1) * (|α| * S + |β * c|) +
      (1 + u) ^ 2 * |α| * E + 2 * (1 + u) * η := by
  have kp := abs_mul_dot_step hu hT hD hp
  have hA : 0 ≤ |α| := abs_nonneg α
  have hS : 0 ≤ S := (abs_nonneg T).trans hT
  have k₁ : |f - (α * T + β * c)| ≤ |f - (p + q)| + |p - α * T| + |q - β * c| := by
    have := abs_add_le (f - (p + q)) (p - α * T)
    have := abs_add_le (f - (p + q) + (p - α * T)) (q - β * c)
    rw [show f - (p + q) + (p - α * T) + (q - β * c) = f - (α * T + β * c) by ring] at this
    linarith
  have hαT : |α * T| ≤ |α| * S := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT hA
  have hpq : |p + q| ≤ |α| * S + (((1 + u) * g - 1) * (|α| * S) + (1 + u) * |α| * E + η) +
      ((1 + u) * |β * c| + η) := by
    have := abs_add_le p q
    have := abs_sub_abs_le_abs_sub p (α * T)
    have := abs_sub_abs_le_abs_sub q (β * c)
    linarith
  have k₂ := mul_le_mul_of_nonneg_left hpq hu
  have hg' : 0 ≤ u * g * (|α| * S) := by positivity
  have hb : 0 ≤ u * u * |β * c| := by positivity
  have hb' : 0 ≤ u * |β * c| := by positivity
  have e : ((1 + u) ^ 2 * g - 1) * (|α| * S + |β * c|) + (1 + u) ^ 2 * |α| * E +
      2 * (1 + u) * η = u * (|α| * S + (((1 + u) * g - 1) * (|α| * S) + (1 + u) * |α| * E + η) +
        ((1 + u) * |β * c| + η)) + (((1 + u) * g - 1) * (|α| * S) + (1 + u) * |α| * E + η) +
        (u * |β * c| + η) + ((1 + u) ^ 2 * g - 1 - ((1 + u) ^ 2 - 1)) * |β * c| := by ring
  have hgb : 0 ≤ ((1 + u) ^ 2 * g - 1 - ((1 + u) ^ 2 - 1)) * |β * c| := by
    refine mul_nonneg ?_ (abs_nonneg _)
    nlinarith
  rw [e]; linarith

/-- One part of `α D` when `D` is a computed complex dot product: if `D = (D₁, D₂)` is
`T = (T₁, T₂)` part by part with error at most `(g - 1) S + E'`, where `|T₁| + |T₂| ≤ S`, and `w`
is `D₁ b₁ + D₂ b₂` with error at most `((1 + u) ^ 2 - 1) (|D₁ b₁| + |D₂ b₂|) + E`, then `w` is
`T₁ b₁ + T₂ b₂` with error at most `((1 + u) ^ 2 g - 1) S B + (1 + u) ^ 2 E' B + E`, where
`B = |b₁| + |b₂|`. -/
theorem abs_mul_dot_part_step {u g S E' E D₁ D₂ T₁ T₂ b₁ b₂ w : ℝ} (hu : 0 ≤ u)
    (hT : |T₁| + |T₂| ≤ S) (h₁ : |D₁ - T₁| ≤ (g - 1) * S + E')
    (h₂ : |D₂ - T₂| ≤ (g - 1) * S + E')
    (hw : |w - (D₁ * b₁ + D₂ * b₂)| ≤ ((1 + u) ^ 2 - 1) * (|D₁ * b₁| + |D₂ * b₂|) + E) :
    |w - (T₁ * b₁ + T₂ * b₂)| ≤
      ((1 + u) ^ 2 * g - 1) * (S * (|b₁| + |b₂|)) + (1 + u) ^ 2 * E' * (|b₁| + |b₂|) + E := by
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
  have hv : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
  have := abs_add_le (w - (D₁ * b₁ + D₂ * b₂)) (D₁ * b₁ + D₂ * b₂ - (T₁ * b₁ + T₂ * b₂))
  rw [show w - (D₁ * b₁ + D₂ * b₂) + (D₁ * b₁ + D₂ * b₂ - (T₁ * b₁ + T₂ * b₂)) =
    w - (T₁ * b₁ + T₂ * b₂) by ring] at this
  have := mul_le_mul_of_nonneg_left k₁ hv
  subst hδ
  have e : ((1 + u) ^ 2 * g - 1) * (S * (|b₁| + |b₂|)) + (1 + u) ^ 2 * E' * (|b₁| + |b₂|) + E =
      ((1 + u) ^ 2 - 1) * ((S + ((g - 1) * S + E')) * (|b₁| + |b₂|)) + E +
        ((g - 1) * S + E') * (|b₁| + |b₂|) := by ring
  rw [e]; linarith

/-- One part of `α D + β c` for complex numbers: with `w` as in `abs_mul_dot_part_step`, if `z`
is `Z` with error at most `((1 + u) ^ 2 - 1) Z' + E`, where `|Z| ≤ Z'`, and `f` is `w + z` with
relative error `u`, then `f` is `T₁ b₁ + T₂ b₂ + Z` with error at most
`((1 + u) ^ 3 g - 1) (S B + Z') + (1 + u) ^ 3 E' B + 2 (1 + u) E`, where `B = |b₁| + |b₂|`. -/
theorem abs_mul_dot_part_add_step {u g S E' E D₁ D₂ T₁ T₂ b₁ b₂ w Z Z' z f : ℝ} (hu : 0 ≤ u)
    (hg : 1 ≤ g) (hT : |T₁| + |T₂| ≤ S) (h₁ : |D₁ - T₁| ≤ (g - 1) * S + E')
    (h₂ : |D₂ - T₂| ≤ (g - 1) * S + E')
    (hw : |w - (D₁ * b₁ + D₂ * b₂)| ≤ ((1 + u) ^ 2 - 1) * (|D₁ * b₁| + |D₂ * b₂|) + E)
    (hZ : |Z| ≤ Z') (hz : |z - Z| ≤ ((1 + u) ^ 2 - 1) * Z' + E)
    (hf : |f - (w + z)| ≤ u * |w + z|) :
    |f - (T₁ * b₁ + T₂ * b₂ + Z)| ≤
      ((1 + u) ^ 3 * g - 1) * (S * (|b₁| + |b₂|) + Z') + (1 + u) ^ 3 * E' * (|b₁| + |b₂|) +
        2 * (1 + u) * E := by
  have eW := abs_mul_dot_part_step hu hT h₁ h₂ hw
  have kX : |T₁ * b₁ + T₂ * b₂| ≤ S * (|b₁| + |b₂|) := by
    have := abs_add_le (T₁ * b₁) (T₂ * b₂)
    rw [abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right (show |T₁| ≤ S by linarith [abs_nonneg T₂])
      (abs_nonneg b₁)
    have := mul_le_mul_of_nonneg_right (show |T₂| ≤ S by linarith [abs_nonneg T₁])
      (abs_nonneg b₂)
    linarith
  generalize T₁ * b₁ + T₂ * b₂ = X at *
  generalize |b₁| + |b₂| = B at *
  have k₁ : |f - (X + Z)| ≤ |f - (w + z)| + |w - X| + |z - Z| := by
    have := abs_add_le (f - (w + z)) (w - X)
    have := abs_add_le (f - (w + z) + (w - X)) (z - Z)
    rw [show f - (w + z) + (w - X) + (z - Z) = f - (X + Z) by ring] at this
    linarith
  have hwz : |w + z| ≤ S * B + (((1 + u) ^ 2 * g - 1) * (S * B) + (1 + u) ^ 2 * E' * B + E) +
      (Z' + (((1 + u) ^ 2 - 1) * Z' + E)) := by
    have := abs_add_le w z
    have := abs_sub_abs_le_abs_sub w X
    have := abs_sub_abs_le_abs_sub z Z
    linarith
  have k₂ := mul_le_mul_of_nonneg_left hwz hu
  have hZ' : 0 ≤ Z' := (abs_nonneg Z).trans hZ
  have hgZ : ((1 + u) ^ 3 - 1) * Z' ≤ ((1 + u) ^ 3 * g - 1) * Z' := by
    refine mul_le_mul_of_nonneg_right ?_ hZ'
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 3 * g := le_mul_of_one_le_right (by positivity) hg
    linarith
  have e : ((1 + u) ^ 3 * g - 1) * (S * B + Z') + (1 + u) ^ 3 * E' * B + 2 * (1 + u) * E =
      u * (S * B + (((1 + u) ^ 2 * g - 1) * (S * B) + (1 + u) ^ 2 * E' * B + E) +
        (Z' + (((1 + u) ^ 2 - 1) * Z' + E))) +
      (((1 + u) ^ 2 * g - 1) * (S * B) + (1 + u) ^ 2 * E' * B + E) +
      (((1 + u) ^ 2 - 1) * Z' + E) + (((1 + u) ^ 3 * g - 1) * Z' - ((1 + u) ^ 3 - 1) * Z') := by
    ring
  rw [e]; linarith

end BridgeFloat
