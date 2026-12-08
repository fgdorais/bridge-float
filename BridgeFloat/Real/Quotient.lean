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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Perturbed products and quotients

Real lemmas used to assemble error bounds: products and quotients of perturbed values, and
chaining a final rounding with an earlier error.
-/

public section

namespace BridgeFloat


/-- A product of perturbed factors: `|a' c' - A C| ≤ ε (2 M + ε)` when each factor is within `ε`
of a value at most `M` in absolute value. -/
theorem abs_mul_sub_mul_le_of_near {a' c' A C ε M : ℝ} (ha : |a' - A| ≤ ε) (hc : |c' - C| ≤ ε)
    (hA : |A| ≤ M) (hC : |C| ≤ M) : |a' * c' - A * C| ≤ ε * (2 * M + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  have hc' : |c'| ≤ M + ε := by
    have := abs_add_le C (c' - C); rw [add_sub_cancel] at this; linarith
  rw [show a' * c' - A * C = (a' - A) * c' + A * (c' - C) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul ha hc' (abs_nonneg _) hε
  have h₂ := mul_le_mul hA hc (abs_nonneg _) ((abs_nonneg _).trans hA)
  nlinarith

/-- Perturbing a quotient: if `n` is within `E` of `N` and `q` within `γ Q` of `Q > 0` with
`γ < 1`, then `n / q` is within `(E + γ |N|) / ((1 - γ) Q)` of `N / Q`. -/
theorem abs_div_sub_div_le {n N q Q E γ : ℝ} (hQ : 0 < Q) (hγ : γ < 1) (hn : |n - N| ≤ E)
    (hq : |q - Q| ≤ γ * Q) : |n / q - N / Q| ≤ (E + γ * |N|) / ((1 - γ) * Q) := by
  have hq' : (1 - γ) * Q ≤ q := by
    have := neg_abs_le (q - Q); nlinarith
  have hpos : 0 < (1 - γ) * Q := mul_pos (by linarith) hQ
  have hq0 : 0 < q := lt_of_lt_of_le hpos hq'
  rw [show n / q - N / Q = ((n - N) * Q + N * (Q - q)) / (q * Q) by field_simp; ring]
  rw [abs_div, abs_of_pos (mul_pos hq0 hQ), div_le_div_iff₀ (mul_pos hq0 hQ) hpos]
  have h₁ : |(n - N) * Q + N * (Q - q)| ≤ E * Q + |N| * (γ * Q) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hQ, abs_sub_comm Q q]
    gcongr
  calc |(n - N) * Q + N * (Q - q)| * ((1 - γ) * Q) ≤ (E * Q + |N| * (γ * Q)) * ((1 - γ) * Q) :=
        mul_le_mul_of_nonneg_right h₁ hpos.le
    _ = (E + γ * |N|) * (Q * ((1 - γ) * Q)) := by ring
    _ ≤ (E + γ * |N|) * (q * Q) := by
        have hγ0 : 0 ≤ γ := by
          have := (abs_nonneg _).trans hq
          exact nonneg_of_mul_nonneg_left this hQ
        have hE : 0 ≤ E := (abs_nonneg _).trans hn
        have : 0 ≤ E + γ * |N| := by positivity
        refine mul_le_mul_of_nonneg_left ?_ this
        rw [mul_comm q Q]
        exact mul_le_mul_of_nonneg_left hq' hQ.le

/-- Combining a final rounding with an earlier error: if `x` is within `α |Y| + ε` of `Y` and `Y`
within `F` of `X`, then `x` is within `α |X| + (1 + α) F + ε` of `X`. -/
theorem abs_sub_le_of_near {x Y X α ε F : ℝ} (hα : 0 ≤ α) (hx : |x - Y| ≤ α * |Y| + ε)
    (hY : |Y - X| ≤ F) : |x - X| ≤ α * |X| + (1 + α) * F + ε := by
  have h₁ : |Y| ≤ |X| + F := by
    have := abs_add_le X (Y - X); rw [add_sub_cancel] at this; linarith
  have h₂ := abs_sub_le x Y X
  have := mul_le_mul_of_nonneg_left h₁ hα
  nlinarith

/-- The error chain of a scaled quotient: a numerator with relative error `2 u + u ^ 2` up to
`K + e`, a denominator with relative error `2 u + 2 u ^ 2`, and a final rounding with relative
error `2 u + u ^ 2` up to `ε`, give relative error `7 u` up to `2 (K + e) / Q * t + ε`. -/
theorem abs_quot_chain {x n q N Q t u K ε : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 32) (hQ : 0 < Q)
    (ht : 0 < t) (hK : 0 ≤ K) (hn : |n - N| ≤ (2 * u + u ^ 2) * |N| + K)
    (hq : |q - Q| ≤ (2 * u + 2 * u ^ 2) * Q)
    (hx : |x - n / q * t| ≤ (2 * u + u ^ 2) * |n / q * t| + ε) :
    |x - N / Q * t| ≤ 7 * u * |N / Q * t| + 2 * (K / Q * t) + ε := by
  have hγ : 2 * u + 2 * u ^ 2 < 1 := by nlinarith
  have hG : 0 < 1 - (2 * u + 2 * u ^ 2) := by linarith
  have h1 := abs_div_sub_div_le hQ hγ hn hq
  set X := N / Q * t with hX
  set W := K / Q * t with hW
  have hW0 : 0 ≤ W := by positivity
  have hXa : |X| = |N| / Q * t := by rw [hX, abs_mul, abs_div, abs_of_pos hQ, abs_of_pos ht]
  -- the error of the exact-rounding quotient
  have hF : |n / q * t - X| * (1 - (2 * u + 2 * u ^ 2)) ≤ (4 * u + 3 * u ^ 2) * |X| + W := by
    rw [hX, ← sub_mul, abs_mul, abs_of_pos ht]
    have h1' := mul_le_mul_of_nonneg_right h1 ht.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hG hQ)] at h1'
    rw [hXa, hW]
    have e1 : (4 * u + 3 * u ^ 2) * (|N| / Q * t) + K / Q * t =
        ((2 * u + u ^ 2) * |N| + K + (2 * u + 2 * u ^ 2) * |N|) * t / Q := by
      field_simp; ring
    rw [e1, le_div_iff₀ hQ]
    calc |n / q - N / Q| * t * (1 - (2 * u + 2 * u ^ 2)) * Q
        = |n / q - N / Q| * t * ((1 - (2 * u + 2 * u ^ 2)) * Q) := by ring
      _ ≤ _ := h1'
  have hα : 0 ≤ 2 * u + u ^ 2 := by positivity
  have h2 := abs_sub_le_of_near hα hx (le_refl |n / q * t - X|)
  -- `(1 + α) F ≤ (7 u - α) |X| + 2 W`
  have h3 : (1 + (2 * u + u ^ 2)) * |n / q * t - X| ≤ (5 * u - u ^ 2) * |X| + 2 * W := by
    refine le_of_mul_le_mul_right ?_ hG
    have hp : 0 ≤ u * (1 - 22 * u - 18 * u ^ 2 - u ^ 3) := by
      apply mul_nonneg hu0; nlinarith
    have hXn := abs_nonneg X
    calc (1 + (2 * u + u ^ 2)) * |n / q * t - X| * (1 - (2 * u + 2 * u ^ 2))
        = (1 + (2 * u + u ^ 2)) * (|n / q * t - X| * (1 - (2 * u + 2 * u ^ 2))) := by ring
      _ ≤ (1 + (2 * u + u ^ 2)) * ((4 * u + 3 * u ^ 2) * |X| + W) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ ≤ ((5 * u - u ^ 2) * |X| + 2 * W) * (1 - (2 * u + 2 * u ^ 2)) := by
          nlinarith [mul_nonneg hp hXn, mul_nonneg hW0 hu0, mul_nonneg hW0 (sq_nonneg u)]
  linarith


end BridgeFloat
