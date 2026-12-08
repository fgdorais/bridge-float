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

end BridgeFloat
