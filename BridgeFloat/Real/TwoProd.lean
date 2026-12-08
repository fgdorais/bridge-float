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
# Compensated sums of two products

`P - Q` computed as `fl(fl(p - q) + fl(e₁ - e₂))`, where `p = fl(P)` and `q = fl(Q)` are rounded
products and `e₁ = P - p`, `e₂ = Q - q` their exact rounding errors (as from `fma`). Each of the
three roundings has relative error at most `u`, and the result has relative error at most
`2 u + u ^ 2` up to a term `2 u ^ 2 (1 + u) (|P| + |Q|)`, which is second order even when `P` and
`Q` cancel.
-/

public section

namespace BridgeFloat

/-- The error of `fl(fl(p - q) + fl(e₁ - e₂))` as an approximation of `P - Q`. -/
theorem abs_compensated_sub_le {P Q p q e₁ e₂ s t x u : ℝ} (hu : 0 ≤ u)
    (h₁ : P = p + e₁) (h₂ : Q = q + e₂) (he₁ : |e₁| ≤ u * |P|) (he₂ : |e₂| ≤ u * |Q|)
    (hs : |s - (p - q)| ≤ u * |p - q|) (ht : |t - (e₁ - e₂)| ≤ u * |e₁ - e₂|)
    (hx : |x - (s + t)| ≤ u * |s + t|) :
    |x - (P - Q)| ≤ (2 * u + u ^ 2) * |P - Q| + 2 * u ^ 2 * (1 + u) * (|P| + |Q|) := by
  have h3 : |p - q| ≤ |P - Q| + |e₁| + |e₂| := by
    rw [show p - q = (P - Q) - e₁ + e₂ by rw [h₁, h₂]; ring]
    exact (abs_add_le _ _).trans (by linarith [abs_sub (P - Q) e₁])
  have h4 : |s + t - (P - Q)| ≤ |s - (p - q)| + |t - (e₁ - e₂)| := by
    rw [show s + t - (P - Q) = (s - (p - q)) + (t - (e₁ - e₂)) by rw [h₁, h₂]; ring]
    exact abs_add_le _ _
  have h5 : |e₁ - e₂| ≤ |e₁| + |e₂| := abs_sub _ _
  have h6 : |s + t| ≤ |P - Q| + |s + t - (P - Q)| := by
    have := abs_add_le (P - Q) (s + t - (P - Q)); rwa [add_sub_cancel] at this
  have h7 : |x - (P - Q)| ≤ |x - (s + t)| + |s + t - (P - Q)| := by
    have := abs_add_le (x - (s + t)) (s + t - (P - Q)); rwa [sub_add_sub_cancel] at this
  have hS : |s + t - (P - Q)| ≤ u * |P - Q| + 2 * u ^ 2 * (|P| + |Q|) := by
    have := mul_le_mul_of_nonneg_left h3 hu
    have := mul_le_mul_of_nonneg_left h5 hu
    have := mul_le_mul_of_nonneg_left he₁ hu
    have := mul_le_mul_of_nonneg_left he₂ hu
    nlinarith
  have hX : |x - (s + t)| ≤ u * (|P - Q| + u * |P - Q| + 2 * u ^ 2 * (|P| + |Q|)) := by
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hu)
    have := mul_le_mul_of_nonneg_left hS hu
    linarith
  nlinarith [abs_nonneg (P - Q), abs_nonneg P, abs_nonneg Q]

/-- The error of `fl(fl(p + q) + fl(e₁ + e₂))` as an approximation of `P + Q`. -/
theorem abs_compensated_add_le {P Q p q e₁ e₂ s t x u : ℝ} (hu : 0 ≤ u)
    (h₁ : P = p + e₁) (h₂ : Q = q + e₂) (he₁ : |e₁| ≤ u * |P|) (he₂ : |e₂| ≤ u * |Q|)
    (hs : |s - (p + q)| ≤ u * |p + q|) (ht : |t - (e₁ + e₂)| ≤ u * |e₁ + e₂|)
    (hx : |x - (s + t)| ≤ u * |s + t|) :
    |x - (P + Q)| ≤ (2 * u + u ^ 2) * |P + Q| + 2 * u ^ 2 * (1 + u) * (|P| + |Q|) := by
  have := abs_compensated_sub_le (P := P) (Q := -Q) (q := -q) (e₂ := -e₂) hu h₁
    (by rw [h₂]; ring) he₁ (by rwa [abs_neg, abs_neg]) (by simpa using hs)
    (by simpa using ht) hx
  rwa [sub_neg_eq_add, abs_neg] at this

end BridgeFloat
