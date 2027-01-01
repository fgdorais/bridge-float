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

Kahan's `fl(fl(A + w) - e)` for `A + R`, where `w = fl(R)` and `e ≈ w - R` (as from `fma`), has
relative error at most `2 u + u ^ 2` up to a term `u ^ 2 (1 + u) |R|` and absolute terms from
underflow.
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

/-- The error of Kahan's `fl(fl(A + w) - e)`, where `w = fl(R)` and `e` is `w - R` up to `E`, as
an approximation of `A + R`. -/
theorem abs_kahan_sub_le {A R w e f x u η E : ℝ} (hu : 0 ≤ u) (he : |e - (w - R)| ≤ E)
    (hw : |w - R| ≤ u * |R| + η) (hf : |f - (A + w)| ≤ u * |A + w| + η)
    (hx : |x - (f - e)| ≤ u * |f - e|) :
    |x - (A + R)| ≤
      (2 * u + u ^ 2) * |A + R| + u ^ 2 * (1 + u) * |R| + (1 + u) * ((1 + u) * η + E) := by
  have h₁ : f - e - (A + R) = (f - (A + w)) - (e - (w - R)) := by ring
  have h₂ : |A + w| ≤ |A + R| + u * |R| + η := by
    have := abs_add_le (A + R) (w - R)
    rw [show A + R + (w - R) = A + w by ring] at this; linarith
  have h₃ : |f - e - (A + R)| ≤ u * (|A + R| + u * |R| + η) + η + E := by
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    have := mul_le_mul_of_nonneg_left h₂ hu
    linarith
  have h₄ : |f - e| ≤ |A + R| + |f - e - (A + R)| := by
    have := abs_add_le (A + R) (f - e - (A + R)); rwa [add_sub_cancel] at this
  have h₅ : |x - (A + R)| ≤ |x - (f - e)| + |f - e - (A + R)| := by
    have := abs_add_le (x - (f - e)) (f - e - (A + R)); rwa [sub_add_sub_cancel] at this
  have h₆ : u * |f - e| ≤ u * (|A + R| + (u * (|A + R| + u * |R| + η) + η + E)) :=
    mul_le_mul_of_nonneg_left (h₄.trans (by linarith)) hu
  have : |x - (A + R)| ≤ u * (|A + R| + (u * (|A + R| + u * |R| + η) + η + E)) +
      (u * (|A + R| + u * |R| + η) + η + E) := by linarith
  refine this.trans (le_of_eq ?_)
  ring

end BridgeFloat
