/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The standard model of floating-point arithmetic

Error bounds are usually stated as `fl(x) = x * (1 + δ) + ε` with `|δ| ≤ u`, `|ε| ≤ η` and
`δ * ε = 0` (Higham, *Accuracy and Stability of Numerical Algorithms*, §2.2). These lemmas turn the
bounds `|r - x| ≤ u * |x|` and `|r - x| ≤ η` into that form.
-/

public section

namespace BridgeFloat

/-- A relative error bound gives the standard model without an absolute term. -/
theorem exists_delta_of_abs_sub_le {r x u : ℝ} (hu : 0 ≤ u) (h : |r - x| ≤ u * |x|) :
    ∃ δ : ℝ, |δ| ≤ u ∧ r = x * (1 + δ) := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, by simpa using hu, ?_⟩
    simpa [sub_eq_zero] using h
  · refine ⟨(r - x) / x, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]
    exact h

/-- A relative or an absolute error bound gives the standard model. -/
theorem exists_delta_epsilon {r x u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (h : |r - x| ≤ u * |x| ∨ |r - x| ≤ η) :
    ∃ δ ε : ℝ, |δ| ≤ u ∧ |ε| ≤ η ∧ δ * ε = 0 ∧ r = x * (1 + δ) + ε := by
  rcases h with h | h
  · obtain ⟨δ, hδ, hr⟩ := exists_delta_of_abs_sub_le hu h
    exact ⟨δ, 0, hδ, by simpa using hη, by simp, by simpa using hr⟩
  · exact ⟨0, r - x, by simpa using hu, h, by simp, by ring⟩

end BridgeFloat
