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
# Scaling by `α` in `trsm`

Real lemmas for the two places where `trsm` scales by `α`: before the solve, where a solve from
a rounded `s ≈ α b` is compared with one from `α b`, and after it, where the solved value is
rounded after multiplying it by `α`.
-/

public section

namespace BridgeFloat

/-- A solve from a rounded start: if `|X| ≤ (G - 1) (|s| + S) + K` and `s` is within `u |P| + η`
of `P`, then `|X| + |s - P| ≤ ((1 + u) G - 1) (|P| + S) + G η + K`. -/
theorem abs_add_abs_scaled_start_le {X s P S u η G K : ℝ} (hu : 0 ≤ u) (hG : 1 ≤ G)
    (hS : 0 ≤ S) (hX : |X| ≤ (G - 1) * (|s| + S) + K)
    (hs : |s - P| ≤ u * |P| + η) :
    |X| + |s - P| ≤ ((1 + u) * G - 1) * (|P| + S) + G * η + K := by
  have hs' : |s| ≤ (1 + u) * |P| + η := by
    have := abs_sub_abs_le_abs_sub s P; linarith
  have h1 : (G - 1) * |s| ≤ (G - 1) * ((1 + u) * |P| + η) :=
    mul_le_mul_of_nonneg_left hs' (by linarith)
  have h2 : 0 ≤ u * G * S := by positivity
  have e : ((1 + u) * G - 1) * (|P| + S) + G * η + K =
      (G - 1) * ((1 + u) * |P| + η) + (G - 1) * S + K + (u * |P| + η) + u * G * S := by ring
  rw [e]
  have : (G - 1) * (|s| + S) = (G - 1) * |s| + (G - 1) * S := by ring
  linarith

/-- Scaling after the solve: if `z` is within `U` of `Z`, `|Z| ≤ W`, and `y` is within
`u |α z| + η` of `α z`, then `y` is within `|α| (u W + (1 + u) U) + η` of `α Z`. -/
theorem abs_scale_after_sub_le {y z Z α W U u η : ℝ} (hu : 0 ≤ u) (hz : |z - Z| ≤ U)
    (hZ : |Z| ≤ W) (hy : |y - α * z| ≤ u * |α * z| + η) :
    |y - α * Z| ≤ |α| * (u * W + (1 + u) * U) + η := by
  have hz' : |z| ≤ W + U := by
    have := abs_sub_abs_le_abs_sub z Z; linarith
  have hA := abs_nonneg α
  have h1 : u * |α * z| ≤ u * (|α| * (W + U)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' hA) hu
  have h2 : |α * z - α * Z| ≤ |α| * U := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hz hA
  have h3 := abs_sub_le y (α * z) (α * Z)
  have e : |α| * (u * W + (1 + u) * U) + η = u * (|α| * (W + U)) + η + |α| * U := by ring
  rw [e]; linarith

/-- Scaling after the solve, as a residual: if `|B - T - a q| ≤ R`, `|B - T| ≤ W`, and `y` is
within `u |α q| + η` of `α q`, then `|α (B - T) - a y| ≤ |α| ((1 + u) R + u W) + |a| η`. -/
theorem abs_scale_after_residual_le {y q α a B T R W u η : ℝ} (hu : 0 ≤ u)
    (hR : |B - T - a * q| ≤ R) (hW : |B - T| ≤ W) (hy : |y - α * q| ≤ u * |α * q| + η) :
    |α * (B - T) - a * y| ≤ |α| * ((1 + u) * R + u * W) + |a| * η := by
  have hA := abs_nonneg α
  have ha := abs_nonneg a
  have haq : |a * q| ≤ W + R := by
    have := abs_sub_abs_le_abs_sub (a * q) (B - T)
    rw [abs_sub_comm (a * q)] at this
    linarith
  have e : α * (B - T) - a * y = α * (B - T - a * q) - a * (y - α * q) := by ring
  rw [e]
  have h1 : |α * (B - T - a * q)| ≤ |α| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR hA
  have h2 : |a * (y - α * q)| ≤ |a| * (u * |α * q|) + |a| * η := by
    rw [abs_mul, ← mul_add]; exact mul_le_mul_of_nonneg_left hy ha
  have h3 : |a| * (u * |α * q|) = u * |α| * |a * q| := by
    rw [abs_mul, abs_mul]; ring
  have h4 : u * |α| * |a * q| ≤ u * |α| * (W + R) :=
    mul_le_mul_of_nonneg_left haq (by positivity)
  have h5 := abs_sub (α * (B - T - a * q)) (a * (y - α * q))
  have e2 : |α| * ((1 + u) * R + u * W) + |a| * η = |α| * R + u * |α| * (W + R) + |a| * η := by
    ring
  rw [e2]; linarith

end BridgeFloat
