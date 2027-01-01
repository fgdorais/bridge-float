/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The textbook complex quotient

Real lemmas for the textbook complex quotient
`((a c + b d) / (c ^ 2 + d ^ 2), (b c - a d) / (c ^ 2 + d ^ 2))`: the error of a quotient
`P' / D'` of perturbed values, and the backward error `‖w q - z‖₁` of approximate parts.
-/

public section

namespace BridgeFloat

/-- A quotient of values with relative errors at most `u ≤ 1 / 3` has relative error at most
`3 u`. -/
theorem abs_div_sub_div_le_three_mul {P D P' D' u : ℝ} (hD : 0 < D) (hu : 0 ≤ u) (hu3 : u ≤ 1 / 3)
    (hP : |P' - P| ≤ u * |P|) (hD' : |D' - D| ≤ u * |D|) :
    |P' / D' - P / D| ≤ 3 * u * |P / D| := by
  rw [abs_of_pos hD] at hD'
  have hD'l : (1 - u) * D ≤ D' := by linarith [(abs_le.1 hD').1]
  have hD'0 : 0 < D' := lt_of_lt_of_le (by nlinarith) hD'l
  have e : P' / D' - P / D = ((P' - P) * D - P * (D' - D)) / (D' * D) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hD'0 hD), abs_div, abs_of_pos hD,
    div_le_iff₀ (mul_pos hD'0 hD)]
  have h1 : |(P' - P) * D - P * (D' - D)| ≤ 2 * u * |P| * D := by
    calc _ ≤ |(P' - P) * D| + |P * (D' - D)| := abs_sub _ _
      _ = |P' - P| * D + |P| * |D' - D| := by rw [abs_mul, abs_mul, abs_of_pos hD]
      _ ≤ u * |P| * D + |P| * (u * D) := by
          gcongr
      _ = 2 * u * |P| * D := by ring
  have h2 : 3 * u * (|P| / D) * (D' * D) = 3 * u * |P| * D' := by field_simp
  rw [h2]
  have h3 : 2 * u * |P| * D ≤ 3 * u * |P| * D' := by
    have hP0 := abs_nonneg P
    have : 2 * D ≤ 3 * D' := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hu hP0)
    nlinarith
  linarith

/-- The error of `fl₃₂(fl₆₄(P' / D'))` against `P / D`, where `P'` and `D'` have relative errors
at most `u`, the division has relative error at most `u` or absolute error at most `η₁`, and the
final rounding has relative error at most `v` or absolute error at most `η₂`. -/
theorem abs_round_div_sub_le {P D P' D' X x u v η₁ η₂ : ℝ} (hD : 0 < D) (hu : 0 ≤ u)
    (hu3 : u ≤ 1 / 3) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hη₁ : 0 ≤ η₁)
    (hP : |P' - P| ≤ u * |P|) (hD' : |D' - D| ≤ u * |D|)
    (hX : |X - P' / D'| ≤ u * |P' / D'| + η₁) (hx : |x - X| ≤ v * |X| + η₂) :
    |x - P / D| ≤ (v + 10 * u) * |P / D| + 2 * η₁ + η₂ := by
  have hr := abs_div_sub_div_le_three_mul hD hu hu3 hP hD'
  have hr' : |P' / D'| ≤ (1 + 3 * u) * |P / D| := by
    have := abs_sub_abs_le_abs_sub (P' / D') (P / D); linarith
  have hXr : |X - P / D| ≤ 5 * u * |P / D| + η₁ := by
    have h1 : |X - P / D| ≤ |X - P' / D'| + |P' / D' - P / D| := abs_sub_le _ _ _
    have h2 : u * |P' / D'| ≤ u * ((1 + 3 * u) * |P / D|) := mul_le_mul_of_nonneg_left hr' hu
    have h3 : u * (3 * u * |P / D|) ≤ u * |P / D| := by
      have h0 : 0 ≤ u * |P / D| := mul_nonneg hu (abs_nonneg _)
      have : u * (3 * u * |P / D|) = (3 * u) * (u * |P / D|) := by ring
      rw [this]
      exact mul_le_of_le_one_left h0 (by linarith)
    nlinarith
  have hXa : |X| ≤ (1 + 5 * u) * |P / D| + η₁ := by
    have := abs_sub_abs_le_abs_sub X (P / D); linarith
  have h1 : |x - P / D| ≤ |x - X| + |X - P / D| := abs_sub_le _ _ _
  have h2 : v * |X| ≤ v * ((1 + 5 * u) * |P / D| + η₁) := mul_le_mul_of_nonneg_left hXa hv
  have h3 : v * (5 * u * |P / D|) ≤ 5 * u * |P / D| := by
    have := abs_nonneg (P / D)
    have : 0 ≤ 5 * u * |P / D| := by positivity
    nlinarith
  have h4 : v * η₁ ≤ η₁ := mul_le_of_le_one_left hη₁ hv1
  nlinarith

/-- The backward error of approximate parts of the textbook quotient: if `x` and `y` are within
`ε |X| + η` and `ε |Y| + η` of the exact parts `X = (a c + b d) / D` and `Y = (b c - a d) / D`,
where `D = c ^ 2 + d ^ 2 > 0`, then the residual of `(c + d i) (x + y i) - (a + b i)` is at most
`2 ε (|a| + |b|) + 2 (|c| + |d|) η`. -/
theorem abs_textbook_residual_le {a b c d x y ε η : ℝ} (hD : 0 < c * c + d * d) (hε : 0 ≤ ε)
    (hx : |x - (a * c + b * d) / (c * c + d * d)| ≤
      ε * |(a * c + b * d) / (c * c + d * d)| + η)
    (hy : |y - (b * c - a * d) / (c * c + d * d)| ≤
      ε * |(b * c - a * d) / (c * c + d * d)| + η) :
    |c * x - d * y - a| + |d * x + c * y - b| ≤
      2 * ε * (|a| + |b|) + 2 * (|c| + |d|) * η := by
  set D := c * c + d * d with hDdef
  set X := (a * c + b * d) / D with hXdef
  set Y := (b * c - a * d) / D with hYdef
  have e1 : c * x - d * y - a = c * (x - X) - d * (y - Y) := by
    rw [hXdef, hYdef]; field_simp; ring
  have e2 : d * x + c * y - b = d * (x - X) + c * (y - Y) := by
    rw [hXdef, hYdef]; field_simp; ring
  have r1 : |c * x - d * y - a| ≤ |c| * |x - X| + |d| * |y - Y| := by
    rw [e1]; calc _ ≤ |c * (x - X)| + |d * (y - Y)| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul]
  have r2 : |d * x + c * y - b| ≤ |d| * |x - X| + |c| * |y - Y| := by
    rw [e2]; calc _ ≤ |d * (x - X)| + |c * (y - Y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  have hXY : (|c| + |d|) * (|X| + |Y|) ≤ 2 * (|a| + |b|) := by
    have hn : |a * c + b * d| + |b * c - a * d| ≤ (|a| + |b|) * (|c| + |d|) := by
      have := abs_add_le (a * c) (b * d)
      have := abs_sub (b * c) (a * d)
      rw [abs_mul, abs_mul] at *
      nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hcd : (|c| + |d|) * (|c| + |d|) ≤ 2 * D := by
      have : |c| * |c| + |d| * |d| = D := by
        rw [hDdef, ← abs_mul, ← abs_mul, abs_mul_self, abs_mul_self]
      nlinarith [sq_nonneg (|c| - |d|)]
    rw [hXdef, hYdef, abs_div, abs_div, abs_of_pos hD, ← add_div, mul_div_assoc',
      div_le_iff₀ hD]
    have h0 : 0 ≤ |c| + |d| := by positivity
    calc (|c| + |d|) * (|a * c + b * d| + |b * c - a * d|)
        ≤ (|c| + |d|) * ((|a| + |b|) * (|c| + |d|)) := mul_le_mul_of_nonneg_left hn h0
      _ = (|a| + |b|) * ((|c| + |d|) * (|c| + |d|)) := by ring
      _ ≤ (|a| + |b|) * (2 * D) := mul_le_mul_of_nonneg_left hcd (by positivity)
      _ = _ := by ring
  have hsum : |x - X| + |y - Y| ≤ ε * (|X| + |Y|) + 2 * η := by linarith
  have hcd0 : 0 ≤ |c| + |d| := by positivity
  calc |c * x - d * y - a| + |d * x + c * y - b|
      ≤ (|c| + |d|) * (|x - X| + |y - Y|) := by nlinarith
    _ ≤ (|c| + |d|) * (ε * (|X| + |Y|) + 2 * η) := mul_le_mul_of_nonneg_left hsum hcd0
    _ = ε * ((|c| + |d|) * (|X| + |Y|)) + 2 * (|c| + |d|) * η := by ring
    _ ≤ ε * (2 * (|a| + |b|)) + 2 * (|c| + |d|) * η := by
        gcongr
    _ = _ := by ring

end BridgeFloat
