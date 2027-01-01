/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The norm `|z.re| + |z.im|`

Lemmas for the norm `‖z‖ = |z.re| + |z.im|` of complex numbers used in the complex error bounds:
the triangle inequality, `‖z w‖ ≤ ‖z‖ ‖w‖` and `‖z‖ ‖w‖ ≤ 2 ‖z w‖`.
-/

public section

namespace BridgeFloat

/-- The triangle inequality for `|z.re| + |z.im|`. -/
theorem abs_re_add_abs_im_add_le (z w : ℂ) :
    |(z + w).re| + |(z + w).im| ≤ (|z.re| + |z.im|) + (|w.re| + |w.im|) := by
  simp only [Complex.add_re, Complex.add_im]
  have := abs_add_le z.re w.re
  have := abs_add_le z.im w.im
  linarith

/-- The parts of a product of complex numbers are bounded by the sums of the absolute values of
the parts of the factors. -/
theorem abs_re_add_abs_im_mul_le (z w : ℂ) :
    |(z * w).re| + |(z * w).im| ≤ (|z.re| + |z.im|) * (|w.re| + |w.im|) := by
  simp only [Complex.mul_re, Complex.mul_im]
  have := abs_sub (z.re * w.re) (z.im * w.im)
  have := abs_add_le (z.re * w.re) (z.im * w.im)
  have := abs_add_le (z.re * w.im) (z.im * w.re)
  simp only [abs_mul] at *
  nlinarith [abs_nonneg z.re, abs_nonneg z.im, abs_nonneg w.re, abs_nonneg w.im]

/-- The norm `|z.re| + |z.im|` of a product is at least half the product of the norms. -/
theorem abs_re_add_abs_im_mul_le_two_mul (z w : ℂ) :
    (|z.re| + |z.im|) * (|w.re| + |w.im|) ≤ 2 * (|(z * w).re| + |(z * w).im|) := by
  have h0 : 0 ≤ (|z.re| + |z.im|) * (|w.re| + |w.im|) := by positivity
  have h1 : 0 ≤ 2 * (|(z * w).re| + |(z * w).im|) := by positivity
  refine (sq_le_sq₀ h0 h1).1 ?_
  · simp only [Complex.mul_re, Complex.mul_im]
    have e1 : (|z.re| + |z.im|) ^ 2 ≤ 2 * (z.re ^ 2 + z.im ^ 2) := by
      nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
    have e2 : (|w.re| + |w.im|) ^ 2 ≤ 2 * (w.re ^ 2 + w.im ^ 2) := by
      nlinarith [sq_nonneg (|w.re| - |w.im|), sq_abs w.re, sq_abs w.im]
    have e3 : (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) =
        (z.re * w.re - z.im * w.im) ^ 2 + (z.re * w.im + z.im * w.re) ^ 2 := by ring
    have e4 : (z.re * w.re - z.im * w.im) ^ 2 + (z.re * w.im + z.im * w.re) ^ 2 ≤
        (|z.re * w.re - z.im * w.im| + |z.re * w.im + z.im * w.re|) ^ 2 := by
      nlinarith [sq_abs (z.re * w.re - z.im * w.im), sq_abs (z.re * w.im + z.im * w.re),
        abs_nonneg (z.re * w.re - z.im * w.im), abs_nonneg (z.re * w.im + z.im * w.re)]
    have e5 : ((|z.re| + |z.im|) * (|w.re| + |w.im|)) ^ 2 =
        (|z.re| + |z.im|) ^ 2 * (|w.re| + |w.im|) ^ 2 := by ring
    rw [e5]
    calc (|z.re| + |z.im|) ^ 2 * (|w.re| + |w.im|) ^ 2
        ≤ (2 * (z.re ^ 2 + z.im ^ 2)) * (2 * (w.re ^ 2 + w.im ^ 2)) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 4 * ((z.re * w.re - z.im * w.im) ^ 2 + (z.re * w.im + z.im * w.re) ^ 2) := by
          rw [← e3]; ring
      _ ≤ 4 * (|z.re * w.re - z.im * w.im| + |z.re * w.im + z.im * w.re|) ^ 2 := by linarith
      _ = _ := by ring

end BridgeFloat
