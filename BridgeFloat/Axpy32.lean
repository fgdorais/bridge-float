/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/Axpy.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexFloat32
public import BridgeFloat.Real.Axpy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# axpy

Error bounds for one element of `axpy`: `a * x + y` for `Float32`, and `y + a x` with the textbook
complex product `(a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re)` for `ComplexFloat32`, which
is what the reference BLAS computes when the result is finite. With
`u = 2 ^ (-24)` and `η = 2 ^ (-150)`, if the result is finite:

* `a * x + y` is within `((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`;
* the real part of the complex result is within
  `((1 + u) ^ 3 - 1) (|y.re| + |a.re x.re| + |a.im x.im|) + 2 (1 + u) ^ 2 η` of the exact one, and
  the imaginary part within the same bound with `|a.re x.im| + |a.im x.re|`.

No overflow hypotheses are needed: a finite result has finite intermediate values.
-/

public section

namespace Float32

open BridgeFloat

/-- If `x * y` is finite, it is within `u |x y| + η` of `x y`. -/
theorem abs_toReal_mul_sub_le_add (x y : Float32) (h : (x * y).isFinite) :
    |(x * y).toReal - x.toReal * y.toReal| ≤
      2 ^ (-24 : Int) * |x.toReal * y.toReal| + 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) * |x.toReal * y.toReal| := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  rcases (abs_toReal_mul_sub_le x y h).2.2 with k | k <;> linarith

/-- One element of `axpy`: if `a * x + y` is finite, it is within
`((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`, where `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_toReal_mul_add_sub_le (a x y : Float32) (h : (a * x + y).isFinite) :
    |(a * x + y).toReal - (a.toReal * x.toReal + y.toReal)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|a.toReal * x.toReal| + |y.toReal|) +
        (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨hp, -, hf⟩ := abs_toReal_add_sub_le _ _ h
  exact abs_mul_add_step (by positivity) (abs_toReal_mul_sub_le_add a x hp) hf

end Float32

namespace ComplexFloat32

open BridgeFloat

/-- One element of complex `axpy`, with the textbook product: if `y + w` is finite, where
`w = (a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re)`, its real part is within
`((1 + u) ^ 3 - 1) (|y.re| + |a.re x.re| + |a.im x.im|) + 2 (1 + u) ^ 2 η` of the real part of
`y + a x`, and its imaginary part within the same bound with `|a.re x.im| + |a.im x.re|`, where
`u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_add_mul_sub_le (a x y : ComplexFloat32)
    (h : (y + (⟨a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re⟩ : ComplexFloat32)).isFinite) :
    |(y + (⟨a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re⟩ : ComplexFloat32)).toComplex.re -
        (y.toComplex + a.toComplex * x.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) * (|y.re.toReal| + |a.re.toReal * x.re.toReal| +
        |a.im.toReal * x.im.toReal|) + 2 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) ∧
    |(y + (⟨a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re⟩ : ComplexFloat32)).toComplex.im -
        (y.toComplex + a.toComplex * x.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) * (|y.im.toReal| + |a.re.toReal * x.im.toReal| +
        |a.im.toReal * x.re.toReal|) + 2 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  rw [isFinite_iff] at h
  obtain ⟨-, hd₁, hf₁⟩ := Float32.abs_toReal_add_sub_le y.re _ h.1
  obtain ⟨-, hd₂, hf₂⟩ := Float32.abs_toReal_add_sub_le y.im _ h.2
  obtain ⟨hp₁, hp₂, hd₁'⟩ := Float32.abs_toReal_sub_sub_le _ _ hd₁
  obtain ⟨hp₃, hp₄, hd₂'⟩ := Float32.abs_toReal_add_sub_le _ _ hd₂
  have k₁ := Float32.abs_toReal_mul_sub_le_add _ _ hp₁
  have k₂ := Float32.abs_toReal_mul_sub_le_add _ _ hp₂
  have k₃ := Float32.abs_toReal_mul_sub_le_add _ _ hp₃
  have k₄ := Float32.abs_toReal_mul_sub_le_add _ _ hp₄
  have er : (y + (⟨a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re⟩ : ComplexFloat32)).re =
      y.re + (a.re * x.re - a.im * x.im) := rfl
  have ei : (y + (⟨a.re * x.re - a.im * x.im, a.re * x.im + a.im * x.re⟩ : ComplexFloat32)).im =
      y.im + (a.re * x.im + a.im * x.re) := rfl
  constructor
  · have k₂' : |-(a.im * x.im).toReal - -(a.im.toReal * x.im.toReal)| ≤
        2 ^ (-24 : Int) * |-(a.im.toReal * x.im.toReal)| + 2 ^ (-150 : Int) := by
      rwa [abs_neg, show -(a.im * x.im).toReal - -(a.im.toReal * x.im.toReal) =
        -((a.im * x.im).toReal - a.im.toReal * x.im.toReal) by ring, abs_neg]
    simp only [sub_eq_add_neg] at hd₁'
    have := abs_two_mul_add_step hu k₁ k₂' hd₁' hf₁
    rw [abs_neg] at this
    simpa [er, Complex.mul_re, sub_eq_add_neg] using this
  · have := abs_two_mul_add_step hu k₃ k₄ hd₂' hf₂
    simpa [ei, Complex.mul_im] using this

end ComplexFloat32
