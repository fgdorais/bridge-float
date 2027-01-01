/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/ComplexFloat64/MulTextbook.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexFloat32.Basic
public import BridgeFloat.Real.BLAS.ComplexGemv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The textbook complex product

`ComplexFloat32.mulTextbook` is the textbook complex product
`(z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re)`, which the reference BLAS computes when the
result is finite (unlike `*` on `ComplexFloat32`, which follows Annex G of C). This file bounds its
error part by part, and in the norm `‖z‖₁ = |z.re| + |z.im|`.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- The textbook complex product `(z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re)`, which
the reference BLAS computes when the result is finite. -/
@[expose] def mulTextbook (z w : ComplexFloat32) : ComplexFloat32 :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- If the textbook product of `z` and `w` is finite, so are `z` and `w`, and its real part is
within `((1 + u) ^ 2 - 1) (|z.re w.re| + |z.im w.im|) + 2 (1 + u) η` of the exact one, its
imaginary part within `((1 + u) ^ 2 - 1) (|z.re w.im| + |z.im w.re|) + 2 (1 + u) η`, where
`u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_sub_le (z w : ComplexFloat32) (h : (mulTextbook z w).isFinite) :
    z.isFinite ∧ w.isFinite ∧
    |(mulTextbook z w).re.toReal - (z.toComplex * w.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|z.re.toReal * w.re.toReal| +
        |z.im.toReal * w.im.toReal|) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(mulTextbook z w).im.toReal - (z.toComplex * w.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|z.re.toReal * w.im.toReal| +
        |z.im.toReal * w.re.toReal|) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  rw [isFinite_iff] at h
  obtain ⟨hp₁, hp₂, hd₁⟩ := Float32.abs_toReal_sub_sub_le _ _ h.1
  obtain ⟨hp₃, hp₄, hd₂⟩ := Float32.abs_toReal_add_sub_le _ _ h.2
  obtain ⟨hzr, hwr, -⟩ := Float32.abs_toReal_mul_sub_le _ _ hp₁
  obtain ⟨hzi, hwi, -⟩ := Float32.abs_toReal_mul_sub_le _ _ hp₂
  have k₁ := Float32.abs_toReal_mul_sub_le_add _ _ hp₁
  have k₂ := Float32.abs_toReal_mul_sub_le_add _ _ hp₂
  have k₃ := Float32.abs_toReal_mul_sub_le_add _ _ hp₃
  have k₄ := Float32.abs_toReal_mul_sub_le_add _ _ hp₄
  refine ⟨(isFinite_iff z).2 ⟨hzr, hzi⟩, (isFinite_iff w).2 ⟨hwr, hwi⟩, ?_, ?_⟩
  · have k₂' : |-(z.im * w.im).toReal - -(z.im.toReal * w.im.toReal)| ≤
        2 ^ (-24 : Int) * |-(z.im.toReal * w.im.toReal)| + 2 ^ (-150 : Int) := by
      rwa [abs_neg, show -(z.im * w.im).toReal - -(z.im.toReal * w.im.toReal) =
        -((z.im * w.im).toReal - z.im.toReal * w.im.toReal) by ring, abs_neg]
    simp only [sub_eq_add_neg] at hd₁
    have := abs_two_mul_sum_step hu k₁ k₂' hd₁
    rw [abs_neg] at this
    simpa [mulTextbook, Complex.mul_re, sub_eq_add_neg] using this
  · have := abs_two_mul_sum_step hu k₃ k₄ hd₂
    simpa [mulTextbook, Complex.mul_im] using this

/-- The parts of the textbook product, as bounds in `‖z‖₁ ‖w‖₁`: if `mulTextbook z w` is finite,
each part is within `((1 + u) ^ 2 - 1) ‖z‖₁ ‖w‖₁ + 2 (1 + u) η` of the exact one, and the exact
part is at most `‖z‖₁ ‖w‖₁`, where `‖z‖₁ = |z.re| + |z.im|`, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_sub_le_norm (z w : ComplexFloat32) (h : (mulTextbook z w).isFinite) :
    |(mulTextbook z w).re.toReal - (z.toComplex * w.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (‖z‖₁ *
        ‖w‖₁) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(mulTextbook z w).im.toReal - (z.toComplex * w.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (‖z‖₁ *
        ‖w‖₁) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(z.toComplex * w.toComplex).re| ≤ ‖z‖₁ * ‖w‖₁ ∧
    |(z.toComplex * w.toComplex).im| ≤ ‖z‖₁ * ‖w‖₁ := by
  obtain ⟨-, -, k₁, k₂⟩ := abs_mulTextbook_sub_le z w h
  have hN := abs_re_add_abs_im_mul_le z.toComplex w.toComplex
  simp only [toComplex_re, toComplex_im] at hN
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hv : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 - 1 := by nlinarith
  have hP : |z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal| ≤ ‖z‖₁ * ‖w‖₁ := by
    simp only [abs_mul]
    nlinarith [abs_nonneg z.re.toReal, abs_nonneg z.im.toReal, abs_nonneg w.re.toReal,
      abs_nonneg w.im.toReal]
  have hP' : |z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal| ≤ ‖z‖₁ * ‖w‖₁ := by
    simp only [abs_mul]
    nlinarith [abs_nonneg z.re.toReal, abs_nonneg z.im.toReal, abs_nonneg w.re.toReal,
      abs_nonneg w.im.toReal]
  refine ⟨k₁.trans ?_, k₂.trans ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hP hv; linarith
  · have := mul_le_mul_of_nonneg_left hP' hv; linarith
  · have := abs_nonneg (z.toComplex * w.toComplex).im; linarith
  · have := abs_nonneg (z.toComplex * w.toComplex).re; linarith

/-- If the textbook product of `z` and `w` is finite, so are `z` and `w`, and it is within
`((1 + u) ^ 2 - 1) ‖z‖₁ ‖w‖₁ + 4 (1 + u) η` of `z w`, where `‖z‖₁ = |z.re| + |z.im|`,
`u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_sub_le_sum_norm (z w : ComplexFloat32) (h : (mulTextbook z w).isFinite) :
    z.isFinite ∧ w.isFinite ∧
    ‖(mulTextbook z w).toComplex - z.toComplex * w.toComplex‖₁ ≤ ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) *
          (‖z‖₁ * ‖w‖₁) +
        4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨hz, hw, k₁, k₂⟩ := abs_mulTextbook_sub_le z w h
  refine ⟨hz, hw, ?_⟩
  have e : ‖z‖₁ * ‖w‖₁ =
      (|z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal|) +
        (|z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal|) := by
    simp only [abs_mul]; ring
  rw [e, Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im]
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) = G at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  linarith

end ComplexFloat32
