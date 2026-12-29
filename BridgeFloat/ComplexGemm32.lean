/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexGemm.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexGemv32
public import BridgeFloat.Gemm32
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex gemm

Error bounds for one element of complex `gemm`, with the textbook product
`ComplexFloat32.mulTextbook` (what the reference BLAS computes when the result is finite). The forms
without transpose of `A` sweep the columns as `gemv` does, and `ComplexFloat32.abs_gemv_sub_le`
bounds them. The forms with `A` transposed (or conjugate transposed) take a dot product
`D = ⟨0, 0⟩ + a₁ b₁ + ⋯` first, then compute `α D + β c`, or `α D` when `β = 0`. With
`u = 2 ^ (-24)`, `η = 2 ^ (-150)`, `n` terms and `‖z‖ = |z.re| + |z.im|`, if the result is
finite, each part is within:

* `((1 + u) ^ (n + 5) - 1) (‖α‖ ∑ ‖aᵢ‖ ‖bᵢ‖ + ‖β‖ ‖c‖) + 2 (1 + u) ^ (n + 4) ‖α‖ n η +
  4 (1 + u) ^ 2 η` of the same part of `α ∑ aᵢ bᵢ + β c`;
* `((1 + u) ^ (n + 4) - 1) ‖α‖ ∑ ‖aᵢ‖ ‖bᵢ‖ + 2 (1 + u) ^ (n + 3) ‖α‖ n η + 2 (1 + u) η` of the
  same part of `α ∑ aᵢ bᵢ`.

Conjugating `aᵢ` or `bᵢ` is exact, so the conjugated forms are these with conjugated entries.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- The sum of the absolute values of the parts of a sum of complex products is at most the sum
of `‖aᵢ‖ ‖bᵢ‖`, where `‖z‖ = |z.re| + |z.im|`. -/
theorem abs_re_add_abs_im_sum_le (ps : List (ComplexFloat32 × ComplexFloat32)) :
    |(ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum.re| +
      |(ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum.im| ≤
      (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum := by
  induction ps with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im]
    have := abs_re_add_abs_im_mul_le q.1.toComplex q.2.toComplex
    simp only [toComplex_re, toComplex_im] at this
    have := abs_add_le (q.1.toComplex * q.2.toComplex).re
      (l.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum.re
    have := abs_add_le (q.1.toComplex * q.2.toComplex).im
      (l.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum.im
    linarith

/-- The parts of the textbook product, as bounds in `‖z‖ ‖w‖`: if `mulTextbook z w` is finite,
each part is within `((1 + u) ^ 2 - 1) ‖z‖ ‖w‖ + 2 (1 + u) η` of the exact one, and the exact
part is at most `‖z‖ ‖w‖`, where `‖z‖ = |z.re| + |z.im|`, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_sub_le_norm (z w : ComplexFloat32) (h : (mulTextbook z w).isFinite) :
    |(mulTextbook z w).re.toReal - (z.toComplex * w.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * ((|z.re.toReal| + |z.im.toReal|) *
        (|w.re.toReal| + |w.im.toReal|)) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(mulTextbook z w).im.toReal - (z.toComplex * w.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * ((|z.re.toReal| + |z.im.toReal|) *
        (|w.re.toReal| + |w.im.toReal|)) + 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(z.toComplex * w.toComplex).re| ≤
      (|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|) ∧
    |(z.toComplex * w.toComplex).im| ≤
      (|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|) := by
  obtain ⟨-, -, k₁, k₂⟩ := abs_mulTextbook_sub_le z w h
  have hN := abs_re_add_abs_im_mul_le z.toComplex w.toComplex
  simp only [toComplex_re, toComplex_im] at hN
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hv : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 - 1 := by nlinarith
  have hP : |z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal| ≤
      (|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|) := by
    simp only [abs_mul]
    nlinarith [abs_nonneg z.re.toReal, abs_nonneg z.im.toReal, abs_nonneg w.re.toReal,
      abs_nonneg w.im.toReal]
  have hP' : |z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal| ≤
      (|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|) := by
    simp only [abs_mul]
    nlinarith [abs_nonneg z.re.toReal, abs_nonneg z.im.toReal, abs_nonneg w.re.toReal,
      abs_nonneg w.im.toReal]
  refine ⟨k₁.trans ?_, k₂.trans ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hP hv; linarith
  · have := mul_le_mul_of_nonneg_left hP' hv; linarith
  · have := abs_nonneg (z.toComplex * w.toComplex).im; linarith
  · have := abs_nonneg (z.toComplex * w.toComplex).re; linarith

/-- One element of complex `gemm` with `A` transposed and `β = 0`: if
`mulTextbook α (ps.foldl (fun t p => t + mulTextbook p.1 p.2) ⟨0, 0⟩)` is finite, each part is
within `((1 + u) ^ (n + 4) - 1) ‖α‖ ∑ ‖aᵢ‖ ‖bᵢ‖ + 2 (1 + u) ^ (n + 3) ‖α‖ n η + 2 (1 + u) η` of
the same part of `α ∑ aᵢ bᵢ`, where `pᵢ = (aᵢ, bᵢ)`, `‖z‖ = |z.re| + |z.im|`, `n` is the number
of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_gemmT_zero_sub_le (α : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).isFinite) :
    |(mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).toComplex.re -
        (α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) * ((|α.re.toReal| + |α.im.toReal|) *
          (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (|α.re.toReal| + |α.im.toReal|) *
          ps.length * 2 ^ (-150 : Int) +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).toComplex.im -
        (α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) * ((|α.re.toReal| + |α.im.toReal|) *
          (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (|α.re.toReal| + |α.im.toReal|) *
          ps.length * 2 ^ (-150 : Int) +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  have hT := abs_re_add_abs_im_sum_le ps
  generalize hD : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
    t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32) = D at h ⊢
  obtain ⟨-, hDf, hp₁, hp₂⟩ := abs_mulTextbook_sub_le α D h
  obtain ⟨d₁, d₂⟩ := abs_dotTextbook_sub_le ps (hD ▸ hDf)
  rw [hD] at d₁ d₂
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  simp only [toComplex_re, toComplex_im, Complex.mul_re, Complex.mul_im] at hp₁ hp₂ d₁ d₂ hT ⊢
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum
    = T at *
  generalize (ps.map fun p =>
    (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum = S at *
  generalize (mulTextbook α D).re.toReal = w₁ at *
  generalize (mulTextbook α D).im.toReal = w₂ at *
  generalize D.re.toReal = D₁ at *
  generalize D.im.toReal = D₂ at *
  generalize α.re.toReal = ar at *
  generalize α.im.toReal = ai at *
  generalize (ps.length : ℝ) = n at *
  constructor
  · have hw : |w₁ - (D₁ * ar + D₂ * -ai)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ar| + |D₂ * -ai|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      have e₁ : D₁ * ar + D₂ * -ai = ar * D₁ - ai * D₂ := by ring
      have e₂ : |D₁ * ar| + |D₂ * -ai| = |ar * D₁| + |ai * D₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, mul_comm |D₁|, mul_comm |D₂|]
      rw [e₁, e₂]
      exact hp₁
    have key := abs_mul_dot_part_step hu hT d₁ d₂ hw
    rw [abs_neg] at key
    rw [show ar * T.re - ai * T.im = T.re * ar + T.im * -ai by ring]
    refine key.trans (le_of_eq ?_)
    ring
  · have hw : |w₂ - (D₁ * ai + D₂ * ar)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ai| + |D₂ * ar|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      rw [show D₁ * ai + D₂ * ar = ar * D₂ + ai * D₁ by ring, mul_comm D₁, mul_comm D₂,
        add_comm |ai * D₁|]
      exact hp₂
    have key := abs_mul_dot_part_step hu hT d₁ d₂ hw
    rw [show ar * T.im + ai * T.re = T.re * ai + T.im * ar by ring]
    refine key.trans (le_of_eq ?_)
    ring

/-- One element of complex `gemm` with `A` transposed: if
`mulTextbook α (ps.foldl (fun t p => t + mulTextbook p.1 p.2) ⟨0, 0⟩) + mulTextbook β c` is finite,
each part is within `((1 + u) ^ (n + 5) - 1) (‖α‖ ∑ ‖aᵢ‖ ‖bᵢ‖ + ‖β‖ ‖c‖) +
2 (1 + u) ^ (n + 4) ‖α‖ n η + 4 (1 + u) ^ 2 η` of the same part of `α ∑ aᵢ bᵢ + β c`, where
`pᵢ = (aᵢ, bᵢ)`, `‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_gemmT_sub_le (α β c : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32)) + mulTextbook β c).isFinite) :
    |(mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32)) + mulTextbook β c).toComplex.re -
        (α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum + β.toComplex * c.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) - 1) * ((|α.re.toReal| + |α.im.toReal|) *
          (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum +
          (|β.re.toReal| + |β.im.toReal|) * (|c.re.toReal| + |c.im.toReal|)) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) * (|α.re.toReal| + |α.im.toReal|) *
          ps.length * 2 ^ (-150 : Int) +
        4 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) ∧
    |(mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32)) + mulTextbook β c).toComplex.im -
        (α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum + β.toComplex * c.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) - 1) * ((|α.re.toReal| + |α.im.toReal|) *
          (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum +
          (|β.re.toReal| + |β.im.toReal|) * (|c.re.toReal| + |c.im.toReal|)) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) * (|α.re.toReal| + |α.im.toReal|) *
          ps.length * 2 ^ (-150 : Int) +
        4 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) := by
  have hT := abs_re_add_abs_im_sum_le ps
  generalize hD : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
    t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32) = D at h ⊢
  have hf := (isFinite_iff _).1 h
  obtain ⟨hw₁, hz₁, hf₁⟩ := Float32.abs_toReal_add_sub_le (mulTextbook α D).re
    (mulTextbook β c).re hf.1
  obtain ⟨hw₂, hz₂, hf₂⟩ := Float32.abs_toReal_add_sub_le (mulTextbook α D).im
    (mulTextbook β c).im hf.2
  obtain ⟨-, hDf, hp₁, hp₂⟩ := abs_mulTextbook_sub_le α D ((isFinite_iff _).2 ⟨hw₁, hw₂⟩)
  obtain ⟨hq₁, hq₂, hZ₁, hZ₂⟩ := abs_mulTextbook_sub_le_norm β c ((isFinite_iff _).2 ⟨hz₁, hz₂⟩)
  obtain ⟨d₁, d₂⟩ := abs_dotTextbook_sub_le ps (hD ▸ hDf)
  rw [hD] at d₁ d₂
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have er : (mulTextbook α D + mulTextbook β c).re = (mulTextbook α D).re + (mulTextbook β c).re :=
    rfl
  have ei : (mulTextbook α D + mulTextbook β c).im = (mulTextbook α D).im + (mulTextbook β c).im :=
    rfl
  simp only [toComplex_re, toComplex_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, er, ei] at hp₁ hp₂ d₁ d₂ hT hq₁ hq₂ hZ₁ hZ₂ ⊢
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum
    = T at *
  generalize (ps.map fun p =>
    (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum = S at *
  generalize ((mulTextbook α D).re + (mulTextbook β c).re).toReal = f₁ at *
  generalize ((mulTextbook α D).im + (mulTextbook β c).im).toReal = f₂ at *
  generalize (mulTextbook α D).re.toReal = w₁ at *
  generalize (mulTextbook α D).im.toReal = w₂ at *
  generalize (mulTextbook β c).re.toReal = z₁ at *
  generalize (mulTextbook β c).im.toReal = z₂ at *
  generalize D.re.toReal = D₁ at *
  generalize D.im.toReal = D₂ at *
  generalize α.re.toReal = ar at *
  generalize α.im.toReal = ai at *
  generalize (ps.length : ℝ) = n at *
  constructor
  · have hw : |w₁ - (D₁ * ar + D₂ * -ai)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ar| + |D₂ * -ai|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      have e₁ : D₁ * ar + D₂ * -ai = ar * D₁ - ai * D₂ := by ring
      have e₂ : |D₁ * ar| + |D₂ * -ai| = |ar * D₁| + |ai * D₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, mul_comm |D₁|, mul_comm |D₂|]
      rw [e₁, e₂]
      exact hp₁
    have key := abs_mul_dot_part_add_step hu hg hT d₁ d₂ hw hZ₁ hq₁ hf₁
    rw [abs_neg] at key
    rw [show ar * T.re - ai * T.im + (β.re.toReal * c.re.toReal - β.im.toReal * c.im.toReal) =
      T.re * ar + T.im * -ai + (β.re.toReal * c.re.toReal - β.im.toReal * c.im.toReal) by ring]
    refine key.trans (le_of_eq ?_)
    ring
  · have hw : |w₂ - (D₁ * ai + D₂ * ar)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ai| + |D₂ * ar|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      rw [show D₁ * ai + D₂ * ar = ar * D₂ + ai * D₁ by ring, mul_comm D₁, mul_comm D₂,
        add_comm |ai * D₁|]
      exact hp₂
    have key := abs_mul_dot_part_add_step hu hg hT d₁ d₂ hw hZ₂ hq₂ hf₂
    rw [show ar * T.im + ai * T.re + (β.re.toReal * c.im.toReal + β.im.toReal * c.re.toReal) =
      T.re * ai + T.im * ar + (β.re.toReal * c.im.toReal + β.im.toReal * c.re.toReal) by ring]
    refine key.trans (le_of_eq ?_)
    ring

end ComplexFloat32
