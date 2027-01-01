/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexTrsm.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexTrsv32
public import BridgeFloat.Real.ComplexTrsm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex trsm

Error bounds for one element of complex `trsm`, as the reference BLAS computes it: as an element
of complex `trsv`, with the textbook product `ComplexFloat32.mulTextbook`, and with `α` applied in
one of two ways:

* for `op(A) X = α B` and `X A = α B`, the right-hand side is scaled first: the element is
  `(fl(α b) - x₁ y₁ - x₂ y₂ - ⋯) / a`, or without the division when the diagonal is unit;
* for `X Aᵀ = α B` and `X Aᴴ = α B`, the system is solved first and the solution scaled last: the
  element is `fl(α ((b - x₁ y₁ - ⋯) / a))`, where the `yⱼ` are the solved values before scaling.

The products are given as a list of pairs, so the same lemmas cover both loop orders, both
triangles and conjugated elements. The division is a hypothesis, its backward error
`‖a y - z‖ ≤ ε ‖z‖ + δ`, as for complex `trsv`; `ComplexFloat32.abs_divGfortran_residual_le`
proves it for the division of gfortran. With `u = 2 ^ (-24)`, `η = 2 ^ (-150)`,
`‖z‖ = |z.re| + |z.im|`, `n` terms and `S = ∑ ‖xⱼ‖ ‖yⱼ‖`, if the result is finite:

* scaled first, unit diagonal: `‖y - (α b - ∑ xⱼ yⱼ)‖ ≤ ((1 + u) ^ (n + 4) - 1) (‖α‖ ‖b‖ + 2 S) +
  4 (1 + u) ^ (n + 3) (n + 1) η`;
* scaled first, otherwise: `‖α b - ∑ xⱼ yⱼ - a y‖ ≤ (1 + ε) (2 ((1 + u) ^ (n + 4) - 1) K +
  4 (1 + u) ^ (n + 3) (n + 2) η) + ε ((1 + u) ^ 2 K + 4 (1 + u) η) + δ`, with `K = ‖α‖ ‖b‖ + S`;
* scaled last, unit diagonal: `‖y - α (b - ∑ xⱼ yⱼ)‖ ≤ ‖α‖ (2 ((1 + u) ^ (n + 4) - 1) C +
  4 (1 + u) ^ (n + 3) n η) + 4 (1 + u) η`, with `C = ‖b‖ + S`;
* scaled last, otherwise: `‖α (b - ∑ xⱼ yⱼ) - a y‖ ≤ ‖α‖ ((2 (1 + u) ^ 2 - 1) R +
  2 ((1 + u) ^ 2 - 1) C) + 4 (1 + u) ‖a‖ η`, where `R` is the bound of complex `trsv`,
  `(1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`.

When `α = 0` the reference BLAS sets the result to zero, which is exact.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- If the textbook product of `z` and `w` is finite, so are `z` and `w`, and it is within
`((1 + u) ^ 2 - 1) ‖z‖ ‖w‖ + 4 (1 + u) η` of `z w`, where `‖z‖ = |z.re| + |z.im|`,
`u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_sub_le_sum_norm (z w : ComplexFloat32) (h : (mulTextbook z w).isFinite) :
    z.isFinite ∧ w.isFinite ∧
    |((mulTextbook z w).toComplex - z.toComplex * w.toComplex).re| +
      |((mulTextbook z w).toComplex - z.toComplex * w.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) *
          ((|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|)) +
        4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨hz, hw, k₁, k₂⟩ := abs_mulTextbook_sub_le z w h
  refine ⟨hz, hw, ?_⟩
  have e : (|z.re.toReal| + |z.im.toReal|) * (|w.re.toReal| + |w.im.toReal|) =
      (|z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal|) +
        (|z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal|) := by
    simp only [abs_mul]; ring
  rw [e, Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im]
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) = G at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  linarith

/-- The difference `z - ∑ xᵢ yᵢ` has norm at most `‖z‖ + ∑ ‖xᵢ‖ ‖yᵢ‖`, where
`‖z‖ = |z.re| + |z.im|`. -/
theorem abs_sub_sum_le (z : ℂ) (ps : List (ComplexFloat32 × ComplexFloat32)) :
    |(z - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).re| +
      |(z - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).im| ≤
      |z.re| + |z.im| + (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum := by
  induction ps generalizing z with
  | nil => simp
  | cons q l ih =>
    have k := abs_re_add_abs_im_mul_le q.1.toComplex q.2.toComplex
    simp only [toComplex_re, toComplex_im] at k
    have := ih (z - q.1.toComplex * q.2.toComplex)
    have t := abs_re_add_abs_im_add_le z (-(q.1.toComplex * q.2.toComplex))
    simp only [Complex.neg_re, Complex.neg_im, abs_neg] at t
    simp only [List.map_cons, List.sum_cons]
    rw [show z - (q.1.toComplex * q.2.toComplex +
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      p.1.toComplex * p.2.toComplex).sum) = z - q.1.toComplex * q.2.toComplex -
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum by ring]
    rw [← sub_eq_add_neg] at t
    linarith

/-- A finite `ps.foldl (fun t p => t - mulTextbook p.1 p.2) s` has a finite start `s`. -/
theorem isFinite_of_isFinite_foldl_sub_mulTextbook {s : ComplexFloat32}
    {ps : List (ComplexFloat32 × ComplexFloat32)}
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      s).isFinite) : s.isFinite := by
  have e : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2) s =
      (ps.map fun p => mulTextbook p.1 p.2).foldl (· - ·) s := by
    rw [List.foldl_map]
  rw [e, isFinite_iff, re_foldl_sub, im_foldl_sub] at h
  exact (isFinite_iff _).2 ⟨(Float32.isFinite_of_isFinite_foldl_sub h.1).1,
    (Float32.isFinite_of_isFinite_foldl_sub h.2).1⟩

/-- One element of complex `trsm` with the right-hand side scaled first and a unit diagonal: if
`y = ps.foldl (fun t p => t - mulTextbook p.1 p.2) (mulTextbook α b)` is finite, then
`‖y - (α b - ∑ xⱼ yⱼ)‖ ≤ ((1 + u) ^ (n + 4) - 1) (‖α‖ ‖b‖ + 2 ∑ ‖xⱼ‖ ‖yⱼ‖) +
4 (1 + u) ^ (n + 3) (n + 1) η`, where `pⱼ = (xⱼ, yⱼ)`, `‖z‖ = |z.re| + |z.im|`, `n` is the number
of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsm_unit_sub_le (α b : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite) :
    |((ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
        (mulTextbook α b)).toComplex - (α.toComplex * b.toComplex -
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            p.1.toComplex * p.2.toComplex).sum)).re| +
      |((ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
        (mulTextbook α b)).toComplex - (α.toComplex * b.toComplex -
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            p.1.toComplex * p.2.toComplex).sum)).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) *
          ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) +
            2 * (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (ps.length + 1) * 2 ^ (-150 : Int) := by
  have hsf := isFinite_of_isFinite_foldl_sub_mulTextbook h
  obtain ⟨-, -, hs⟩ := abs_mulTextbook_sub_le_sum_norm α b hsf
  obtain ⟨kr, ki⟩ := abs_foldl_sub_mulTextbook_sub_le _ ps h
  have hP := abs_re_add_abs_im_mul_le α.toComplex b.toComplex
  simp only [toComplex_re, toComplex_im] at hP
  have hsre : |(mulTextbook α b).re.toReal| = |(mulTextbook α b).toComplex.re| := by
    rw [toComplex_re]
  have hsim : |(mulTextbook α b).im.toReal| = |(mulTextbook α b).toComplex.im| := by
    rw [toComplex_im]
  rw [hsre, ← Complex.sub_re] at kr
  rw [hsim, ← Complex.sub_im] at ki
  have hS : 0 ≤ (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum :=
    List.sum_nonneg fun _ hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have hG₂ : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 := one_le_pow₀ (by linarith)
  have hGp : (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) ≤
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by lia)
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 4) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) ^ 2 by ring,
    show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 3) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) by ring]
  have hn : (0 : ℝ) ≤ ps.length := by positivity
  generalize (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
    (mulTextbook α b)).toComplex = Y at *
  generalize (mulTextbook α b).toComplex = s at *
  generalize α.toComplex * b.toComplex = P at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    p.1.toComplex * p.2.toComplex).sum = T at *
  have t₁ := abs_re_add_abs_im_add_le (Y - (s - T)) (s - P)
  rw [show Y - (s - T) + (s - P) = Y - (P - T) by ring] at t₁
  have t₂ := abs_re_add_abs_im_add_le P (s - P)
  rw [show P + (s - P) = s by ring] at t₂
  have hA : |(Y - (s - T)).re| + |(Y - (s - T)).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) * (|s.re| + |s.im| + 2 * (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) := by
    linarith
  exact trsm_unit_bound t₁ hA hs t₂ hP hG hG₂ hS hGp hn hη

/-- One element of complex `trsm` with the right-hand side scaled first and a non-unit diagonal
`a`: let `z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) (mulTextbook α b)` be finite, and let
`y` be a computed quotient `z / a` with backward error `‖a y - z‖ ≤ ε ‖z‖ + δ`. Then
`‖α b - ∑ xⱼ yⱼ - a y‖ ≤ (1 + ε) (2 ((1 + u) ^ (n + 4) - 1) K + 4 (1 + u) ^ (n + 3) (n + 2) η) +
ε ((1 + u) ^ 2 K + 4 (1 + u) η) + δ`, where `K = ‖α‖ ‖b‖ + ∑ ‖xⱼ‖ ‖yⱼ‖`, `pⱼ = (xⱼ, yⱼ)`,
`‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsm_residual_le (α b a y : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite)
    (hy : |(a.toComplex * y.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) (mulTextbook α b)).toComplex).re| +
      |(a.toComplex * y.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) (mulTextbook α b)).toComplex).im| ≤
      ε * (|(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) (mulTextbook α b)).toComplex.re| +
        |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) (mulTextbook α b)).toComplex.im|) + δ) :
    |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex * y.toComplex).re| +
      |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex * y.toComplex).im| ≤
      (1 + ε) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) *
          ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (ps.length + 2) * 2 ^ (-150 : Int)) +
        ε * ((1 + 2 ^ (-24 : Int)) ^ 2 *
            ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) + δ := by
  have hsf := isFinite_of_isFinite_foldl_sub_mulTextbook h
  obtain ⟨-, -, hs⟩ := abs_mulTextbook_sub_le_sum_norm α b hsf
  have hR := abs_trsv_residual_le (mulTextbook α b) a y ps hε h hy
  have hP := abs_re_add_abs_im_mul_le α.toComplex b.toComplex
  simp only [toComplex_re, toComplex_im] at hP
  have hsre : |(mulTextbook α b).re.toReal| = |(mulTextbook α b).toComplex.re| := by
    rw [toComplex_re]
  have hsim : |(mulTextbook α b).im.toReal| = |(mulTextbook α b).toComplex.im| := by
    rw [toComplex_im]
  rw [hsre, hsim] at hR
  have hS : 0 ≤ (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum :=
    List.sum_nonneg fun _ hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have hG₂ : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 := one_le_pow₀ (by linarith)
  have hG₁ : (0 : ℝ) ≤ 1 + 2 ^ (-24 : Int) := by linarith
  have hGp : (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) ≤
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by lia)
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 4) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) ^ 2 by ring,
    show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 3) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) by ring]
  have hn : (0 : ℝ) ≤ ps.length := by positivity
  generalize (mulTextbook α b).toComplex = s at *
  generalize α.toComplex * b.toComplex = P at *
  generalize a.toComplex * y.toComplex = Q at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    p.1.toComplex * p.2.toComplex).sum = T at *
  have t₁ := abs_re_add_abs_im_add_le (s - T - Q) (-(s - P))
  rw [show s - T - Q + -(s - P) = P - T - Q by ring] at t₁
  simp only [Complex.neg_re, Complex.neg_im, abs_neg] at t₁
  have t₂ := abs_re_add_abs_im_add_le P (s - P)
  rw [show P + (s - P) = s by ring] at t₂
  have hCs : |s.re| + |s.im| + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum ≤
      ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
      (|(s - P).re| + |(s - P).im|) := by linarith
  exact trsm_residual_bound t₁ hR hCs hs (by linarith) (by positivity) hG hG₂
    (by positivity) hε hGp hn hη hG₁

/-- One element of complex `trsm` with the solution scaled last and a unit diagonal: if
`y = mulTextbook α (ps.foldl (fun t p => t - mulTextbook p.1 p.2) b)` is finite, then
`‖y - α (b - ∑ xⱼ yⱼ)‖ ≤ ‖α‖ (2 ((1 + u) ^ (n + 4) - 1) C + 4 (1 + u) ^ (n + 3) n η) +
4 (1 + u) η`, where `C = ‖b‖ + ∑ ‖xⱼ‖ ‖yⱼ‖`, `pⱼ = (xⱼ, yⱼ)`, `‖z‖ = |z.re| + |z.im|`, `n` is the
number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsmRightT_unit_sub_le (α b : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) b)).isFinite) :
    |((mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b)).toComplex - α.toComplex * (b.toComplex -
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            p.1.toComplex * p.2.toComplex).sum)).re| +
      |((mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b)).toComplex - α.toComplex * (b.toComplex -
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            p.1.toComplex * p.2.toComplex).sum)).im| ≤
      (|α.re.toReal| + |α.im.toReal|) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) *
          (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * ps.length * 2 ^ (-150 : Int)) +
        4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨-, hz, hEy⟩ := abs_mulTextbook_sub_le_sum_norm _ _ h
  obtain ⟨kr, ki⟩ := abs_foldl_sub_mulTextbook_sub_le b ps hz
  rw [← Complex.sub_re] at kr
  rw [← Complex.sub_im] at ki
  have hbT := abs_sub_sum_le b.toComplex ps
  simp only [toComplex_re, toComplex_im] at hbT
  have hS : 0 ≤ (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum :=
    List.sum_nonneg fun _ hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have hG₂ : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 := one_le_pow₀ (by linarith)
  have hGp : (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 1) * (1 + 2 ^ (-24 : Int)) ^ 2 ≤
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) := le_of_eq (by ring)
  rw [show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 4) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) ^ 2 by ring,
    show (1 + 2 ^ (-24 : Int) : ℝ) ^ (ps.length + 3) =
      (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) * (1 + 2 ^ (-24 : Int)) by ring]
  have hn : (0 : ℝ) ≤ ps.length := by positivity
  have hzre : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).re.toReal = (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1
      p.2) b).toComplex.re := (toComplex_re _).symm
  have hzim : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).im.toReal = (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1
      p.2) b).toComplex.im := (toComplex_im _).symm
  rw [hzre, hzim] at hEy
  generalize (mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t -
      mulTextbook p.1 p.2) b)).toComplex = Y at *
  generalize (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).toComplex = z at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    p.1.toComplex * p.2.toComplex).sum = T at *
  have t₁ := abs_re_add_abs_im_add_le (Y - α.toComplex * z) (α.toComplex * (z - (b.toComplex - T)))
  rw [show Y - α.toComplex * z + α.toComplex * (z - (b.toComplex - T)) =
    Y - α.toComplex * (b.toComplex - T) by ring] at t₁
  have t₂ := abs_re_add_abs_im_mul_le α.toComplex (z - (b.toComplex - T))
  simp only [toComplex_re, toComplex_im] at t₂
  have t₃ := abs_re_add_abs_im_add_le (b.toComplex - T) (z - (b.toComplex - T))
  rw [show b.toComplex - T + (z - (b.toComplex - T)) = z by ring] at t₃
  have hW : |(z - (b.toComplex - T)).re| + |(z - (b.toComplex - T)).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) * (|b.re.toReal| + |b.im.toReal| +
        2 * (ps.map fun p =>
          (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) := by
    linarith
  exact trsmRightT_unit_bound (by linarith) hEy hW (by linarith) le_rfl rfl
    (by positivity) hS (by positivity) hG hG₂ hGp hn hη

/-- One element of complex `trsm` with the solution scaled last and a non-unit diagonal `a`: let
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` be finite, let `q` be a computed quotient
`z / a` with backward error `‖a q - z‖ ≤ ε ‖z‖ + δ`, and let `y = mulTextbook α q` be finite. Then
`‖α (b - ∑ xⱼ yⱼ) - a y‖ ≤ ‖α‖ ((2 (1 + u) ^ 2 - 1) R + 2 ((1 + u) ^ 2 - 1) C) + 4 (1 + u) ‖a‖ η`,
where `R = (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ` is the bound
of complex `trsv`, `C = ‖b‖ + ∑ ‖xⱼ‖ ‖yⱼ‖`, `pⱼ = (xⱼ, yⱼ)` (the `yⱼ` before scaling),
`‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsmRightT_residual_le (α b a q : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32)) {ε δ : ℝ} (hε : 0 ≤ ε)
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
        b).isFinite)
    (hq : |(a.toComplex * q.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b).toComplex).re| +
      |(a.toComplex * q.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b).toComplex).im| ≤
      ε * (|(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) b).toComplex.re| +
        |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) b).toComplex.im|) + δ)
    (hy : (mulTextbook α q).isFinite) :
    |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex * (mulTextbook α q).toComplex).re| +
      |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex * (mulTextbook α q).toComplex).im| ≤
      (|α.re.toReal| + |α.im.toReal|) * ((2 * (1 + 2 ^ (-24 : Int)) ^ 2 - 1) *
          ((1 + ε) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
              (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
                (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
              4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
            ε * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
            δ) +
          2 * ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum)) +
        4 * (1 + 2 ^ (-24 : Int)) * (|a.re.toReal| + |a.im.toReal|) * 2 ^ (-150 : Int) := by
  obtain ⟨-, -, hEy⟩ := abs_mulTextbook_sub_le_sum_norm _ _ hy
  have hR := abs_trsv_residual_le b a q ps hε h hq
  have hbT := abs_sub_sum_le b.toComplex ps
  simp only [toComplex_re, toComplex_im] at hbT
  have h2 := abs_re_add_abs_im_mul_le_two_mul a.toComplex q.toComplex
  simp only [toComplex_re, toComplex_im] at h2
  have hqre : q.re.toReal = q.toComplex.re := (toComplex_re _).symm
  have hqim : q.im.toReal = q.toComplex.im := (toComplex_im _).symm
  rw [hqre, hqim] at hEy h2
  have hG₂ : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
                    linarith)
  generalize (mulTextbook α q).toComplex = Y at *
  generalize q.toComplex = Q at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    p.1.toComplex * p.2.toComplex).sum = T at *
  have t₁ := abs_re_add_abs_im_add_le (α.toComplex * (b.toComplex - T - a.toComplex * Q))
    (a.toComplex * (-(Y - α.toComplex * Q)))
  rw [show α.toComplex * (b.toComplex - T - a.toComplex * Q) +
    a.toComplex * (-(Y - α.toComplex * Q)) =
      α.toComplex * (b.toComplex - T) - a.toComplex * Y by ring] at t₁
  have t₂ := abs_re_add_abs_im_mul_le α.toComplex (b.toComplex - T - a.toComplex * Q)
  have t₃ := abs_re_add_abs_im_mul_le a.toComplex (-(Y - α.toComplex * Q))
  simp only [toComplex_re, toComplex_im, Complex.neg_re, Complex.neg_im, abs_neg] at t₂ t₃
  have t₄ := abs_re_add_abs_im_add_le (b.toComplex - T) (-(b.toComplex - T - a.toComplex * Q))
  rw [show b.toComplex - T + -(b.toComplex - T - a.toComplex * Q) = a.toComplex * Q by ring] at t₄
  simp only [Complex.neg_re, Complex.neg_im, abs_neg] at t₄
  have hNa : 0 ≤ |α.re.toReal| + |α.im.toReal| := by positivity
  have t₅ := mul_le_mul_of_nonneg_left hR hNa
  refine trsmRightT_residual_bound (R := ((1 + ε) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) -
      1) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
      4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
      ε * (|b.re.toReal| + |b.im.toReal| + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) + δ))
    (K := (|b.re.toReal| + |b.im.toReal| + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum))
    (by linarith) hEy h2 (by linarith) hNa (by positivity) hG₂ |>.trans (le_of_eq ?_)
  ring

end ComplexFloat32
