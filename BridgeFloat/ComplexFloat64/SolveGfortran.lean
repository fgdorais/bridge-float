/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.ComplexFloat64.DivGfortran
public import BridgeFloat.ComplexFloat64.Trsm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex triangular solves with gfortran's division

The residual bounds of complex `trsv` and `trsm` in `BridgeFloat.ComplexFloat64.Trsv` and
`BridgeFloat.ComplexFloat64.Trsm` take the backward error of the division by the diagonal as a
hypothesis. Here that division is `ComplexFloat.divGfortran`, which the reference BLAS uses, and
the hypothesis is discharged by its backward error bound `abs_divGfortran_residual_le`.
-/

public section

namespace ComplexFloat

open Gfortran BridgeFloat

/-- One element of complex `trsv` with a non-unit diagonal, as the reference BLAS computes it,
dividing by the diagonal element `a` with `divGfortran`: if
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` and `y = divGfortran z a` are finite, and `a`
is finite and non-zero with parts at most `2 ^ 969` in absolute value, then
`‖b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`,
where `ε = 2 ^ (-45)`, `δ = 2 ^ (-1068) (1 + ‖a‖₁)`, `C = ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`, `pᵢ = (xᵢ, yᵢ)`,
`‖z‖₁ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-53)` and `η = 2 ^ (-1075)`. -/
theorem abs_trsv_divGfortran_residual_le (b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) b) a).isFinite) :
    ‖b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a).toComplex‖₁ ≤
      (1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 2) - 1) *
          (‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-1075 : Int)) +
        2 ^ (-45 : Int) * (‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) =>
            ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsv_residual_le b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the right-hand side scaled first and a non-unit diagonal,
as the reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` (parts
of `a` at most `2 ^ 969` in absolute value): the bound of `abs_trsm_residual_le` with
`ε = 2 ^ (-45)` and `δ = 2 ^ (-1068) (1 + ‖a‖₁)`. -/
theorem abs_trsm_divGfortran_residual_le (α b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) (mulTextbook α b)) a).isFinite) :
    ‖α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex‖₁ ≤
      (1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 4) - 1) *
          (‖α‖₁ * ‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 3) * (ps.length + 2) * 2 ^ (-1075 : Int)) +
        2 ^ (-45 : Int) * ((1 + 2 ^ (-53 : Int)) ^ 2 *
            (‖α‖₁ * ‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-53 : Int)) * 2 ^ (-1075 : Int)) +
        2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsm_residual_le α b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the solution scaled last and a non-unit diagonal, as the
reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` (parts of
`a` at most `2 ^ 969` in absolute value) and then multiplying by `α`: the bound of
`abs_trsmRightT_residual_le` with `ε = 2 ^ (-45)` and `δ = 2 ^ (-1068) (1 + ‖a‖₁)`. -/
theorem abs_trsmRightT_divGfortran_residual_le (α b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) b) a)).isFinite) :
    ‖α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex‖₁ ≤
      ‖α‖₁ * ((2 * (1 + 2 ^ (-53 : Int)) ^ 2 - 1) *
          ((1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 2) - 1) *
              (‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
              4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-1075 : Int)) +
            2 ^ (-45 : Int) * (‖b‖₁ + (ps.map fun (p : ComplexFloat × ComplexFloat) =>
              ‖p.1‖₁ * ‖p.2‖₁).sum) +
            2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|)) +
          2 * ((1 + 2 ^ (-53 : Int)) ^ 2 - 1) * (‖b‖₁ +
              (ps.map fun (p : ComplexFloat × ComplexFloat) =>
            ‖p.1‖₁ * ‖p.2‖₁).sum)) +
        4 * (1 + 2 ^ (-53 : Int)) * ‖a‖₁ * 2 ^ (-1075 : Int) := by
  have hq := (abs_mulTextbook_sub_le α _ hy).2.1
  refine abs_trsmRightT_residual_le α b a _ ps (by positivity) h ?_ hy
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hq
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

end ComplexFloat
