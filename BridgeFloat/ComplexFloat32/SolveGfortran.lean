/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.ComplexFloat32.DivGfortran
public import BridgeFloat.ComplexFloat32.Trsm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-precision complex triangular solves with gfortran's division

The residual bounds of complex `trsv` and `trsm` in `BridgeFloat.ComplexFloat32.Trsv` and
`BridgeFloat.ComplexFloat32.Trsm` take the backward error of the division by the diagonal as a
hypothesis. Here that division is `ComplexFloat32.divGfortran`, which the reference BLAS uses, and
the hypothesis is discharged by its backward error bound `abs_divGfortran_residual_le`.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- One element of single-precision complex `trsv` with a non-unit diagonal, as the reference
BLAS computes it, dividing by the diagonal element `a` with `divGfortran`: if
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` and `y = divGfortran z a` are finite, and `a`
is finite and non-zero, then
`‖b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`,
where `ε = 2 ^ (-22)`, `δ = 2 ^ (-148) ‖a‖₁`, `C = ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`, `pᵢ = (xᵢ, yᵢ)`,
`‖z‖₁ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsv_divGfortran_residual_le (b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) b) a).isFinite) :
    ‖b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a).toComplex‖₁ ≤
      (1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
        2 ^ (-22 : Int) * (‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 ^ (-148 : Int) * ‖a‖₁ := by
  refine abs_trsv_residual_le b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the right-hand side scaled first and a non-unit diagonal,
as the reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran`:
the bound of `abs_trsm_residual_le` with `ε = 2 ^ (-22)` and `δ = 2 ^ (-148) ‖a‖₁`. -/
theorem abs_trsm_divGfortran_residual_le (α b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) (mulTextbook α b)) a).isFinite) :
    ‖α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex‖₁ ≤
      (1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) *
          (‖α‖₁ * ‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (ps.length + 2) * 2 ^ (-150 : Int)) +
        2 ^ (-22 : Int) * ((1 + 2 ^ (-24 : Int)) ^ 2 *
            (‖α‖₁ * ‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
              ‖p.1‖₁ * ‖p.2‖₁).sum) +
          4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) +
        2 ^ (-148 : Int) * ‖a‖₁ := by
  refine abs_trsm_residual_le α b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the solution scaled last and a non-unit diagonal, as the
reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` and
then multiplying by `α`: the bound of `abs_trsmRightT_residual_le` with `ε = 2 ^ (-22)` and
`δ = 2 ^ (-148) ‖a‖₁`. -/
theorem abs_trsmRightT_divGfortran_residual_le (α b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) b) a)).isFinite) :
    ‖α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex‖₁ ≤
      ‖α‖₁ * ((2 * (1 + 2 ^ (-24 : Int)) ^ 2 - 1) *
          ((1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
              (‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
              4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
            2 ^ (-22 : Int) * (‖b‖₁ + (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
              ‖p.1‖₁ * ‖p.2‖₁).sum) +
            2 ^ (-148 : Int) * ‖a‖₁) +
          2 * ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (‖b‖₁ +
              (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
            ‖p.1‖₁ * ‖p.2‖₁).sum)) +
        4 * (1 + 2 ^ (-24 : Int)) * ‖a‖₁ * 2 ^ (-150 : Int) := by
  have hq := (abs_mulTextbook_sub_le α _ hy).2.1
  refine abs_trsmRightT_residual_le α b a _ ps (by positivity) h ?_ hy
  have := abs_divGfortran_residual_le _ a ha ha0 hq
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

end ComplexFloat32
