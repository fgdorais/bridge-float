/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Rounding.Compare
public import BridgeFloat.Real.Rounding.DivSqrt
public import BridgeFloat.Real.Rounding.Exact
public import BridgeFloat.Real.Rounding.Fma
public import BridgeFloat.Real.Rounding.Hypot
public import BridgeFloat.Real.Rounding.Ops
public import BridgeFloat.Real.Rounding.Range
public import BridgeFloat.Real.Rounding.Round
public import BridgeFloat.Real.Rounding.StandardModel
public import BridgeFloat.Real.Rounding.TwoProd
public import BridgeFloat.Real.Complex.Norm
public import BridgeFloat.Real.Complex.Quotient
public import BridgeFloat.Real.Complex.SmithDiv
public import BridgeFloat.Real.Complex.TextbookDiv
public import BridgeFloat.Real.BLAS.Axpy
public import BridgeFloat.Real.BLAS.ComplexGemv
public import BridgeFloat.Real.BLAS.ComplexTrsm
public import BridgeFloat.Real.BLAS.Gemm
public import BridgeFloat.Real.BLAS.Gemv
public import BridgeFloat.Real.BLAS.Sum
public import BridgeFloat.Real.BLAS.Trsm
public import BridgeFloat.Float64.Axpy
public import BridgeFloat.Float64.Basic
public import BridgeFloat.Float64.Gemm
public import BridgeFloat.Float64.Gemv
public import BridgeFloat.Float64.Hypot
public import BridgeFloat.Float64.MulErr
public import BridgeFloat.Float64.Scale
public import BridgeFloat.Float64.Sum
public import BridgeFloat.Float64.Trsm
public import BridgeFloat.Float64.Trsv
public import BridgeFloat.Float32.Axpy
public import BridgeFloat.Float32.Basic
public import BridgeFloat.Float32.Convert
public import BridgeFloat.Float32.Gemm
public import BridgeFloat.Float32.Gemv
public import BridgeFloat.Float32.Hypot
public import BridgeFloat.Float32.MulErr
public import BridgeFloat.Float32.Scale
public import BridgeFloat.Float32.Sum
public import BridgeFloat.Float32.Trsm
public import BridgeFloat.Float32.Trsv
public import BridgeFloat.ComplexFloat64.Abs
public import BridgeFloat.ComplexFloat64.Axpy
public import BridgeFloat.ComplexFloat64.Basic
public import BridgeFloat.ComplexFloat64.Div
public import BridgeFloat.ComplexFloat64.DivGfortran
public import BridgeFloat.ComplexFloat64.Gemm
public import BridgeFloat.ComplexFloat64.Gemv
public import BridgeFloat.ComplexFloat64.Mul
public import BridgeFloat.ComplexFloat64.MulTextbook
public import BridgeFloat.ComplexFloat64.SolveGfortran
public import BridgeFloat.ComplexFloat64.Sum
public import BridgeFloat.ComplexFloat64.Trsm
public import BridgeFloat.ComplexFloat64.Trsv
public import BridgeFloat.ComplexFloat32.Abs
public import BridgeFloat.ComplexFloat32.Axpy
public import BridgeFloat.ComplexFloat32.Basic
public import BridgeFloat.ComplexFloat32.Div
public import BridgeFloat.ComplexFloat32.DivGfortran
public import BridgeFloat.ComplexFloat32.Gemm
public import BridgeFloat.ComplexFloat32.Gemv
public import BridgeFloat.ComplexFloat32.Mul
public import BridgeFloat.ComplexFloat32.MulTextbook
public import BridgeFloat.ComplexFloat32.SolveGfortran
public import BridgeFloat.ComplexFloat32.Sum
public import BridgeFloat.ComplexFloat32.Trsm
public import BridgeFloat.ComplexFloat32.Trsv

/-!
# Bridge from `Float` to the reals

Relates Lean core's logical model of `Float` and `Float32` (`Float.Model`, `Float32.Model`) to
Mathlib's real numbers: the real value of a finite float, and the rounding error of each
arithmetic operation. It also relates `ComplexFloat` and `ComplexFloat32` (from
batteries-complex-float) to Mathlib's complex numbers, and bounds the error of BLAS routines as
the reference BLAS computes them.

* `BridgeFloat.Real.Rounding`: rounding to nearest in the reals, and the standard model of each
  operation;
* `BridgeFloat.Real.Complex`: the norm `‖z‖₁ = |z.re| + |z.im|` and the real algebra of complex
  division;
* `BridgeFloat.Real.BLAS`: the real algebra of the BLAS error bounds;
* `BridgeFloat.Float64` and `BridgeFloat.ComplexFloat64`: the results for `Float` and
  `ComplexFloat`;
* `BridgeFloat.Float32` and `BridgeFloat.ComplexFloat32`: the same for `Float32` and
  `ComplexFloat32`, mostly generated from the former by `scripts/generate.py`.
-/

