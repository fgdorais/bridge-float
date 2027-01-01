/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.ComplexFloat
public import BridgeFloat.ComplexFloat32
public import BridgeFloat.Float
public import BridgeFloat.Float32
public import BridgeFloat.Real.Compare
public import BridgeFloat.Real.DivSqrt
public import BridgeFloat.Real.Exact
public import BridgeFloat.Real.Fma
public import BridgeFloat.Real.Hypot
public import BridgeFloat.Real.Ops
public import BridgeFloat.Real.Quotient
public import BridgeFloat.Real.Range
public import BridgeFloat.Real.Round
public import BridgeFloat.Real.StandardModel
public import BridgeFloat.Real.Sum
public import BridgeFloat.Real.Axpy
public import BridgeFloat.Real.Gemv
public import BridgeFloat.Real.ComplexGemv
public import BridgeFloat.Real.ComplexNorm
public import BridgeFloat.Real.Gemm
public import BridgeFloat.Real.SmithDiv
public import BridgeFloat.Real.TextbookDiv
public import BridgeFloat.Real.Trsm
public import BridgeFloat.Real.ComplexTrsm
public import BridgeFloat.Real.TwoProd
public import BridgeFloat.Scalar
public import BridgeFloat.Scalar32
public import BridgeFloat.Sum
public import BridgeFloat.Sum32
public import BridgeFloat.ComplexSum
public import BridgeFloat.ComplexSum32
public import BridgeFloat.Axpy
public import BridgeFloat.Axpy32
public import BridgeFloat.ComplexAxpy
public import BridgeFloat.ComplexAxpy32
public import BridgeFloat.ComplexMulTextbook
public import BridgeFloat.ComplexMulTextbook32
public import BridgeFloat.Gemv
public import BridgeFloat.Gemv32
public import BridgeFloat.ComplexGemv
public import BridgeFloat.ComplexGemv32
public import BridgeFloat.Gemm
public import BridgeFloat.Gemm32
public import BridgeFloat.ComplexGemm
public import BridgeFloat.ComplexGemm32
public import BridgeFloat.Trsv
public import BridgeFloat.Trsv32
public import BridgeFloat.ComplexTrsv
public import BridgeFloat.ComplexTrsv32
public import BridgeFloat.Trsm
public import BridgeFloat.Trsm32
public import BridgeFloat.ComplexTrsm
public import BridgeFloat.ComplexTrsm32
public import BridgeFloat.ComplexDivGfortran
public import BridgeFloat.ComplexDivGfortran32
public import BridgeFloat.ComplexSolveGfortran
public import BridgeFloat.ComplexSolveGfortran32
public import BridgeFloat.Convert

/-!
# Bridge from `Float` to the reals

Relates Lean core's logical model of `Float` and `Float32` (`Float.Model`, `Float32.Model`) to
Mathlib's real numbers: the real value of a finite float, and the rounding error of each
arithmetic operation. It also relates `ComplexFloat` and `ComplexFloat32` (from
batteries-complex-float) to Mathlib's complex numbers.
-/

