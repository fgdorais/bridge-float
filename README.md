# bridge-float

Relates Lean core's `Float` and `Float32` to Mathlib's real numbers.

Lean core defines `Float` in Lean's logic by a model of IEEE 754 binary64
(`Float.Model`), and `Float32` by a model of binary32. Core states no theorems about these
models. This library proves, from the models themselves, error bounds for the arithmetic of
`Float`, `Float32`, and `ComplexFloat` and `ComplexFloat32` from
[batteries-complex-float](https://github.com/fgdorais/batteries-complex-float), and for the BLAS
routines built on them, as the reference BLAS computes them.

Throughout, `u = 2 ^ (-53)` and `η = 2 ^ (-1075)` for `Float` (`2 ^ (-24)` and `2 ^ (-150)` for
`Float32`), and `‖z‖₁ = |z.re| + |z.im|` is the norm used in the complex bounds: it is notation,
scoped in `BridgeFloat` (`open BridgeFloat`), for both `ℂ` and `ComplexFloat`.

## Layout

| Folder | Contents |
| --- | --- |
| `BridgeFloat/Real/Rounding/` | rounding to nearest in the reals and the standard model of each operation |
| `BridgeFloat/Real/Complex/` | the norm `‖z‖₁` and the real algebra of complex division |
| `BridgeFloat/Real/BLAS/` | the real algebra of the BLAS error bounds |
| `BridgeFloat/Float64/` | `Float`: `Basic` (`toReal`, the standard model), `Scale`, `Hypot`, `MulErr`, and `Sum`, `Axpy`, `Gemv`, `Gemm`, `Trsv`, `Trsm` |
| `BridgeFloat/ComplexFloat64/` | `ComplexFloat`: `Basic` (`toComplex`, `+`, `-`), `Mul`, `Div`, `Abs`, `MulTextbook`, `Sum`, the BLAS routines, and gfortran's division (`DivGfortran`, `SolveGfortran`) |
| `BridgeFloat/Float32/`, `BridgeFloat/ComplexFloat32/` | the same for `Float32` and `ComplexFloat32`, plus `Float32/Convert` |

`import BridgeFloat` imports everything.

## Floats and the reals (`Float64/`, `Float32/`)

- `toReal` is the real value of a finite float.
- A non-finite operand gives a non-finite result for `+`, `-`, `*`, `/`, `sqrt` and `fma`.
- The standard model of floating-point arithmetic holds for these operations: for a finite
  result, `fl(a ∘ b) = (a ∘ b) (1 + δ) + ε` with `|δ| ≤ u`, `|ε| ≤ η` and `δ ε = 0`.
- Some operations are exact: negation, absolute value, scaling by a power of two without
  underflow, and the error-free product `fma a b (-(a * b)) = a * b - fl(a * b)`.
- On finite floats, `<`, `≤`, `==`, `maximum` and `minimum` agree with the real values.
- Floats have a range: `|x| < 2 ^ 1024`, and `|x| ≥ 2 ^ (-1074)` unless zero; a sum, difference,
  product or `fma` of finite floats at most `2 ^ 1023` in absolute value does not overflow.
- For the `Float` helpers that batteries-complex-float uses (`Scale`, `MulErr`, `Hypot`):
  `twoPow n = 2 ^ n`; `ldexp` is exact or has relative error `u` or absolute error `2 η`;
  `exponent? x = some e` gives `2 ^ e ≤ |x| < 2 ^ (e + 1)`; `mulErr` of a finite product is finite
  and at most `2 ^ 1018`; and a finite `hypot x y` is within
  `2 u √(x ^ 2 + y ^ 2) + 2 ^ (-1074)` of `√(x ^ 2 + y ^ 2)`.

## Complex floats (`ComplexFloat64/`, `ComplexFloat32/`)

- `toComplex` is the complex value of a finite complex float (`Basic`).
- Negation and conjugation are exact, and each part of `+` and `-` has relative error at most `u`
  (`Basic`).
- Each part of `*` (Annex G of C, with the rounding errors of the products recovered by `fma`)
  has relative error at most `2 u + u ^ 2`, up to a second-order term, when each exact product is
  zero or at least `2 ^ (-969)` in absolute value (`Mul`).
- For `z / w` (Annex G) with `z = a + b i` and `w = c + d i ≠ 0` finite and a finite result, each
  part is within `7 u` of the exact part, up to `2 u ^ 2 (1 + u) |b d| / |w| ^ 2` (`|a d|` for the
  imaginary part), `2 ^ (-1500) (|a| + |b|) / (|c| + |d|)` and `2 ^ (-1074)` (`2 ^ (-200)` and
  `2 ^ (-149)` for `ComplexFloat32`) (`Div`).
- A finite `z.abs` is within `2 u |z|` of `|z|`, up to `2 ^ (-1074)` (`Abs`).
- `mulTextbook`, the textbook product that the reference BLAS computes, has each part within
  `((1 + u) ^ 2 - 1) ‖z‖₁ ‖w‖₁ + 2 (1 + u) η` of the exact part (`MulTextbook`).

## BLAS routines

Each bound is for one element of the result, computed as `List.foldl` over the terms in the
order of the reference BLAS, with `n` terms. No bound needs an overflow hypothesis: a finite result
has finite intermediate values. Real bounds are in `Float64/`, complex ones in `ComplexFloat64/`,
under the routine's name; the complex routines other than `Sum` use the textbook product
`mulTextbook`.

- Sums and dot products (`Sum`): `((s + x₁) + x₂) + ⋯` is within `((1 + u) ^ n - 1) (|s| + ∑ |xᵢ|)`
  of the exact sum, and `((s + x₁ y₁) + x₂ y₂) + ⋯` is within
  `((1 + u) ^ (n + 1) - 1) (|s| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of the exact dot product. For
  `ComplexFloat`, each part of a sum has the same bound with the absolute values of that part,
  and if every product meets the underflow hypotheses of `*`, the real part of a dot product is
  within `((1 + u) ^ (n + 3) - 1) (|s.re| + ∑ (|aᵢ cᵢ| + |bᵢ dᵢ|))` of the exact one
  (`|aᵢ dᵢ| + |bᵢ cᵢ|` for the imaginary part).
- `axpy`: a finite `a * x + y` is within
  `((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`, and with the textbook complex
  product, the real part of `y + a x` is within
  `((1 + u) ^ 3 - 1) (|y.re| + |a.re x.re| + |a.im x.im|) + 2 (1 + u) ^ 2 η` of the exact one
  (`|a.re x.im| + |a.im x.re|` for the imaginary part).
- Real `gemv`, in the two loop orders of the reference BLAS: without transpose,
  `((s + (α * x₁) * a₁) + (α * x₂) * a₂) + ⋯` is within
  `((1 + u) ^ (n + 2) - 1) (|s| + ∑ |α xᵢ aᵢ|) + (1 + u) ^ (n + 1) η ∑ |aᵢ| + (1 + u) ^ n n η` of
  `s + α ∑ xᵢ aᵢ`, and with transpose, `b + α * ((0 + a₁ * x₁) + ⋯)` is within
  `((1 + u) ^ (n + 3) - 1) (|b| + |α| ∑ |aᵢ xᵢ|) + (1 + u) η + (1 + u) ^ (n + 2) |α| n η` of
  `b + α ∑ aᵢ xᵢ`.
- Complex `gemv`: each part is
  within `((1 + u) ^ (n + 6) - 1) (|s| + ‖α‖₁ ∑ ‖xᵢ‖₁ ‖aᵢ‖₁) + 2 (1 + u) ^ (n + 5) η ∑ ‖aᵢ‖₁ +
  2 (1 + u) ^ (n + 1) n η` of the exact part without transpose, and within
  `((1 + u) ^ (n + 5) - 1) (|b| + ‖α‖₁ ∑ ‖aᵢ‖₁ ‖xᵢ‖₁) + 2 (1 + u) ^ (n + 4) ‖α‖₁ n η +
  2 (1 + u) ^ 2 η` with transpose (or conjugate transpose, with conjugated `aᵢ`).
- `gemm`: the forms without transpose of `A` are the `gemv` column sweep above. With
  `A` transposed, `α * D + β * c`, where `D = (0 + a₁ * b₁) + ⋯`, is within
  `((1 + u) ^ (n + 3) - 1) (|α| ∑ |aᵢ bᵢ| + |β c|) + (1 + u) ^ (n + 2) |α| n η + 2 (1 + u) η` of
  `α ∑ aᵢ bᵢ + β c` (`α * D` alone has `n + 2`, `n + 1` and `η`); for complex numbers each part is
  within `((1 + u) ^ (n + 5) - 1) (‖α‖₁ ∑ ‖aᵢ‖₁ ‖bᵢ‖₁ + ‖β‖₁ ‖c‖₁) + 2 (1 + u) ^ (n + 4) ‖α‖₁ n η +
  4 (1 + u) ^ 2 η` (`α D` alone has `n + 4`, `n + 3` and `2 (1 + u) η`).
- Real `trsv`, `y = ((b - x₁ * y₁) - x₂ * y₂ - ⋯) / a`, as a row residual (backward
  error): `|b - ∑ xᵢ yᵢ - a y| ≤ ((1 + u) ^ (n + 2) - 1) (|b| + ∑ |xᵢ yᵢ|) +
  (1 + u) ^ (n + 1) n η + |a| η`; with a unit diagonal there is no division, and the computed
  value is within `((1 + u) ^ (n + 1) - 1) (|b| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of
  `b - ∑ xᵢ yᵢ`. The terms are a list, so this covers both triangles, with or without transpose.
- Complex `trsv`: with a unit diagonal each part is within
  `((1 + u) ^ (n + 2) - 1) (|b| + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁) + 2 (1 + u) ^ (n + 1) n η` of the exact part of
  `b - ∑ xᵢ yᵢ`; otherwise, given a bound `‖a y - z‖₁ ≤ ε ‖z‖₁ + δ` for the division, the row
  residual is
  `‖b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`
  with `C = ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`.
- Real `trsm`, which solves `op(A) X = α B` or `X op(A) = α B` as `trsv` does,
  with `α` applied first (`fl(α b) - ∑ xᵢ yᵢ`, then `/ a`) or, for `X Aᵀ = α B`, last
  (`fl(α ((b - ∑ xᵢ yᵢ) / a))`): with `α` first, the row residual is
  `|α b - ∑ xᵢ yᵢ - a y| ≤ ((1 + u) ^ (n + 3) - 1) (|α b| + ∑ |xᵢ yᵢ|) +
  (1 + u) ^ (n + 2) (n + 1) η + |a| η`; with `α` last,
  `|α (b - ∑ xᵢ yᵢ) - a y| ≤ |α| ((1 + u) ^ (n + 3) - 1) (|b| + ∑ |xᵢ yᵢ|) +
  |α| (1 + u) ^ (n + 2) n η + ((1 + u) |α| + 1) |a| η`; unit diagonals have similar bounds.
- Complex `trsm`, in the same two forms: with `α` first,
  `‖α b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 4) - 1) K + 4 (1 + u) ^ (n + 3) (n + 2) η) +
  ε ((1 + u) ^ 2 K + 4 (1 + u) η) + δ` with `K = ‖α‖₁ ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`, given the backward
  error `ε`, `δ` of the division as for complex `trsv`; with `α` last, `‖α (b - ∑ xᵢ yᵢ) - a y‖₁` is
  at most `‖α‖₁ ((2 (1 + u) ^ 2 - 1) R + 2 ((1 + u) ^ 2 - 1) C) + 4 (1 + u) ‖a‖₁ η`, where `R` is
  the bound of complex `trsv`; unit diagonals have similar bounds, and gfortran's division (below)
  gives `ε` and `δ`.

## gfortran's complex division (`ComplexFloat64/DivGfortran`, `ComplexFloat32/DivGfortran`)

gfortran compiles complex division, which the reference BLAS uses, to calls of libgcc.

- In `Float`, `ComplexFloat.divGfortran` is libgcc's `__divdc3` (Smith's algorithm with scaling):
  if `w` is finite and non-zero with parts at most `2 ^ 969` in absolute value and
  `q = divGfortran z w` is finite, then `‖w q - z‖₁ ≤ 2 ^ (-45) ‖z‖₁ + 2 ^ (-1068) (1 + ‖w‖₁)`.
- In `Float32`, `ComplexFloat32.divGfortran` is libgcc's `__divsc3` (the textbook quotient
  computed in `Float`): if `w` is finite and non-zero and `q` is finite, then
  `‖w q - z‖₁ ≤ 2 ^ (-22) ‖z‖₁ + 2 ^ (-148) ‖w‖₁`.

Plugged into the bounds above, these give the row residuals of complex `trsv` and `trsm` with a
non-unit diagonal (`SolveGfortran`).

## Conversions between `Float32` and `Float` (`Float32/Convert`)

`Float32.toFloat'` is exact, and `Float.toFloat32'` has relative error `2 ^ (-24)` or absolute
error `2 ^ (-150)`. Core's conversions are opaque in this toolchain; these are copies of the
definitions in core's development branch, which has a logical model for them, and
`ComplexFloat32.divGfortran` uses them. Until a release of core has that model, the `Float32`
division results are about these copies, not core's conversions.

## Generated files

The files in `BridgeFloat/Float32/` and `BridgeFloat/ComplexFloat32/` are generated from the
files of the same name in `BridgeFloat/Float64/` and `BridgeFloat/ComplexFloat64/` by
`python3 scripts/generate.py`; edit the 64-bit files and rerun the script. The exceptions are
written by hand: `Float32/Convert.lean`, and `ComplexFloat32/DivGfortran.lean` and
`ComplexFloat32/SolveGfortran.lean`, since `__divsc3` computes differently from `__divdc3`.

As for every proof about `Float`, the compiled code is trusted to agree with the model.

## Building

```
lake exe cache get
lake build
```
