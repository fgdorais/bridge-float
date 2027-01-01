# bridge-float

Relates Lean core's `Float` and `Float32` to Mathlib's real numbers.

Lean core defines `Float` in Lean's logic by a model of IEEE 754 binary64
(`Float.Model`), and `Float32` by a model of binary32. Core states no theorems about these
models. This library proves, from the models themselves:

- `toReal`, the real value of a finite float;
- that a non-finite operand gives a non-finite result for `+`, `-`, `*`, `/`, `sqrt` and `fma`;
- the standard model of floating-point arithmetic for these operations: for a finite result,
  `fl(a ∘ b) = (a ∘ b) (1 + δ) + ε` with `|δ| ≤ u`, `|ε| ≤ η` and `δ ε = 0`;
- exact operations: negation, absolute value, scaling by a power of two without underflow, and
  the error-free product `fma a b (-(a * b)) = a * b - fl(a * b)`;
- that `<`, `≤`, `==`, `maximum` and `minimum` agree with the real values on finite floats;
- the range of floats (`|x| < 2 ^ 1024`, and `|x| ≥ 2 ^ (-1074)` unless zero) and that a sum,
  difference, product or `fma` of finite floats at most `2 ^ 1023` in absolute value does not
  overflow;
- for the `Float` helpers of batteries-complex-float: `twoPow n = 2 ^ n`, `ldexp` exact or with
  relative error `u` or absolute error `2 η`, `mulErr` of a finite product finite and at most
  `2 ^ 1022`, and the bounds `2 ^ e ≤ |x| < 2 ^ (e + 1)` of
  `exponent? x = some e`, and `|hypot x y - √(x ^ 2 + y ^ 2)| ≤ 2 u √(x ^ 2 + y ^ 2) + 2 ^ (-1074)`
  for a finite result;
- for `ComplexFloat` and `ComplexFloat32` from
  [batteries-complex-float](https://github.com/fgdorais/batteries-complex-float): `toComplex`,
  exact negation and conjugation, and error bounds for each part of `+`, `-`, `*` and `/`.
  For `z / w` with `z = a + b i` and `w = c + d i ≠ 0` finite and a finite result, each part is
  within `7 u` of the exact part, up to `2 u ^ 2 (1 + u) |b d| / |w| ^ 2` (`|a d|` for the
  imaginary part), `2 ^ (-1500) (|a| + |b|) / (|c| + |d|)` and `2 ^ (-1074)`
  (`2 ^ (-200)` and `2 ^ (-149)` for `ComplexFloat32`). A finite `z.abs` is within `2 u |z|`
  of `|z|`, up to `2 ^ (-1074)`;
- recursive summation and dot products in the order of reference BLAS, as `List.foldl`: with
  `n` terms and a finite result, `((s + x₁) + x₂) + ⋯` is within `((1 + u) ^ n - 1) (|s| + ∑ |xᵢ|)`
  of the exact sum, and `((s + x₁ y₁) + x₂ y₂) + ⋯` is within
  `((1 + u) ^ (n + 1) - 1) (|s| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of the exact dot product. For
  `ComplexFloat`, each part of a sum has the same bound with the absolute values of that part,
  and if every product meets the underflow hypotheses of `*`, the real part of a dot product is
  within `((1 + u) ^ (n + 3) - 1) (|s.re| + ∑ (|aᵢ cᵢ| + |bᵢ dᵢ|))` of the exact one
  (`|aᵢ dᵢ| + |bᵢ cᵢ|` for the imaginary part);
- one element of `axpy`: a finite `a * x + y` is within
  `((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`, and with the textbook complex
  product, the real part of `y + a x` is within
  `((1 + u) ^ 3 - 1) (|y.re| + |a.re x.re| + |a.im x.im|) + 2 (1 + u) ^ 2 η` of the exact one
  (`|a.re x.im| + |a.im x.re|` for the imaginary part);
- one element of real `gemv`, in the two loop orders of the reference BLAS: without transpose,
  `((s + (α * x₁) * a₁) + (α * x₂) * a₂) + ⋯` is within
  `((1 + u) ^ (n + 2) - 1) (|s| + ∑ |α xᵢ aᵢ|) + (1 + u) ^ (n + 1) η ∑ |aᵢ| + (1 + u) ^ n n η` of
  `s + α ∑ xᵢ aᵢ`, and with transpose, `b + α * ((0 + a₁ * x₁) + ⋯)` is within
  `((1 + u) ^ (n + 3) - 1) (|b| + |α| ∑ |aᵢ xᵢ|) + (1 + u) η + (1 + u) ^ (n + 2) |α| n η` of
  `b + α ∑ aᵢ xᵢ`;
- one element of complex `gemv`, with the textbook product `ComplexFloat.mulTextbook` (what the
  reference BLAS computes when the result is finite) and `‖z‖₁ = |z.re| + |z.im|`: each part is
  within `((1 + u) ^ (n + 6) - 1) (|s| + ‖α‖₁ ∑ ‖xᵢ‖₁ ‖aᵢ‖₁) + 2 (1 + u) ^ (n + 5) η ∑ ‖aᵢ‖₁ +
  2 (1 + u) ^ (n + 1) n η` of the exact part without transpose, and within
  `((1 + u) ^ (n + 5) - 1) (|b| + ‖α‖₁ ∑ ‖aᵢ‖₁ ‖xᵢ‖₁) + 2 (1 + u) ^ (n + 4) ‖α‖₁ n η +
  2 (1 + u) ^ 2 η` with transpose (or conjugate transpose, with conjugated `aᵢ`);
- one element of `gemm`: the forms without transpose of `A` are the `gemv` column sweep above. With
  `A` transposed, `α * D + β * c`, where `D = (0 + a₁ * b₁) + ⋯`, is within
  `((1 + u) ^ (n + 3) - 1) (|α| ∑ |aᵢ bᵢ| + |β c|) + (1 + u) ^ (n + 2) |α| n η + 2 (1 + u) η` of
  `α ∑ aᵢ bᵢ + β c` (`α * D` alone has `n + 2`, `n + 1` and `η`); for complex numbers each part is
  within `((1 + u) ^ (n + 5) - 1) (‖α‖₁ ∑ ‖aᵢ‖₁ ‖bᵢ‖₁ + ‖β‖₁ ‖c‖₁) + 2 (1 + u) ^ (n + 4) ‖α‖₁ n η +
  4 (1 + u) ^ 2 η` (`α D` alone has `n + 4`, `n + 3` and `2 (1 + u) η`);
- one element of real `trsv`, `y = ((b - x₁ * y₁) - x₂ * y₂ - ⋯) / a`, as a row residual (backward
  error): `|b - ∑ xᵢ yᵢ - a y| ≤ ((1 + u) ^ (n + 2) - 1) (|b| + ∑ |xᵢ yᵢ|) +
  (1 + u) ^ (n + 1) n η + |a| η`; with a unit diagonal there is no division, and the computed
  value is within `((1 + u) ^ (n + 1) - 1) (|b| + ∑ |xᵢ yᵢ|) + (1 + u) ^ n n η` of
  `b - ∑ xᵢ yᵢ`. The terms are a list, so this covers both triangles, with or without transpose;
- one element of complex `trsv`, with the textbook product: with a unit diagonal each part is within
  `((1 + u) ^ (n + 2) - 1) (|b| + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁) + 2 (1 + u) ^ (n + 1) n η` of the exact part of
  `b - ∑ xᵢ yᵢ`; otherwise, given a bound `‖a y - z‖₁ ≤ ε ‖z‖₁ + δ` for the division, the row
  residual is
  `‖b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`
  with `C = ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`;
- one element of real `trsm`, which solves `op(A) X = α B` or `X op(A) = α B` as `trsv` does,
  with `α` applied first (`fl(α b) - ∑ xᵢ yᵢ`, then `/ a`) or, for `X Aᵀ = α B`, last
  (`fl(α ((b - ∑ xᵢ yᵢ) / a))`): with `α` first, the row residual is
  `|α b - ∑ xᵢ yᵢ - a y| ≤ ((1 + u) ^ (n + 3) - 1) (|α b| + ∑ |xᵢ yᵢ|) +
  (1 + u) ^ (n + 2) (n + 1) η + |a| η`; with `α` last,
  `|α (b - ∑ xᵢ yᵢ) - a y| ≤ |α| ((1 + u) ^ (n + 3) - 1) (|b| + ∑ |xᵢ yᵢ|) +
  |α| (1 + u) ^ (n + 2) n η + ((1 + u) |α| + 1) |a| η`; unit diagonals have similar bounds;
- one element of complex `trsm`, in the same two forms, with the textbook product: with `α` first,
  `‖α b - ∑ xᵢ yᵢ - a y‖₁ ≤ (1 + ε) (2 ((1 + u) ^ (n + 4) - 1) K + 4 (1 + u) ^ (n + 3) (n + 2) η) +
  ε ((1 + u) ^ 2 K + 4 (1 + u) η) + δ` with `K = ‖α‖₁ ‖b‖₁ + ∑ ‖xᵢ‖₁ ‖yᵢ‖₁`, given the backward
  error `ε`, `δ` of the division as for complex `trsv`; with `α` last, `‖α (b - ∑ xᵢ yᵢ) - a y‖₁` is
  at most `‖α‖₁ ((2 (1 + u) ^ 2 - 1) R + 2 ((1 + u) ^ 2 - 1) C) + 4 (1 + u) ‖a‖₁ η`, where `R` is
  the bound of complex `trsv`; unit diagonals have similar bounds, and gfortran's division (below)
  gives `ε` and `δ`;
- gfortran's complex division, which the reference BLAS uses: in `Float`, libgcc's `__divdc3`
  (Smith's algorithm with scaling), as `ComplexFloat.divGfortran`: if `w` is finite and
  non-zero with parts at most `2 ^ 969` in absolute value and `q = z / w` is finite, then
  `‖w q - z‖₁ ≤ 2 ^ (-45) ‖z‖₁ + 2 ^ (-1068) (1 + ‖w‖₁)`; in `Float32`, libgcc's `__divsc3` (the
  textbook quotient computed in `Float`), as `ComplexFloat32.divGfortran`: if `w` is finite and
  non-zero and `q` is finite, then `‖w q - z‖₁ ≤ 2 ^ (-22) ‖z‖₁ + 2 ^ (-148) ‖w‖₁`. Plugged into the
  bounds above, these give the row residuals of complex `trsv` and `trsm` with a non-unit
  diagonal.
- conversions between `Float32` and `Float` (`Float32.toFloat'` exact, `Float.toFloat32'` with
  relative error `2 ^ (-24)` or absolute error `2 ^ (-150)`). Core's conversions are opaque in
  this toolchain; these are copies of the definitions in core's development branch, which has a
  logical model for them, and `ComplexFloat32.divGfortran` uses them. Until a release of core has
  that model, the `Float32` division results are about these copies, not core's conversions.

`BridgeFloat/Float32.lean`, `BridgeFloat/Scalar32.lean`, `BridgeFloat/ComplexFloat32.lean`,
`BridgeFloat/Sum32.lean`, `BridgeFloat/ComplexSum32.lean`, `BridgeFloat/Axpy32.lean`,
`BridgeFloat/Gemv32.lean`, `BridgeFloat/ComplexGemv32.lean`, `BridgeFloat/Gemm32.lean`,
`BridgeFloat/ComplexGemm32.lean`, `BridgeFloat/Trsv32.lean`, `BridgeFloat/ComplexTrsv32.lean`,
`BridgeFloat/Trsm32.lean` and `BridgeFloat/ComplexTrsm32.lean` are generated from the files of the
same name without `32` by `python3 scripts/generate.py`; edit the `Float` files and rerun the
script.

As for every proof about `Float`, the compiled code is trusted to agree with the model.

## Building

```
lake exe cache get
lake build
```
