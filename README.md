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
- for `ComplexFloat` and `ComplexFloat32` from
  [batteries-complex-float](https://github.com/fgdorais/batteries-complex-float): `toComplex`,
  exact negation and conjugation, and error bounds for each part of `+`, `-` and `*`.

`BridgeFloat/Float.lean`, `BridgeFloat/Float32.lean`, `BridgeFloat/ComplexFloat.lean` and
`BridgeFloat/ComplexFloat32.lean` are generated from the templates in `scripts/` by
`python3 scripts/generate.py`; edit the templates, not the generated files.

As for every proof about `Float`, the compiled code is trusted to agree with the model.

## Building

```
lake exe cache get
lake build
```
