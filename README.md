# bridge-float

Relates Lean core's `Float` and `Float32` to Mathlib's real numbers.

Lean core defines `Float` in Lean's logic by a model of IEEE 754 binary64
(`Float.Model`), and `Float32` by a model of binary32. Core states no theorems about these
models. This library proves, from the models themselves:

- `toReal`, the real value of a finite float;
- that a non-finite operand gives a non-finite result for `+`, `-` and `*`;
- the standard model of floating-point arithmetic: for a finite result,
  `fl(a ∘ b) = (a ∘ b) (1 + δ) + ε` with `|δ| ≤ u`, `|ε| ≤ η` and `δ ε = 0`.

As for every proof about `Float`, the compiled code is trusted to agree with the model.

## Building

```
lake exe cache get
lake build
```
