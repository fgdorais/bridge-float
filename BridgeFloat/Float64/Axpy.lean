/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Float64.Basic
public import BridgeFloat.Real.BLAS.Axpy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# axpy

Error bound for one element of `axpy`: with `u = 2 ^ (-53)` and `η = 2 ^ (-1075)`, if
`a * x + y` is finite, it is within `((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`.
No overflow hypotheses are needed: a finite result has finite intermediate values.

See `BridgeFloat.ComplexFloat64.Axpy` for complex `axpy`.
-/

public section

namespace Float

open BridgeFloat

/-- One element of `axpy`: if `a * x + y` is finite, it is within
`((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`, where `u = 2 ^ (-53)` and
`η = 2 ^ (-1075)`. -/
theorem abs_toReal_mul_add_sub_le (a x y : Float) (h : (a * x + y).isFinite) :
    |(a * x + y).toReal - (a.toReal * x.toReal + y.toReal)| ≤
      ((1 + 2 ^ (-53 : Int)) ^ 2 - 1) * (|a.toReal * x.toReal| + |y.toReal|) +
        (1 + 2 ^ (-53 : Int)) * 2 ^ (-1075 : Int) := by
  obtain ⟨hp, -, hf⟩ := abs_toReal_add_sub_le _ _ h
  exact abs_mul_add_step (by positivity) (abs_toReal_mul_sub_le_add a x hp) hf

end Float

