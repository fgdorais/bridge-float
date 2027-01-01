/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/Float64/Axpy.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Basic
public import BridgeFloat.Real.BLAS.Axpy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# axpy

Error bound for one element of `axpy`: with `u = 2 ^ (-24)` and `η = 2 ^ (-150)`, if
`a * x + y` is finite, it is within `((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`.
No overflow hypotheses are needed: a finite result has finite intermediate values.

See `BridgeFloat.ComplexFloat32.Axpy` for complex `axpy`.
-/

public section

namespace Float32

open BridgeFloat

/-- One element of `axpy`: if `a * x + y` is finite, it is within
`((1 + u) ^ 2 - 1) (|a x| + |y|) + (1 + u) η` of `a x + y`, where `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_toReal_mul_add_sub_le (a x y : Float32) (h : (a * x + y).isFinite) :
    |(a * x + y).toReal - (a.toReal * x.toReal + y.toReal)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|a.toReal * x.toReal| + |y.toReal|) +
        (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨hp, -, hf⟩ := abs_toReal_add_sub_le _ _ h
  exact abs_mul_add_step (by positivity) (abs_toReal_mul_sub_le_add a x hp) hf

end Float32

