/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/ComplexFloat64/Abs.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexFloat32.Basic
public import BridgeFloat.Float32.Hypot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex absolute value

Error bound for `ComplexFloat32.abs`, computed by `hypot`: when it is finite, it is within
`2 u |z| + 2 ^ (-149)` of `|z|`, where `u = 2 ^ (-24)`.
-/

public section

namespace ComplexFloat32

open BridgeFloat Float.Model.UnpackedFloat

/-- The absolute value `z.abs` (computed by `hypot`) is within `2 u` of `|z|`, up to the
underflow term `2 ^ (-149)`, whenever it is finite. Here `u = 2 ^ (-24)`. -/
theorem abs_toReal_abs_sub_le (z : ComplexFloat32) (hz : z.isFinite) (h : z.abs.isFinite) :
    |z.abs.toReal - √(Complex.normSq z.toComplex)| ≤
      2 * (2 ^ (-24 : Int) * √(Complex.normSq z.toComplex)) + 2 ^ (-149 : Int) := by
  have hz' := (isFinite_iff z).1 hz
  rw [Complex.normSq_apply, toComplex_re, toComplex_im]
  exact Float32.abs_hypot_sub_le hz'.1 hz'.2 h

end ComplexFloat32
