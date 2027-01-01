/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/ComplexFloat64/Basic.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Basic
public import BatteriesComplexFloat.ComplexFloat32.Basic
public import BridgeFloat.Real.Complex.Norm
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `ComplexFloat32` and the complex numbers

`ComplexFloat32.toComplex` is the complex value of a finite `ComplexFloat32`. With `u = 2 ^ (-24)`:

* negation and conjugation are exact;
* each part of a sum or difference has relative error at most `u`.

Products, quotients and absolute values are in `BridgeFloat.ComplexFloat32.Mul`,
`BridgeFloat.ComplexFloat32.Div` and `BridgeFloat.ComplexFloat32.Abs`.
-/

public section

namespace ComplexFloat32

open BridgeFloat Float.Model.UnpackedFloat

/-- The complex value of a `ComplexFloat32`: the values of its parts. -/
noncomputable def toComplex (z : ComplexFloat32) : ℂ := ⟨z.re.toReal, z.im.toReal⟩

/-- The norm `|z.re| + |z.im|` of a `ComplexFloat32`, in real numbers: `‖z.toComplex‖₁`. -/
scoped[BridgeFloat] notation (name := norm1ComplexFloat32) "‖" z "‖₁" =>
  |Float32.toReal (ComplexFloat32.re z)| + |Float32.toReal (ComplexFloat32.im z)|

/-- The real part of `z.toComplex` is the value of `z.re`. -/
@[simp] theorem toComplex_re (z : ComplexFloat32) : z.toComplex.re = z.re.toReal := by
  simp [toComplex]

/-- The imaginary part of `z.toComplex` is the value of `z.im`. -/
@[simp] theorem toComplex_im (z : ComplexFloat32) : z.toComplex.im = z.im.toReal := by
  simp [toComplex]

/-- Both parts of a finite complex float are finite. -/
theorem isFinite_iff (z : ComplexFloat32) : z.isFinite = true ↔ z.re.isFinite ∧ z.im.isFinite := by
  simp [ComplexFloat32.isFinite]

/-- Negation is exact. -/
theorem toComplex_neg (z : ComplexFloat32) : (-z).toComplex = -z.toComplex :=
  Complex.ext (Float32.toReal_neg z.re) (Float32.toReal_neg z.im)

/-- Conjugation is exact. -/
theorem toComplex_conj (z : ComplexFloat32) : z.conj.toComplex = (starRingEnd ℂ) z.toComplex :=
  Complex.ext rfl (Float32.toReal_neg z.im)

/-- If `z + w` is finite, so are `z` and `w`, and each part of the sum has relative error at most
`2 ^ (-24)`. -/
theorem abs_add_sub_le (z w : ComplexFloat32) (h : (z + w).isFinite) :
    z.isFinite ∧ w.isFinite ∧
    |(z + w).toComplex.re - (z.toComplex + w.toComplex).re| ≤
      2 ^ (-24 : Int) * |(z.toComplex + w.toComplex).re| ∧
    |(z + w).toComplex.im - (z.toComplex + w.toComplex).im| ≤
      2 ^ (-24 : Int) * |(z.toComplex + w.toComplex).im| := by
  rw [isFinite_iff] at h
  obtain ⟨hr₁, hr₂, hr⟩ := Float32.abs_toReal_add_sub_le z.re w.re h.1
  obtain ⟨hi₁, hi₂, hi⟩ := Float32.abs_toReal_add_sub_le z.im w.im h.2
  exact ⟨(isFinite_iff z).2 ⟨hr₁, hi₁⟩, (isFinite_iff w).2 ⟨hr₂, hi₂⟩, hr, hi⟩

/-- If `z - w` is finite, so are `z` and `w`, and each part of the difference has relative error
at most `2 ^ (-24)`. -/
theorem abs_sub_sub_le (z w : ComplexFloat32) (h : (z - w).isFinite) :
    z.isFinite ∧ w.isFinite ∧
    |(z - w).toComplex.re - (z.toComplex - w.toComplex).re| ≤
      2 ^ (-24 : Int) * |(z.toComplex - w.toComplex).re| ∧
    |(z - w).toComplex.im - (z.toComplex - w.toComplex).im| ≤
      2 ^ (-24 : Int) * |(z.toComplex - w.toComplex).im| := by
  rw [isFinite_iff] at h
  obtain ⟨hr₁, hr₂, hr⟩ := Float32.abs_toReal_sub_sub_le z.re w.re h.1
  obtain ⟨hi₁, hi₂, hi⟩ := Float32.abs_toReal_sub_sub_le z.im w.im h.2
  exact ⟨(isFinite_iff z).2 ⟨hr₁, hi₁⟩, (isFinite_iff w).2 ⟨hr₂, hi₂⟩, hr, hi⟩

end ComplexFloat32
