/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Ops
public import BridgeFloat.Real.StandardModel

/-!
# `Float32` and the reals

`Float32.toReal` is the real value of a finite `Float32`. Core defines `Float32` arithmetic by its
logical model of IEEE 754 binary32, which rounds to nearest, ties to even. For `+`, `-` and `*`:

* if the result is finite, so are both operands;
* the result is the exact one with relative error at most `u = 2 ^ (-24)`;
* for `*` only, a tiny product may instead have absolute error at most `η = 2 ^ (-150)`, half the
  smallest subnormal. Sums and differences of floats are exact when tiny.

The `_eq` forms state this as the standard model `fl(x ∘ y) = (x ∘ y) * (1 + δ) + ε`.
-/

@[expose] public section

namespace Float32

open Float.Model Float.Model.UnpackedFloat BridgeFloat

/-- The real value of a `Float32`: `± m * 2 ^ e` when finite, `0` for infinities and `NaN`. -/
noncomputable def toReal (x : Float32) : ℝ := x.toModel.unpack.toReal

/-- The unpacked model of a `Float32` is in canonical form. -/
theorem canonical_toModel_unpack (x : Float32) : Canonical .binary32 x.toModel.unpack :=
  UnpackedFloat.canonical_unpack _ _

/-- Unpacking a packed model is `UnpackedFloat.unpack` of `UnpackedFloat.pack`. -/
theorem toModel_unpack_pack (f : UnpackedFloat) :
    (Float32.Model.pack f).unpack =
      UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 f) := by
  simp [Float32.Model.pack, Float32.Model.unpack]

/-- If `x + y` is finite, so are `x` and `y`, and the sum has relative error at most `2 ^ (-24)`. -/
theorem abs_toReal_add_sub_le (x y : Float32) (h : (x + y).isFinite) :
    x.isFinite ∧ y.isFinite ∧
    |(x + y).toReal - (x.toReal + y.toReal)| ≤ 2 ^ (-24 : Int) * |x.toReal + y.toReal| := by
  have hp : (x + y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.add .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change (x + y).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hy, hc, herr⟩ := add_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (isFinite_of_unpack_pack _ _ h)
  refine ⟨hx, hy, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact herr

/-- If `x - y` is finite, so are `x` and `y`, and the difference has relative error at most
`2 ^ (-24)`. -/
theorem abs_toReal_sub_sub_le (x y : Float32) (h : (x - y).isFinite) :
    x.isFinite ∧ y.isFinite ∧
    |(x - y).toReal - (x.toReal - y.toReal)| ≤ 2 ^ (-24 : Int) * |x.toReal - y.toReal| := by
  have hp : (x - y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.sub .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change (x - y).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hy, hc, herr⟩ := sub_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (isFinite_of_unpack_pack _ _ h)
  refine ⟨hx, hy, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact herr

/-- If `x * y` is finite, so are `x` and `y`, and the product has relative error at most
`2 ^ (-24)` or absolute error at most `2 ^ (-150)`. -/
theorem abs_toReal_mul_sub_le (x y : Float32) (h : (x * y).isFinite) :
    x.isFinite ∧ y.isFinite ∧
    (|(x * y).toReal - x.toReal * y.toReal| ≤ 2 ^ (-24 : Int) * |x.toReal * y.toReal| ∨
      |(x * y).toReal - x.toReal * y.toReal| ≤ 2 ^ (-150 : Int)) := by
  have hp : (x * y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change (x * y).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hy, hc, herr⟩ := mul_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (isFinite_of_unpack_pack _ _ h)
  refine ⟨hx, hy, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact herr

/-- A non-finite operand gives a non-finite sum. -/
theorem isFinite_of_isFinite_add {x y : Float32} (h : (x + y).isFinite) :
    x.isFinite ∧ y.isFinite :=
  ⟨(abs_toReal_add_sub_le x y h).1, (abs_toReal_add_sub_le x y h).2.1⟩

/-- A non-finite operand gives a non-finite difference. -/
theorem isFinite_of_isFinite_sub {x y : Float32} (h : (x - y).isFinite) :
    x.isFinite ∧ y.isFinite :=
  ⟨(abs_toReal_sub_sub_le x y h).1, (abs_toReal_sub_sub_le x y h).2.1⟩

/-- A non-finite operand gives a non-finite product. -/
theorem isFinite_of_isFinite_mul {x y : Float32} (h : (x * y).isFinite) :
    x.isFinite ∧ y.isFinite :=
  ⟨(abs_toReal_mul_sub_le x y h).1, (abs_toReal_mul_sub_le x y h).2.1⟩

/-- The standard model for `+`: `fl(x + y) = (x + y) * (1 + δ)` with `|δ| ≤ 2 ^ (-24)`. -/
theorem toReal_add_eq {x y : Float32} (h : (x + y).isFinite) :
    ∃ δ : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ (x + y).toReal = (x.toReal + y.toReal) * (1 + δ) :=
  exists_delta_of_abs_sub_le (by positivity) (abs_toReal_add_sub_le x y h).2.2

/-- The standard model for `-`: `fl(x - y) = (x - y) * (1 + δ)` with `|δ| ≤ 2 ^ (-24)`. -/
theorem toReal_sub_eq {x y : Float32} (h : (x - y).isFinite) :
    ∃ δ : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ (x - y).toReal = (x.toReal - y.toReal) * (1 + δ) :=
  exists_delta_of_abs_sub_le (by positivity) (abs_toReal_sub_sub_le x y h).2.2

/-- The standard model for `*`: `fl(x * y) = x * y * (1 + δ) + ε` with `|δ| ≤ 2 ^ (-24)`,
`|ε| ≤ 2 ^ (-150)` and `δ * ε = 0`. -/
theorem toReal_mul_eq {x y : Float32} (h : (x * y).isFinite) :
    ∃ δ ε : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ |ε| ≤ 2 ^ (-150 : Int) ∧ δ * ε = 0 ∧
      (x * y).toReal = x.toReal * y.toReal * (1 + δ) + ε :=
  exists_delta_epsilon (by positivity) (by positivity) (abs_toReal_mul_sub_le x y h).2.2

end Float32
