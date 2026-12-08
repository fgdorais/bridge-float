/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.DivSqrt
public import BridgeFloat.Real.Fma
public import BridgeFloat.Real.StandardModel

/-!
# `Float32` and the reals

`Float32.toReal` is the real value of a finite `Float32`. Core defines `Float32` arithmetic by its
logical model of IEEE 754 binary32, which rounds to nearest, ties to even. For `+`, `-`, `*`, `/`,
`sqrt` and `fma`:

* if the result is finite, so are the operands (for `/`, given a finite divisor; infinities and
  `NaN` are absorbing otherwise), a divisor is non-zero and the operand of `sqrt` is non-negative;
* the result is the exact one with relative error at most `u = 2 ^ (-24)`;
* except for `+` and `-`, a tiny result may instead have absolute error at most
  `η = 2 ^ (-150)`, half the smallest subnormal. Sums and differences of floats are exact when
  tiny.

The `_eq` forms state this as the standard model `fl(x ∘ y) = (x ∘ y) * (1 + δ) + ε`.
-/

public section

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

/-- If `x / y` is finite and `y` is finite, then `x` is finite, `y` is non-zero, and the quotient
has relative error at most `2 ^ (-24)` or absolute error at most `2 ^ (-150)`. -/
theorem abs_toReal_div_sub_le (x y : Float32) (h : (x / y).isFinite) (hy : y.isFinite) :
    x.isFinite ∧ y.toReal ≠ 0 ∧
    (|(x / y).toReal - x.toReal / y.toReal| ≤ 2 ^ (-24 : Int) * |x.toReal / y.toReal| ∨
      |(x / y).toReal - x.toReal / y.toReal| ≤ 2 ^ (-150 : Int)) := by
  have hp : (x / y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.div .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change (x / y).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hy0⟩ := isFinite_of_isFinite_div _ _ _ (isFinite_of_unpack_pack _ _ h) hy
  obtain ⟨-, hc, herr⟩ := div_error .binary32 _ _ (canonical_toModel_unpack x) hx hy hy0
  refine ⟨hx, hy0, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact herr

/-- If `sqrt x` is finite, then `x` is finite and non-negative, and the square root has relative
error at most `2 ^ (-24)` or absolute error at most `2 ^ (-150)`. -/
theorem abs_toReal_sqrt_sub_le (x : Float32) (h : x.sqrt.isFinite) :
    x.isFinite ∧ 0 ≤ x.toReal ∧
    (|x.sqrt.toReal - Real.sqrt x.toReal| ≤ 2 ^ (-24 : Int) * Real.sqrt x.toReal ∨
      |x.sqrt.toReal - Real.sqrt x.toReal| ≤ 2 ^ (-150 : Int)) := by
  have hp : x.sqrt.toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.sqrt .binary32 x.toModel.unpack)) := toModel_unpack_pack _
  change x.sqrt.toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hx0⟩ := isFinite_of_isFinite_sqrt _ _ (isFinite_of_unpack_pack _ _ h)
  obtain ⟨-, hc, herr⟩ := sqrt_error .binary32 _ hx hx0
  refine ⟨hx, hx0, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at herr
  exact herr

/-- If `fma x y z` is finite, so are `x`, `y` and `z`, and the result is `x * y + z` rounded once:
relative error at most `2 ^ (-24)` or absolute error at most `2 ^ (-150)`. -/
theorem abs_toReal_fma_sub_le (x y z : Float32) (h : (Float32.fma x y z).isFinite) :
    x.isFinite ∧ y.isFinite ∧ z.isFinite ∧
    (|(Float32.fma x y z).toReal - (x.toReal * y.toReal + z.toReal)| ≤
        2 ^ (-24 : Int) * |x.toReal * y.toReal + z.toReal| ∨
      |(Float32.fma x y z).toReal - (x.toReal * y.toReal + z.toReal)| ≤ 2 ^ (-150 : Int)) := by
  have hp : (Float32.fma x y z).toModel.unpack = UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack)) := toModel_unpack_pack _
  change (Float32.fma x y z).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨hx, hy, hz, hc, herr⟩ := fma_error .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (canonical_toModel_unpack z) (isFinite_of_unpack_pack _ _ h)
  refine ⟨hx, hy, hz, ?_⟩
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact herr

/-- The standard model for `/`: `fl(x / y) = x / y * (1 + δ) + ε` with `|δ| ≤ 2 ^ (-24)`,
`|ε| ≤ 2 ^ (-150)` and `δ * ε = 0`. -/
theorem toReal_div_eq {x y : Float32} (h : (x / y).isFinite) (hy : y.isFinite) :
    ∃ δ ε : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ |ε| ≤ 2 ^ (-150 : Int) ∧ δ * ε = 0 ∧
      (x / y).toReal = x.toReal / y.toReal * (1 + δ) + ε :=
  exists_delta_epsilon (by positivity) (by positivity) (abs_toReal_div_sub_le x y h hy).2.2

/-- The standard model for `sqrt`: `fl(√x) = √x * (1 + δ) + ε` with `|δ| ≤ 2 ^ (-24)`,
`|ε| ≤ 2 ^ (-150)` and `δ * ε = 0`. -/
theorem toReal_sqrt_eq {x : Float32} (h : x.sqrt.isFinite) :
    ∃ δ ε : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ |ε| ≤ 2 ^ (-150 : Int) ∧ δ * ε = 0 ∧
      x.sqrt.toReal = Real.sqrt x.toReal * (1 + δ) + ε := by
  refine exists_delta_epsilon (by positivity) (by positivity) ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg x.toReal)]
  exact (abs_toReal_sqrt_sub_le x h).2.2

/-- The standard model for `fma`: `fl(x * y + z) = (x * y + z) * (1 + δ) + ε` with
`|δ| ≤ 2 ^ (-24)`, `|ε| ≤ 2 ^ (-150)` and `δ * ε = 0`. -/
theorem toReal_fma_eq {x y z : Float32} (h : (Float32.fma x y z).isFinite) :
    ∃ δ ε : ℝ, |δ| ≤ 2 ^ (-24 : Int) ∧ |ε| ≤ 2 ^ (-150 : Int) ∧ δ * ε = 0 ∧
      (Float32.fma x y z).toReal = (x.toReal * y.toReal + z.toReal) * (1 + δ) + ε :=
  exists_delta_epsilon (by positivity) (by positivity) (abs_toReal_fma_sub_le x y z h).2.2.2

end Float32
