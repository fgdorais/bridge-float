/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/Float.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Real.DivSqrt
public import BridgeFloat.Real.Compare
public import Batteries.Data.Float.Lemmas.Order
public import BridgeFloat.Real.StandardModel
public import BridgeFloat.Real.Range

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

Some operations are exact: negation and absolute value; multiplication by a power of two `2 ^ k`
when `k ≥ 0` or the result is at least `2 ^ (-126)`, the smallest normal number; and
`fma x y (-(x * y))`, which is the rounding error `x * y - fl(x * y)` when
`x * y = 0` or `|x * y| ≥ 2 ^ (-102)`.

On finite floats, `<`, `≤`, `==`, `maximum` and `minimum` agree with the real values.
-/

public section

namespace Float32

open Float.Model Float.Model.UnpackedFloat BridgeFloat

/-- The real value of a `Float32`: `± m * 2 ^ e` when finite, `0` for infinities and `NaN`. -/
noncomputable def toReal (x : Float32) : ℝ := x.toModel.unpack.toReal

/-- The real value of a `Float32` is that of its unpacked model. -/
theorem toReal_eq_toReal_unpack (x : Float32) : x.toReal = x.toModel.unpack.toReal := by
  simp only [toReal]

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

/-- Negation is exact. -/
theorem toReal_neg (x : Float32) : (-x).toReal = -x.toReal := by
  show (-x.toModel).unpack.toReal = _
  rw [Float32.Model.unpack_neg, UnpackedFloat.toReal_neg]; rfl

/-- Negation keeps finiteness. -/
theorem isFinite_neg (x : Float32) : (-x).isFinite = x.isFinite := by
  show (-x.toModel).unpack.isFinite = _
  rw [Float32.Model.unpack_neg, UnpackedFloat.isFinite_neg]; rfl

/-- The model of `abs x` is the absolute value of the model of `x`. -/
theorem toModel_unpack_abs (x : Float32) : x.abs.toModel.unpack = x.toModel.unpack.abs := by
  show (Float32.Model.pack x.toModel.unpack.abs).unpack = _
  have h1 := Float32.Model.unpack_pack_unpack x.toModel
  have h2 := Float32.Model.unpack_pack_neg_unpack x.toModel
  generalize x.toModel.unpack = u at h1 h2
  cases u with
  | notANumber => exact h1
  | infinity s => cases s with | negative => exact h2 | positive => exact h1
  | zero s => cases s with | negative => exact h2 | positive => exact h1
  | finite s m e hm => cases s with | negative => exact h2 | positive => exact h1

/-- The absolute value is exact. -/
theorem toReal_abs (x : Float32) : x.abs.toReal = |x.toReal| := by
  simp only [toReal, toModel_unpack_abs, UnpackedFloat.toReal_abs]

/-- The absolute value keeps finiteness. -/
theorem isFinite_abs (x : Float32) : x.abs.isFinite = x.isFinite := by
  show x.abs.toModel.unpack.isFinite = x.toModel.unpack.isFinite
  rw [toModel_unpack_abs, UnpackedFloat.isFinite_abs]

/-- If `x * y` is finite, its value is that of the unpacked product. -/
theorem toReal_mul_eq_toReal_mul_unpack {x y : Float32} (h : (x * y).isFinite) :
    (x * y).toReal =
      (UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack).toReal := by
  have hp : (x * y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change (x * y).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨-, -, hc, -⟩ := mul_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (isFinite_of_unpack_pack _ _ h)
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]

/-- A product is exact when its value is representable. -/
theorem toReal_mul_of_representable {x y : Float32} (h : (x * y).isFinite)
    (hr : Representable .binary32 (x.toReal * y.toReal)) :
    (x * y).toReal = x.toReal * y.toReal := by
  have ⟨hx, hy, _⟩ := abs_toReal_mul_sub_le x y h
  rw [toReal_mul_eq_toReal_mul_unpack h]
  exact UnpackedFloat.toReal_mul_of_representable .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy hr

/-- Multiplying by a power of two `2 ^ k` is exact when `k ≥ 0` or the result is at least the
smallest normal number `2 ^ (-126)`. -/
theorem toReal_mul_of_eq_two_zpow {x y : Float32} {k : Int} (h : (x * y).isFinite)
    (hy : y.toReal = 2 ^ k) (hk : 0 ≤ k ∨ 2 ^ (-126 : Int) ≤ |x.toReal * 2 ^ k|) :
    (x * y).toReal = x.toReal * 2 ^ k := by
  have ⟨hx, hy', _⟩ := abs_toReal_mul_sub_le x y h
  rw [toReal_mul_eq_toReal_mul_unpack h]
  rw [← hy]
  refine UnpackedFloat.toReal_mul_of_representable .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy' ?_
  change Representable .binary32 (x.toReal * y.toReal)
  rw [hy]
  exact representable_mul_two_pow .binary32 _ (canonical_toModel_unpack x) k hk

/-- `fma x y (-(x * y))` is the rounding error `x * y - fl(x * y)` of the product, exactly, when
`x * y = 0` or `|x * y| ≥ 2 ^ (-102)`. -/
theorem toReal_fma_neg_mul {x y : Float32} (h : (Float32.fma x y (-(x * y))).isFinite)
    (hxy : x.toReal * y.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |x.toReal * y.toReal|) :
    (Float32.fma x y (-(x * y))).toReal = x.toReal * y.toReal - (x * y).toReal := by
  obtain ⟨hx, hy, hz, -⟩ := abs_toReal_fma_sub_le x y (-(x * y)) h
  have hxy' : (x * y).isFinite := by rwa [isFinite_neg] at hz
  have hp : (Float32.fma x y (-(x * y))).toModel.unpack = UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        (-(x * y)).toModel.unpack)) := toModel_unpack_pack _
  change (Float32.fma x y (-(x * y))).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨-, -, -, hc, -⟩ := fma_error .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (canonical_toModel_unpack _) (isFinite_of_unpack_pack _ _ h)
  have hr : Representable .binary32 (x.toModel.unpack.toReal * y.toModel.unpack.toReal -
      (UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack).toReal) := by
    rcases hxy with h0 | hxy
    · have hm := UnpackedFloat.toReal_mul_of_representable .binary32 _ _
        (canonical_toModel_unpack x) (canonical_toModel_unpack y) hx hy (by
          change Representable .binary32 (x.toReal * y.toReal); rw [h0]
          exact representable_zero _)
      change _ = x.toReal * y.toReal at hm
      change Representable .binary32 (x.toReal * y.toReal - _)
      rw [hm, h0, sub_zero]; exact representable_zero _
    · exact representable_mul_sub_mul .binary32 _ _ (canonical_toModel_unpack x)
        (canonical_toModel_unpack y) hxy
  rw [← toReal_mul_eq_toReal_mul_unpack hxy'] at hr
  have hv : (x * y).toReal = -(-(x * y)).toReal := by rw [toReal_neg, neg_neg]
  rw [hv, sub_neg_eq_add] at hr ⊢
  simp only [toReal, hp, unpack_pack_of_isFinite _ _ hc h]
  exact toReal_fma_of_representable .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy hz hr

/-- The models of finite floats compare like their real values. -/
theorem compare_toModel_unpack {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    x.toModel.unpack.compare y.toModel.unpack = some (compare x.toReal y.toReal) :=
  compare_eq_compare_toReal .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy

/-- On finite floats, `<` is the order of the real values. -/
theorem lt_iff_toReal_lt {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    x < y ↔ x.toReal < y.toReal := by
  show x.toModel.unpack.lt y.toModel.unpack = true ↔ _
  simp only [UnpackedFloat.lt, compare_toModel_unpack hx hy, beq_iff_eq, Option.some.injEq,
    compare_lt_iff_lt]

/-- On finite floats, `≤` is the order of the real values. -/
theorem le_iff_toReal_le {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    x ≤ y ↔ x.toReal ≤ y.toReal := by
  show x.toModel.unpack.le y.toModel.unpack = true ↔ _
  rw [le_eq_decide_toReal_le .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy, decide_eq_true_iff]; rfl

/-- On finite floats, `==` is equality of the real values (so `+0 == -0`). -/
theorem beq_iff_toReal_eq {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    (x == y) = true ↔ x.toReal = y.toReal := by
  show x.toModel.unpack.beq y.toModel.unpack = true ↔ _
  simp only [UnpackedFloat.beq, compare_toModel_unpack hx hy, beq_iff_eq, Option.some.injEq,
    compare_eq_iff_eq]

/-- The value of `0` is `0`. -/
theorem toReal_zero : (0 : Float32).toReal = 0 := by
  show UnpackedFloat.toReal (.zero .positive) = 0
  rfl

/-- `0` is finite. -/
theorem isFinite_zero : (0 : Float32).isFinite = true := by
  show UnpackedFloat.isFinite (.zero .positive) = true
  rfl

/-- A finite float is `== 0` exactly when its value is `0`. -/
theorem beq_zero_iff {x : Float32} (hx : x.isFinite) : (x == 0) = true ↔ x.toReal = 0 := by
  rw [beq_iff_toReal_eq hx isFinite_zero, toReal_zero]

/-- A float is finite exactly when it is neither `NaN` nor infinite. -/
theorem isFinite_iff (x : Float32) : x.isFinite = true ↔ x.isNaN = false ∧ x.isInf = false := by
  show x.toModel.unpack.isFinite = true ↔
    x.toModel.unpack.isNaN = false ∧ x.toModel.unpack.isInf = false
  cases x.toModel.unpack <;>
    simp [UnpackedFloat.isFinite, UnpackedFloat.isNaN, UnpackedFloat.isInf]

/-- On finite floats, `maximum` is the maximum of the real values. -/
theorem toReal_maximum {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    (x.maximum y).toReal = max x.toReal y.toReal := by
  have h : (x.maximum y).toModel.unpack = x.toModel.unpack.maximum y.toModel.unpack := by
    show (Float32.Model.pack (x.toModel.unpack.maximum y.toModel.unpack)).unpack = _
    rcases maximum_eq_or x.toModel.unpack y.toModel.unpack with h | h <;> rw [h]
    · exact Float32.Model.unpack_pack_unpack _
    · exact Float32.Model.unpack_pack_unpack _
  simp only [toReal, h]
  exact UnpackedFloat.toReal_maximum .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy

/-- The maximum of finite floats is finite. -/
theorem isFinite_maximum {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    (x.maximum y).isFinite := by
  change (x.maximum y).toModel.unpack.isFinite
  have h : (x.maximum y).toModel.unpack = x.toModel.unpack.maximum y.toModel.unpack := by
    show (Float32.Model.pack (x.toModel.unpack.maximum y.toModel.unpack)).unpack = _
    rcases maximum_eq_or x.toModel.unpack y.toModel.unpack with h | h <;> rw [h]
    · exact Float32.Model.unpack_pack_unpack _
    · exact Float32.Model.unpack_pack_unpack _
  rw [h]
  rcases maximum_eq_or x.toModel.unpack y.toModel.unpack with h' | h' <;> rw [h']
  · exact hx
  · exact hy

/-- On finite floats, `minimum` is the minimum of the real values. -/
theorem toReal_minimum {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    (x.minimum y).toReal = min x.toReal y.toReal := by
  have h : (x.minimum y).toModel.unpack = x.toModel.unpack.minimum y.toModel.unpack := by
    show (Float32.Model.pack (x.toModel.unpack.minimum y.toModel.unpack)).unpack = _
    rcases minimum_eq_or x.toModel.unpack y.toModel.unpack with h | h <;> rw [h]
    · exact Float32.Model.unpack_pack_unpack _
    · exact Float32.Model.unpack_pack_unpack _
  simp only [toReal, h]
  exact UnpackedFloat.toReal_minimum .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy

/-- Every float is less than `2 ^ 128` in absolute value. -/
theorem abs_toReal_lt (x : Float32) : |x.toReal| < 2 ^ (128 : Int) := by
  rw [toReal_eq_toReal_unpack]
  exact abs_toReal_unpack_lt .binary32 _ (E := 128) (by norm_num)

/-- A non-zero float is at least `2 ^ (-149)`, the smallest subnormal number, in absolute
value. -/
theorem le_abs_toReal (x : Float32) (h : x.toReal ≠ 0) : 2 ^ (-149 : Int) ≤ |x.toReal| := by
  have hm : Format.binary32.minExponent = -149 := by decide
  rw [← hm, toReal_eq_toReal_unpack]
  rw [toReal_eq_toReal_unpack] at h
  exact le_abs_toReal_of_canonical (canonical_toModel_unpack x) h

/-- A product of finite floats that is at most `2 ^ 127` in absolute value does not overflow. -/
theorem isFinite_mul_of_abs_le {x y : Float32} (hx : x.isFinite) (hy : y.isFinite)
    (h : |x.toReal * y.toReal| ≤ 2 ^ (127 : Int)) : (x * y).isFinite := by
  have hp : (x * y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change x.toModel.unpack.isFinite at hx
  change y.toModel.unpack.isFinite at hy
  change (x * y).toModel.unpack.isFinite
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at h
  have hf := isFinite_mul (spec := .binary32) hx hy
  obtain ⟨-, -, hc, herr⟩ := mul_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hf
  rw [hp]
  refine isFinite_unpack_pack_of_lt hc hf (E := 128) (by norm_num) ?_
  have h₁ : |(UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack).toReal| ≤
      |x.toModel.unpack.toReal * y.toModel.unpack.toReal| +
        |(UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          x.toModel.unpack.toReal * y.toModel.unpack.toReal| := by
    have := abs_add_le (x.toModel.unpack.toReal * y.toModel.unpack.toReal)
      ((UnpackedFloat.mul .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          x.toModel.unpack.toReal * y.toModel.unpack.toReal)
    rwa [add_sub_cancel] at this
  have hT : (2 : ℝ) ^ (128 : Int) = 2 * 2 ^ (127 : Int) := by
    rw [show (128 : Int) = 1 + 127 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hT0 : (0 : ℝ) < 2 ^ (127 : Int) := by positivity
  have hu : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hη : (2 : ℝ) ^ (Format.binary32.minExponent - 1) ≤ 2 ^ (127 : Int) / 2 := by
    rw [show (2 : ℝ) ^ (127 : Int) / 2 = 2 ^ (126 : Int) by
      rw [show (127 : Int) = 1 + 126 by norm_num, zpow_add₀ two_ne_zero]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hp0 := abs_nonneg (x.toModel.unpack.toReal * y.toModel.unpack.toReal)
  rw [hT]
  rcases herr with herr | herr
  · have : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) *
        |x.toModel.unpack.toReal * y.toModel.unpack.toReal| ≤ 1 / 2 * 2 ^ (127 : Int) :=
      mul_le_mul hu h hp0 (by norm_num)
    calc _ ≤ _ := h₁
      _ ≤ 2 ^ (127 : Int) + 1 / 2 * 2 ^ (127 : Int) := add_le_add h (herr.trans this)
      _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith
  · calc _ ≤ _ := h₁
      _ ≤ 2 ^ (127 : Int) + 2 ^ (127 : Int) / 2 := add_le_add h (herr.trans hη)
      _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith

/-- A sum of finite floats that is at most `2 ^ 127` in absolute value does not overflow. -/
theorem isFinite_add_of_abs_le {x y : Float32} (hx : x.isFinite) (hy : y.isFinite)
    (h : |x.toReal + y.toReal| ≤ 2 ^ (127 : Int)) : (x + y).isFinite := by
  have hp : (x + y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.add .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change x.toModel.unpack.isFinite at hx
  change y.toModel.unpack.isFinite at hy
  change (x + y).toModel.unpack.isFinite
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at h
  have hf := isFinite_add (spec := .binary32) hx hy
  obtain ⟨-, -, hc, herr⟩ := add_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hf
  rw [hp]
  refine isFinite_unpack_pack_of_lt hc hf (E := 128) (by norm_num) ?_
  have h₁ : |(UnpackedFloat.add .binary32 x.toModel.unpack y.toModel.unpack).toReal| ≤
      |x.toModel.unpack.toReal + y.toModel.unpack.toReal| +
        |(UnpackedFloat.add .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          (x.toModel.unpack.toReal + y.toModel.unpack.toReal)| := by
    have := abs_add_le (x.toModel.unpack.toReal + y.toModel.unpack.toReal)
      ((UnpackedFloat.add .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          (x.toModel.unpack.toReal + y.toModel.unpack.toReal))
    rwa [add_sub_cancel] at this
  have hT : (2 : ℝ) ^ (128 : Int) = 2 * 2 ^ (127 : Int) := by
    rw [show (128 : Int) = 1 + 127 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hT0 : (0 : ℝ) < 2 ^ (127 : Int) := by positivity
  have hu : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hp0 := abs_nonneg (x.toModel.unpack.toReal + y.toModel.unpack.toReal)
  rw [hT]
  have : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) *
      |x.toModel.unpack.toReal + y.toModel.unpack.toReal| ≤ 1 / 2 * 2 ^ (127 : Int) :=
    mul_le_mul hu h hp0 (by norm_num)
  calc _ ≤ _ := h₁
    _ ≤ 2 ^ (127 : Int) + 1 / 2 * 2 ^ (127 : Int) := add_le_add h (herr.trans this)
    _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith

/-- A difference of finite floats that is at most `2 ^ 127` in absolute value does not overflow. -/
theorem isFinite_sub_of_abs_le {x y : Float32} (hx : x.isFinite) (hy : y.isFinite)
    (h : |x.toReal - y.toReal| ≤ 2 ^ (127 : Int)) : (x - y).isFinite := by
  have hp : (x - y).toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.sub .binary32 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change x.toModel.unpack.isFinite at hx
  change y.toModel.unpack.isFinite at hy
  change (x - y).toModel.unpack.isFinite
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at h
  have hf := isFinite_sub (spec := .binary32) hx hy
  obtain ⟨-, -, hc, herr⟩ := sub_error .binary32 _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hf
  rw [hp]
  refine isFinite_unpack_pack_of_lt hc hf (E := 128) (by norm_num) ?_
  have h₁ : |(UnpackedFloat.sub .binary32 x.toModel.unpack y.toModel.unpack).toReal| ≤
      |x.toModel.unpack.toReal - y.toModel.unpack.toReal| +
        |(UnpackedFloat.sub .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          (x.toModel.unpack.toReal - y.toModel.unpack.toReal)| := by
    have := abs_add_le (x.toModel.unpack.toReal - y.toModel.unpack.toReal)
      ((UnpackedFloat.sub .binary32 x.toModel.unpack y.toModel.unpack).toReal -
          (x.toModel.unpack.toReal - y.toModel.unpack.toReal))
    rwa [add_sub_cancel] at this
  have hT : (2 : ℝ) ^ (128 : Int) = 2 * 2 ^ (127 : Int) := by
    rw [show (128 : Int) = 1 + 127 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hT0 : (0 : ℝ) < 2 ^ (127 : Int) := by positivity
  have hu : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hp0 := abs_nonneg (x.toModel.unpack.toReal - y.toModel.unpack.toReal)
  rw [hT]
  have : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) *
      |x.toModel.unpack.toReal - y.toModel.unpack.toReal| ≤ 1 / 2 * 2 ^ (127 : Int) :=
    mul_le_mul hu h hp0 (by norm_num)
  calc _ ≤ _ := h₁
    _ ≤ 2 ^ (127 : Int) + 1 / 2 * 2 ^ (127 : Int) := add_le_add h (herr.trans this)
    _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith

/-- An `fma` of finite floats whose exact value is at most `2 ^ 127` in absolute value does not
overflow. -/
theorem isFinite_fma_of_abs_le {x y z : Float32} (hx : x.isFinite) (hy : y.isFinite)
    (hz : z.isFinite) (h : |x.toReal * y.toReal + z.toReal| ≤ 2 ^ (127 : Int)) :
    (Float32.fma x y z).isFinite := by
  have hp : (Float32.fma x y z).toModel.unpack = UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack)) := toModel_unpack_pack _
  change x.toModel.unpack.isFinite at hx
  change y.toModel.unpack.isFinite at hy
  change z.toModel.unpack.isFinite at hz
  change (Float32.fma x y z).toModel.unpack.isFinite
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at h
  have hf := isFinite_fma (spec := .binary32) hx hy hz
  obtain ⟨-, -, -, hc, herr⟩ := fma_error .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (canonical_toModel_unpack z) hf
  rw [hp]
  refine isFinite_unpack_pack_of_lt hc hf (E := 128) (by norm_num) ?_
  have h₁ : |(UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack).toReal| ≤
      |(x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal)| +
        |(UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack).toReal -
          (x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal)| := by
    have := abs_add_le
      (x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal)
      ((UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack).toReal -
          (x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal))
    rwa [add_sub_cancel] at this
  have hT : (2 : ℝ) ^ (128 : Int) = 2 * 2 ^ (127 : Int) := by
    rw [show (128 : Int) = 1 + 127 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hT0 : (0 : ℝ) < 2 ^ (127 : Int) := by positivity
  have hu : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hη : (2 : ℝ) ^ (Format.binary32.minExponent - 1) ≤ 2 ^ (127 : Int) / 2 := by
    rw [show (2 : ℝ) ^ (127 : Int) / 2 = 2 ^ (126 : Int) by
      rw [show (127 : Int) = 1 + 126 by norm_num, zpow_add₀ two_ne_zero]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hp0 := abs_nonneg
    (x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal)
  rw [hT]
  rcases herr with herr | herr
  · have : (2 : ℝ) ^ (-(Format.binary32.mantissaBits : Int)) *
        |(x.toModel.unpack.toReal * y.toModel.unpack.toReal + z.toModel.unpack.toReal)| ≤
          1 / 2 * 2 ^ (127 : Int) :=
      mul_le_mul hu h hp0 (by norm_num)
    calc _ ≤ _ := h₁
      _ ≤ 2 ^ (127 : Int) + 1 / 2 * 2 ^ (127 : Int) := add_le_add h (herr.trans this)
      _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith
  · calc _ ≤ _ := h₁
      _ ≤ 2 ^ (127 : Int) + 2 ^ (127 : Int) / 2 := add_le_add h (herr.trans hη)
      _ < _ := by generalize (2 : ℝ) ^ (127 : Int) = T at hT0 ⊢; linarith

/-- An `fma` is exact when its exact value is representable. -/
theorem toReal_fma_of_representable {x y z : Float32} (h : (Float32.fma x y z).isFinite)
    (hr : Representable .binary32 (x.toReal * y.toReal + z.toReal)) :
    (Float32.fma x y z).toReal = x.toReal * y.toReal + z.toReal := by
  obtain ⟨hx, hy, hz, -⟩ := abs_toReal_fma_sub_le x y z h
  have hp : (Float32.fma x y z).toModel.unpack = UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.fma .binary32 x.toModel.unpack y.toModel.unpack
        z.toModel.unpack)) := toModel_unpack_pack _
  change (Float32.fma x y z).toModel.unpack.isFinite at h
  rw [hp] at h
  obtain ⟨-, -, -, hc, -⟩ := fma_error .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) (canonical_toModel_unpack _) (isFinite_of_unpack_pack _ _ h)
  rw [toReal_eq_toReal_unpack, hp, unpack_pack_of_isFinite _ _ hc h]
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at hr ⊢
  exact UnpackedFloat.toReal_fma_of_representable .binary32 _ _ _ (canonical_toModel_unpack x)
    (canonical_toModel_unpack y) hx hy hz hr

/-- The rounding error of a product is representable when the product is zero or at least
`2 ^ (-102)`. -/
theorem representable_mul_sub_mul {x y : Float32} (hxy' : (x * y).isFinite)
    (hxy : x.toReal * y.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |x.toReal * y.toReal|) :
    Representable .binary32 (x.toReal * y.toReal - (x * y).toReal) := by
  have ⟨hx, hy, _⟩ := abs_toReal_mul_sub_le x y hxy'
  rw [toReal_mul_eq_toReal_mul_unpack hxy']
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at hxy ⊢
  rcases hxy with h0 | hxy
  · have hm := UnpackedFloat.toReal_mul_of_representable .binary32 _ _
      (canonical_toModel_unpack x) (canonical_toModel_unpack y) hx hy (by
        rw [h0]; exact representable_zero _)
    rw [hm, h0, sub_zero]; exact representable_zero _
  · exact UnpackedFloat.representable_mul_sub_mul .binary32 _ _ (canonical_toModel_unpack x)
      (canonical_toModel_unpack y) hxy

/-- `fma (-x) y (x * y)` is `fl(x * y) - x * y`, exactly, when `x * y = 0` or
`|x * y| ≥ 2 ^ (-102)`. -/
theorem toReal_fma_neg_left_mul {x y : Float32} (h : (Float32.fma (-x) y (x * y)).isFinite)
    (hxy : x.toReal * y.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |x.toReal * y.toReal|) :
    (Float32.fma (-x) y (x * y)).toReal = (x * y).toReal - x.toReal * y.toReal := by
  have hxy' := (abs_toReal_fma_sub_le _ _ _ h).2.2.1
  have hr := (representable_mul_sub_mul hxy' hxy).neg
  rw [toReal_fma_of_representable h (by rw [toReal_neg]; convert hr using 1; ring), toReal_neg]
  ring

/-- `fma (-x) y (x * y)` is `fl(x * y) - x * y` up to `3 * 2 ^ (-150)`, and exactly when
`x * y = 0` or `|x * y| ≥ 2 ^ (-102)`. -/
theorem abs_toReal_fma_neg_left_mul_sub_le {x y : Float32}
    (h : (Float32.fma (-x) y (x * y)).isFinite) :
    |(Float32.fma (-x) y (x * y)).toReal - ((x * y).toReal - x.toReal * y.toReal)| ≤
      3 * 2 ^ (-150 : Int) := by
  have ht : (0 : ℝ) < 2 ^ (-150 : Int) := by positivity
  by_cases hxy : x.toReal * y.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |x.toReal * y.toReal|
  · rw [toReal_fma_neg_left_mul h hxy, sub_self, abs_zero]; positivity
  have hs : |x.toReal * y.toReal| < 2 ^ (-102 : Int) := lt_of_not_ge (not_or.1 hxy).2
  obtain ⟨-, -, hm, hf⟩ := abs_toReal_fma_sub_le _ _ _ h
  have hw := (abs_toReal_mul_sub_le x y hm).2.2
  rw [toReal_neg, neg_mul, neg_add_eq_sub] at hf
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hc : (2 : ℝ) ^ (-24 : Int) * 2 ^ (-102 : Int) = 2 ^ (24 : Int) * 2 ^ (-150 : Int) := by
    rw [two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]; norm_num
  have hw' : |(x * y).toReal - x.toReal * y.toReal| ≤
      2 ^ (24 : Int) * 2 ^ (-150 : Int) + 2 ^ (-150 : Int) := by
    rw [← hc]
    have h0 : (0 : ℝ) ≤ 2 ^ (-24 : Int) * 2 ^ (-102 : Int) := by positivity
    rcases hw with hw | hw
    · have := mul_le_mul_of_nonneg_left hs.le hu; linarith
    · linarith
  have hu1 : (2 : ℝ) ^ (-24 : Int) * (2 ^ (24 : Int) * 2 ^ (-150 : Int) + 2 ^ (-150 : Int)) =
      2 ^ (-150 : Int) + 2 ^ (-24 : Int) * 2 ^ (-150 : Int) := by
    rw [mul_add, ← mul_assoc, two_zpow_mul_two_zpow]; norm_num
  have hu2 : (2 : ℝ) ^ (-24 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (-150 : Int) = t at ht hw' hf hu1 ⊢
  generalize ((x * y).toReal - x.toReal * y.toReal) = v at hw' hf ⊢
  rcases hf with hf | hf
  · have := mul_le_mul_of_nonneg_left hw' hu
    have : (2 : ℝ) ^ (-24 : Int) * t ≤ t := mul_le_of_le_one_left ht.le hu2
    linarith
  · linarith

/-- A float of absolute value at most `2 ^ (-150)` is zero. -/
theorem toReal_eq_zero_of_abs_le {x : Float32} (h : |x.toReal| ≤ 2 ^ (-150 : Int)) :
    x.toReal = 0 := by
  by_contra h0
  have := le_abs_toReal x h0
  have : (2 : ℝ) ^ (-150 : Int) < 2 ^ (-149 : Int) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  linarith

/-- Zero divided by a finite non-zero float is zero. -/
theorem toReal_div_of_toReal_eq_zero {x y : Float32} (h : (x / y).isFinite) (hy : y.isFinite)
    (hx : x.toReal = 0) : (x / y).toReal = 0 := by
  obtain ⟨-, -, h'⟩ := abs_toReal_div_sub_le x y h hy
  rw [hx, zero_div, sub_zero, abs_zero, mul_zero] at h'
  rcases h' with h' | h'
  · exact abs_nonpos_iff.1 h'
  · exact toReal_eq_zero_of_abs_le h'

end Float32
