/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Float64.Basic
public import BridgeFloat.Float32.Basic

/-!
# Conversions between `Float32` and `Float`

Core's `Float32.toFloat` and `Float.toFloat32` are opaque in this toolchain, so nothing can be
proved about them. Core's development branch defines them by its logical model, rounding the
unpacked float to the target format. `Float32.toFloat'` and `Float.toFloat32'` are copies of those
definitions, to be replaced by core's once a release has them:

* `Float32.toFloat'` is exact;
* `Float.toFloat32'` has relative error at most `2 ^ (-24)` or absolute error at most
  `2 ^ (-150)`, and a finite result comes from a finite float.
-/

public section

open Float.Model Float.Model.UnpackedFloat

namespace BridgeFloat

/-- Rounds an unpacked float to the format `spec`, keeping zeros, infinities and `NaN`. This is
`UnpackedFloat.convert` of core's development branch. -/
@[expose] def convertUnpacked (spec : Format) : UnpackedFloat → UnpackedFloat
  | .notANumber => .notANumber
  | .infinity s => .infinity s
  | .zero s => .zero s
  | .finite s m e _ => round spec s m e

end BridgeFloat

/-- Converts a `Float32` to a `Float`, exactly. This is the definition of `Float32.toFloat` in
core's development branch, where it has a logical model. -/
@[expose] def Float32.toFloat' (x : Float32) : Float :=
  .ofModel (Float.Model.pack (BridgeFloat.convertUnpacked .binary64 x.toModel.unpack))

/-- Converts a `Float` to a `Float32`, rounding to nearest with ties to even. This is the
definition of `Float.toFloat32` in core's development branch, where it has a logical model. -/
@[expose] def Float.toFloat32' (x : Float) : Float32 :=
  .ofModel (Float32.Model.pack (BridgeFloat.convertUnpacked .binary32 x.toModel.unpack))

namespace Float32

/-- If `x.toFloat'` is finite, so is `x`, and the conversion is exact. -/
theorem toReal_toFloat' {x : Float32} (h : x.toFloat'.isFinite) :
    x.isFinite ∧ x.toFloat'.toReal = x.toReal := by
  have hp : x.toFloat'.toModel.unpack = UnpackedFloat.unpack .binary64 (UnpackedFloat.pack
      .binary64 (BridgeFloat.convertUnpacked .binary64 x.toModel.unpack)) :=
    Float.toModel_unpack_pack _
  change x.toFloat'.toModel.unpack.isFinite at h
  rw [Float.toReal_eq_toReal_unpack, toReal_eq_toReal_unpack]
  change x.toModel.unpack.isFinite ∧ x.toFloat'.toModel.unpack.toReal = x.toModel.unpack.toReal
  rw [hp] at h ⊢
  have hc := canonical_toModel_unpack x
  generalize x.toModel.unpack = u at h hc ⊢
  cases u with
  | notANumber =>
    simp [BridgeFloat.convertUnpacked, unpack_pack_notANumber, UnpackedFloat.isFinite] at h
  | infinity s =>
    simp [BridgeFloat.convertUnpacked, unpack_pack_infinity, UnpackedFloat.isFinite] at h
  | zero s => exact ⟨rfl, by simp [BridgeFloat.convertUnpacked, unpack_pack_zero]⟩
  | finite s m e hm =>
    refine ⟨rfl, ?_⟩
    simp only [BridgeFloat.convertUnpacked] at h ⊢
    obtain ⟨hc', -, -⟩ := round_error .binary64 s m e hm
    rw [unpack_pack_of_isFinite _ _ hc' h, toReal_finite]
    refine toReal_round_of_representable .binary64 s m e hm ⟨m, e, ?_, ?_, by push_cast; rfl⟩
    · have := mantissa_lt_of_canonical hc
      simp only [Int.natAbs_natCast]
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by decide))
    · have := minExponent_le_of_canonical hc
      exact le_trans (by decide) this

/-- The conversion of a finite `Float32` to `Float` is finite. -/
theorem isFinite_toFloat' {x : Float32} (hx : x.isFinite) : x.toFloat'.isFinite := by
  have hp : x.toFloat'.toModel.unpack = UnpackedFloat.unpack .binary64 (UnpackedFloat.pack
      .binary64 (BridgeFloat.convertUnpacked .binary64 x.toModel.unpack)) :=
    Float.toModel_unpack_pack _
  have hlt := abs_toReal_lt x
  rw [toReal_eq_toReal_unpack] at hlt
  change x.toModel.unpack.isFinite at hx
  change x.toFloat'.toModel.unpack.isFinite
  rw [hp]
  have hc := canonical_toModel_unpack x
  generalize x.toModel.unpack = u at hx hc hlt ⊢
  cases u with
  | notANumber => simp [UnpackedFloat.isFinite] at hx
  | infinity s => simp [UnpackedFloat.isFinite] at hx
  | zero s => simp [BridgeFloat.convertUnpacked, unpack_pack_zero, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [BridgeFloat.convertUnpacked]
    obtain ⟨hc', hf, -⟩ := round_error .binary64 s m e hm
    refine isFinite_unpack_pack_of_lt hc' hf (E := 1024) (by decide) ?_
    rw [toReal_round_of_representable .binary64 s m e hm ⟨m, e, ?_, ?_, by push_cast; rfl⟩]
    · rw [toReal_finite] at hlt
      exact hlt.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · have := mantissa_lt_of_canonical hc
      simp only [Int.natAbs_natCast]
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by decide))
    · have := minExponent_le_of_canonical hc
      exact le_trans (by decide) this

/-- The product of two `Float32` values is representable in binary64. -/
theorem representable_mul_toReal (x y : Float32) :
    Representable .binary64 (x.toReal * y.toReal) := by
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack]
  obtain ⟨N, E, hN, hE, hx⟩ := representable_toReal .binary32 _ (canonical_toModel_unpack x)
  obtain ⟨N', E', hN', hE', hy⟩ := representable_toReal .binary32 _ (canonical_toModel_unpack y)
  refine ⟨N * N', E + E', ?_, ?_, ?_⟩
  · rw [Int.natAbs_mul]
    have : (2 : Nat) ^ Format.binary32.mantissaBits * 2 ^ Format.binary32.mantissaBits ≤
        2 ^ Format.binary64.mantissaBits := by decide
    exact lt_of_lt_of_le (Nat.mul_lt_mul'' hN hN') this
  · have : Format.binary64.minExponent ≤ Format.binary32.minExponent +
        Format.binary32.minExponent := by decide
    lia
  · rw [hx, hy, zpow_add₀ two_ne_zero]; push_cast; ring

/-- A product of two `Float32` values converted to `Float` is exact. -/
theorem toReal_mul_toFloat' {x y : Float32} (h : (x.toFloat' * y.toFloat').isFinite) :
    (x.toFloat' * y.toFloat').toReal = x.toReal * y.toReal := by
  obtain ⟨hx, hy, -⟩ := Float.abs_toReal_mul_sub_le _ _ h
  have ex := (toReal_toFloat' hx).2
  have ey := (toReal_toFloat' hy).2
  rw [Float.toReal_mul_of_representable h (by rw [ex, ey]; exact representable_mul_toReal x y),
    ex, ey]

/-- A product of two finite `Float32` values converted to `Float` is finite. -/
theorem isFinite_mul_toFloat' {x y : Float32} (hx : x.isFinite) (hy : y.isFinite) :
    (x.toFloat' * y.toFloat').isFinite := by
  have hx' := isFinite_toFloat' hx
  have hy' := isFinite_toFloat' hy
  refine Float.isFinite_mul_of_abs_le hx' hy' ?_
  rw [(toReal_toFloat' hx').2, (toReal_toFloat' hy').2, abs_mul]
  have h1 := abs_toReal_lt x
  have h2 := abs_toReal_lt y
  have e : (2 : ℝ) ^ (128 : Int) * 2 ^ (128 : Int) ≤ 2 ^ (1023 : Int) := by
    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact (mul_le_mul h1.le h2.le (abs_nonneg _) (by positivity)).trans e

end Float32

namespace Float

/-- If `x.toFloat32'` is finite, so is `x`, and the conversion has relative error at most
`2 ^ (-24)` or absolute error at most `2 ^ (-150)`. -/
theorem abs_toReal_toFloat32'_sub_le {x : Float} (h : x.toFloat32'.isFinite) :
    x.isFinite ∧
    (|x.toFloat32'.toReal - x.toReal| ≤ 2 ^ (-24 : Int) * |x.toReal| ∨
      |x.toFloat32'.toReal - x.toReal| ≤ 2 ^ (-150 : Int)) := by
  have hp : x.toFloat32'.toModel.unpack = UnpackedFloat.unpack .binary32 (UnpackedFloat.pack
      .binary32 (BridgeFloat.convertUnpacked .binary32 x.toModel.unpack)) :=
    Float32.toModel_unpack_pack _
  change x.toFloat32'.toModel.unpack.isFinite at h
  rw [Float32.toReal_eq_toReal_unpack, toReal_eq_toReal_unpack]
  change x.toModel.unpack.isFinite ∧
    (|x.toFloat32'.toModel.unpack.toReal - x.toModel.unpack.toReal| ≤
        2 ^ (-24 : Int) * |x.toModel.unpack.toReal| ∨
      |x.toFloat32'.toModel.unpack.toReal - x.toModel.unpack.toReal| ≤ 2 ^ (-150 : Int))
  rw [hp] at h ⊢
  generalize x.toModel.unpack = u at h ⊢
  cases u with
  | notANumber =>
    simp [BridgeFloat.convertUnpacked, unpack_pack_notANumber, UnpackedFloat.isFinite] at h
  | infinity s =>
    simp [BridgeFloat.convertUnpacked, unpack_pack_infinity, UnpackedFloat.isFinite] at h
  | zero s => exact ⟨rfl, .inl (by simp [BridgeFloat.convertUnpacked, unpack_pack_zero])⟩
  | finite s m e hm =>
    refine ⟨rfl, ?_⟩
    simp only [BridgeFloat.convertUnpacked] at h ⊢
    obtain ⟨hc', -, herr⟩ := round_error .binary32 s m e hm
    rw [unpack_pack_of_isFinite _ _ hc' h, toReal_finite]
    rcases herr with herr | ⟨herr, -⟩
    · exact .inl herr
    · exact .inr herr

end Float
