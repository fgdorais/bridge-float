/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.ComplexTrsm
public import BridgeFloat.Real.SmithDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complex division of gfortran

gfortran compiles a complex division to a call of `__divdc3` of libgcc, so the reference BLAS
divides as this function does. `ComplexFloat.divGfortran` is `__divdc3` as in `libgcc2.c` since
GCC 12, with the same operations in the same order: Smith's algorithm, which divides by the part
of the divisor that is the largest in absolute value, after scaling the operands by powers of two
when they are near the limits of the range, computing in another order when the ratio of the parts
of the divisor is tiny, and recovering infinities and zeros that came out as `NaN + NaN * I`.

The main result is a backward error bound: if `z` and `w ≠ 0` are finite, the parts of `w` are at
most `2 ^ 969` in absolute value, and `q = divGfortran z w` is finite, then
`‖w q - z‖ ≤ 2 ^ (-45) ‖z‖ + 2 ^ (-1068) (1 + ‖w‖)`, where `‖z‖ = |z.re| + |z.im|`.

This file is about `Float` only: in single precision, `__divsc3` computes in double precision
instead (see `ComplexFloat32.divGfortran`).
-/

public section

namespace ComplexFloat.Gfortran

/-- The largest finite `Float` divided by `2`, `RBIG` of `libgcc2.c`. -/
@[expose] def divBig : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF / 2

/-- The smallest normal `Float`, `2 ^ (-1022)`, `RMIN` of `libgcc2.c`. -/
@[expose] def divMin : Float := Float.ofBits 0x0010000000000000

/-- The machine epsilon `2 ^ (-52)`, `RMIN2` of `libgcc2.c`. -/
@[expose] def divMin2 : Float := Float.ofBits 0x3CB0000000000000

/-- `2 ^ 52`, the scale factor `RMINSCAL` of `libgcc2.c`. -/
@[expose] def divScale : Float := Float.ofBits 0x4330000000000000

/-- `divBig * divMin2`, `RMAX2` of `libgcc2.c`. -/
@[expose] def divMax2 : Float := divBig * divMin2

/--
The recovery of `__divdc3` when its quotient came out as `NaN + NaN * I`: of `a + b * I` divided
by `c + d * I`, with `x` and `y` the parts computed.
-/
@[expose] def divRecover (a b c d x y : Float) : ComplexFloat :=
  let inf : Float := 1 / 0
  if x.isNaN && y.isNaN then
    if c == 0 && d == 0 && (!a.isNaN || !b.isNaN) then
      ⟨Float.copySign inf c * a, Float.copySign inf c * b⟩
    else if (a.isInf || b.isInf) && c.isFinite && d.isFinite then
      let a := Float.copySign (if a.isInf then 1 else 0) a
      let b := Float.copySign (if b.isInf then 1 else 0) b
      ⟨inf * (a * c + b * d), inf * (b * c - a * d)⟩
    else if (c.isInf || d.isInf) && a.isFinite && b.isFinite then
      let c := Float.copySign (if c.isInf then 1 else 0) c
      let d := Float.copySign (if d.isInf then 1 else 0) d
      ⟨0 * (a * c + b * d), 0 * (b * c - a * d)⟩
    else ⟨x, y⟩
  else ⟨x, y⟩

end ComplexFloat.Gfortran

namespace ComplexFloat

open Gfortran

/--
The quotient `z / w` that gfortran compiles, by `__divdc3` of libgcc: Smith's algorithm, with the
scalings and the recovery of infinities of `libgcc2.c`.
-/
@[expose] def divGfortran (z w : ComplexFloat) : ComplexFloat :=
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  if c.abs < d.abs then
    let (a, b, c, d) := if d.abs ≥ divBig then (a / 2, b / 2, c / 2, d / 2) else (a, b, c, d)
    let (a, b, c, d) :=
      if d.abs < divMin2 then (a * divScale, b * divScale, c * divScale, d * divScale)
      else if (a.abs < divMin && b.abs < divMax2 && d.abs < divMax2) ||
          (b.abs < divMin && a.abs < divMax2 && d.abs < divMax2) then
        (a * divScale, b * divScale, c * divScale, d * divScale)
      else (a, b, c, d)
    let ratio := c / d
    let denom := c * ratio + d
    if ratio.abs > divMin then
      divRecover a b c d ((a * ratio + b) / denom) ((b * ratio - a) / denom)
    else divRecover a b c d ((c * (a / d) + b) / denom) ((c * (b / d) - a) / denom)
  else
    let (a, b, c, d) := if c.abs ≥ divBig then (a / 2, b / 2, c / 2, d / 2) else (a, b, c, d)
    let (a, b, c, d) :=
      if c.abs < divMin2 then (a * divScale, b * divScale, c * divScale, d * divScale)
      else if (a.abs < divMin && b.abs < divMax2 && c.abs < divMax2) ||
          (b.abs < divMin && a.abs < divMax2 && c.abs < divMax2) then
        (a * divScale, b * divScale, c * divScale, d * divScale)
      else (a, b, c, d)
    let ratio := d / c
    let denom := d * ratio + c
    if ratio.abs > divMin then
      divRecover a b c d ((b * ratio + a) / denom) ((b - a * ratio) / denom)
    else divRecover a b c d ((a + d * (b / c)) / denom) ((b - d * (a / c)) / denom)

end ComplexFloat

namespace ComplexFloat.Gfortran

open Float Float.Model Float.Model.UnpackedFloat BridgeFloat

/-- `divScale` is `2 ^ 52`. -/
theorem divScale_eq : divScale = twoPow 52 := by decide

/-- `divMin2` is `2 ^ (-52)`. -/
theorem divMin2_eq : divMin2 = twoPow (-52) := by decide

/-- `divBig` is finite. -/
theorem isFinite_divBig : divBig.isFinite = true := by decide

/-- `divBig` is at least `2 ^ 1022`. -/
theorem twoPow_le_divBig : twoPow 1022 ≤ divBig := by decide

/-- The infinity of `divRecover` is `Float.inf`. -/
theorem one_div_zero : (1 : Float) / 0 = Float.inf := by decide

/-- A quotient of finite floats that is at most `2 ^ 1023` in absolute value does not
overflow. -/
theorem isFinite_div_of_abs_le {x y : Float} (hx : x.isFinite) (hy : y.isFinite)
    (hy0 : y.toReal ≠ 0) (h : |x.toReal / y.toReal| ≤ 2 ^ (1023 : Int)) : (x / y).isFinite := by
  have hp : (x / y).toModel.unpack = UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.div .binary64 x.toModel.unpack y.toModel.unpack)) := toModel_unpack_pack _
  change x.toModel.unpack.isFinite at hx
  change y.toModel.unpack.isFinite at hy
  change (x / y).toModel.unpack.isFinite
  rw [toReal_eq_toReal_unpack, toReal_eq_toReal_unpack] at h
  rw [toReal_eq_toReal_unpack] at hy0
  obtain ⟨hf, hc, herr⟩ := div_error .binary64 _ _ (canonical_toModel_unpack x) hx hy hy0
  rw [hp]
  refine isFinite_unpack_pack_of_lt hc hf (E := 1024) (by norm_num) ?_
  have h₁ := abs_sub_abs_le_abs_sub
    (UnpackedFloat.div .binary64 x.toModel.unpack y.toModel.unpack).toReal
    (x.toModel.unpack.toReal / y.toModel.unpack.toReal)
  have hT : (2 : ℝ) ^ (1024 : Int) = 2 * 2 ^ (1023 : Int) := by
    rw [show (1024 : Int) = 1 + 1023 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hT0 : (0 : ℝ) < 2 ^ (1023 : Int) := by positivity
  have hu : (2 : ℝ) ^ (-(Format.binary64.mantissaBits : Int)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hη : (2 : ℝ) ^ (Format.binary64.minExponent - 1) ≤ 2 ^ (1023 : Int) / 2 := by
    rw [show (2 : ℝ) ^ (1023 : Int) / 2 = 2 ^ (1022 : Int) by
      rw [show (1023 : Int) = 1 + 1022 by norm_num, zpow_add₀ two_ne_zero]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hp0 := abs_nonneg (x.toModel.unpack.toReal / y.toModel.unpack.toReal)
  rw [hT]
  rcases herr with herr | herr
  · have : (2 : ℝ) ^ (-(Format.binary64.mantissaBits : Int)) *
        |x.toModel.unpack.toReal / y.toModel.unpack.toReal| ≤ 1 / 2 * 2 ^ (1023 : Int) :=
      mul_le_mul hu h hp0 (by norm_num)
    generalize (2 : ℝ) ^ (1023 : Int) = T at *
    generalize (2 : ℝ) ^ (-(Format.binary64.mantissaBits : Int)) = u at *
    clear hT hη
    linarith
  · generalize (2 : ℝ) ^ (1023 : Int) = T at *
    generalize (2 : ℝ) ^ (Format.binary64.minExponent - 1) = η at *
    clear hT hu
    linarith

/-- The recovery of infinities does not apply when the result is finite and `c` and `d` are
finite and not both zero. -/
theorem divRecover_eq {a b c d x y : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd0 : c.toReal ≠ 0 ∨ d.toReal ≠ 0) (h : (divRecover a b c d x y).isFinite) :
    divRecover a b c d x y = ⟨x, y⟩ := by
  have hci := (Float.isFinite_iff c).1 hc
  have hdi := (Float.isFinite_iff d).1 hd
  simp only [divRecover] at h ⊢
  have hc0' : (c == 0 && d == 0) = false := by
    cases e : (c == 0) <;> cases e' : (d == 0)
    · rfl
    · rfl
    · rfl
    · rcases hcd0 with h0 | h0
      · exact absurd ((beq_zero_iff hc).1 e) h0
      · exact absurd ((beq_zero_iff hd).1 e') h0
  simp only [hc0', hci.2, hdi.2, Bool.false_and, Bool.false_or] at h ⊢
  split_ifs at h ⊢ <;> first
    | rfl
    | contradiction
    | (exfalso; rw [one_div_zero, isFinite_iff] at h; simp [isFinite_inf_mul] at h)

/-- The ratio `d / c` and the denominator `d * (d / c) + c` of Smith's division, when
`|d| ≤ |c|` and `2 ^ (-1022) ≤ |c| ≤ 2 ^ 1021`, are finite and have the usual errors. -/
theorem smith_den {c d : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd : |d.toReal| ≤ |c.toReal|) (hcb : |c.toReal| ≤ 2 ^ (1021 : Int)) (hc0 : c.toReal ≠ 0) :
    (d * (d / c) + c).isFinite ∧
    |(d / c).toReal - d.toReal / c.toReal| ≤
      2 ^ (-53 : Int) * |d.toReal / c.toReal| + 2 ^ (-1075 : Int) ∧
    |(d * (d / c)).toReal - d.toReal * (d / c).toReal| ≤
      2 ^ (-53 : Int) * |d.toReal * (d / c).toReal| + 2 ^ (-1075 : Int) ∧
    |(d * (d / c) + c).toReal - ((d * (d / c)).toReal + c.toReal)| ≤
      2 ^ (-53 : Int) * |(d * (d / c)).toReal + c.toReal| := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu16 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηu : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηT : 2 * (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (1021 : Int) := by
    rw [show (2 : ℝ) ^ (1021 : Int) = 2 * 2 ^ (1020 : Int) by
      rw [show (1021 : Int) = 1 + 1020 by norm_num, zpow_add₀ two_ne_zero]; norm_num]
    have : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (1020 : Int) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have hT2 : (2 : ℝ) ^ (1023 : Int) = 4 * 2 ^ (1021 : Int) := by
    rw [show (1023 : Int) = 2 + 1021 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have hcpos : 0 < |c.toReal| := abs_pos.2 hc0
  have hρ1 : |d.toReal / c.toReal| ≤ 1 := by rw [abs_div]; exact (div_le_one hcpos).2 hcd
  have hT0 : (0 : ℝ) < 2 ^ (1021 : Int) := by positivity
  have hT1 : (1 : ℝ) ≤ 2 ^ (1021 : Int) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hrf : (d / c).isFinite := isFinite_div_of_abs_le hd hc hc0 (by
    rw [hT2]; clear hT2
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (1021 : Int) = T at *
    linarith)
  have hr := abs_le_add_of_or hu hη (abs_toReal_div_sub_le d c hrf hc).2.2
  have hr2 := abs_le_two_of_ratio hρ1 hu hu16 hηu hr
  have hdr : |d.toReal * (d / c).toReal| ≤ 2 * 2 ^ (1021 : Int) := by
    rw [abs_mul]
    have := mul_le_mul hcd hr2 (abs_nonneg _) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_right hcb (by norm_num : (0 : ℝ) ≤ 2)
    clear hT2
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (1021 : Int) = T at *
    linarith
  have hpf : (d * (d / c)).isFinite := isFinite_mul_of_abs_le hd hrf (by
    rw [hT2]; clear hT2 hr
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (1021 : Int) = T at *
    linarith)
  have hp := Float.abs_toReal_mul_sub_le_add d (d / c) hpf
  have hp' : |(d * (d / c)).toReal| ≤ 3 * 2 ^ (1021 : Int) := by
    have := abs_sub_abs_le_abs_sub (d * (d / c)).toReal (d.toReal * (d / c).toReal)
    have := mul_le_mul_of_nonneg_left hdr hu
    have := mul_le_mul_of_nonneg_right hu16 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (1021 : Int))
    clear hT2 hr
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (1021 : Int) = T at *
    linarith
  have hDf : (d * (d / c) + c).isFinite := isFinite_add_of_abs_le hpf hc (by
    have := abs_add_le (d * (d / c)).toReal c.toReal
    rw [hT2]; clear hT2 hr hp
    generalize (2 : ℝ) ^ (-53 : Int) = u at *
    generalize (2 : ℝ) ^ (-1075 : Int) = η at *
    generalize (2 : ℝ) ^ (1021 : Int) = T at *
    linarith)
  exact ⟨hDf, hr, hp, (abs_toReal_add_sub_le _ _ hDf).2.2⟩

/-- `2 ^ (-1075) ≤ 2 ^ (-53) |c|` when `2 ^ (-1022) ≤ |c|`. -/
theorem eta_le_mul {c : ℝ} (hc : 2 ^ (-1022 : Int) ≤ |c|) :
    (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) * |c| := by
  calc (2 : ℝ) ^ (-1075 : Int) = 2 ^ (-53 : Int) * 2 ^ (-1022 : Int) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- Smith's division with `|d| ≤ |c|`, when the ratio is not tiny. -/
theorem abs_residual_main_c {a b c d x y : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd : |d.toReal| ≤ |c.toReal|) (hc0 : 2 ^ (-1022 : Int) ≤ |c.toReal|)
    (hcb : |c.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (b * (d / c) + a) / (d * (d / c) + c))
    (ey : y = (b - a * (d / c)) / (d * (d / c) + c))
    (h : (divRecover a b c d x y).isFinite) :
    a.isFinite ∧ b.isFinite ∧
    |c.toReal * x.toReal - d.toReal * y.toReal - a.toReal| +
      |d.toReal * x.toReal + c.toReal * y.toReal - b.toReal| ≤
      160 * 2 ^ (-53 : Int) * (|a.toReal| + |b.toReal|) + 32 * 2 ^ (-1075 : Int) +
        66 * (|c.toReal| + |d.toReal|) * 2 ^ (-1075 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu16 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηu : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc0' : c.toReal ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hc0; exact absurd hc0 (not_le.2 (by positivity))
  obtain ⟨hDf, hr, hp, hD⟩ := smith_den hc hd hcd hcb hc0'
  rw [divRecover_eq hc hd (Or.inl hc0') h, isFinite_iff, ex, ey] at h
  obtain ⟨hXf, -, hx⟩ := abs_toReal_div_sub_le _ _ h.1 hDf
  obtain ⟨hYf, -, hy⟩ := abs_toReal_div_sub_le _ _ h.2 hDf
  obtain ⟨hqf, ha, hX⟩ := abs_toReal_add_sub_le _ _ hXf
  obtain ⟨hb, hq'f, hY⟩ := abs_toReal_sub_sub_le _ _ hYf
  have hq := Float.abs_toReal_mul_sub_le_add b (d / c) hqf
  have hq' := Float.abs_toReal_mul_sub_le_add a (d / c) hq'f
  refine ⟨ha, hb, ?_⟩
  have key := abs_smith_main_residual_le hc0' hcd hu hu16 hη hηu (eta_le_mul hc0) hr hp hD hq hX
    hq' hY (abs_le_add_of_or hu hη hx) (abs_le_add_of_or hu hη hy)
  rw [← ex, ← ey] at key
  exact key

/-- Smith's division with `|d| ≤ |c|`, when the ratio is tiny. -/
theorem abs_residual_tiny_c {a b c d x y : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd : |d.toReal| ≤ |c.toReal|) (hc0 : 2 ^ (-1022 : Int) ≤ |c.toReal|)
    (hcb : |c.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (a + d * (b / c)) / (d * (d / c) + c))
    (ey : y = (b - d * (a / c)) / (d * (d / c) + c))
    (h : (divRecover a b c d x y).isFinite) :
    a.isFinite ∧ b.isFinite ∧
    |c.toReal * x.toReal - d.toReal * y.toReal - a.toReal| +
      |d.toReal * x.toReal + c.toReal * y.toReal - b.toReal| ≤
      160 * 2 ^ (-53 : Int) * (|a.toReal| + |b.toReal|) + 32 * 2 ^ (-1075 : Int) +
        66 * (|c.toReal| + |d.toReal|) * 2 ^ (-1075 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu16 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηu : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hc0' : c.toReal ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hc0; exact absurd hc0 (not_le.2 (by positivity))
  obtain ⟨hDf, hr, hp, hD⟩ := smith_den hc hd hcd hcb hc0'
  rw [divRecover_eq hc hd (Or.inl hc0') h, isFinite_iff, ex, ey] at h
  obtain ⟨hXf, -, hx⟩ := abs_toReal_div_sub_le _ _ h.1 hDf
  obtain ⟨hYf, -, hy⟩ := abs_toReal_div_sub_le _ _ h.2 hDf
  obtain ⟨ha, hqf, hX⟩ := abs_toReal_add_sub_le _ _ hXf
  obtain ⟨hb, hq'f, hY⟩ := abs_toReal_sub_sub_le _ _ hYf
  have htf := (isFinite_of_isFinite_mul hqf).2
  have ht'f := (isFinite_of_isFinite_mul hq'f).2
  have hq := Float.abs_toReal_mul_sub_le_add d (b / c) hqf
  have hq' := Float.abs_toReal_mul_sub_le_add d (a / c) hq'f
  have ht := abs_le_add_of_or hu hη (abs_toReal_div_sub_le b c htf hc).2.2
  have ht' := abs_le_add_of_or hu hη (abs_toReal_div_sub_le a c ht'f hc).2.2
  refine ⟨ha, hb, ?_⟩
  have key := abs_smith_tiny_residual_le hc0' hcd hu hu16 hη hηu (eta_le_mul hc0) hr hp hD ht hq hX
    ht' hq' hY (abs_le_add_of_or hu hη hx) (abs_le_add_of_or hu hη hy)
  rw [← ex, ← ey] at key
  exact key

/-- Smith's division with `|c| < |d|`, when the ratio is not tiny. -/
theorem abs_residual_main_d {a b c d x y : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd : |c.toReal| ≤ |d.toReal|) (hd0 : 2 ^ (-1022 : Int) ≤ |d.toReal|)
    (hdb : |d.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (a * (c / d) + b) / (c * (c / d) + d))
    (ey : y = (b * (c / d) - a) / (c * (c / d) + d))
    (h : (divRecover a b c d x y).isFinite) :
    a.isFinite ∧ b.isFinite ∧
    |c.toReal * x.toReal - d.toReal * y.toReal - a.toReal| +
      |d.toReal * x.toReal + c.toReal * y.toReal - b.toReal| ≤
      160 * 2 ^ (-53 : Int) * (|a.toReal| + |b.toReal|) + 32 * 2 ^ (-1075 : Int) +
        66 * (|c.toReal| + |d.toReal|) * 2 ^ (-1075 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu16 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηu : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hd0' : d.toReal ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hd0; exact absurd hd0 (not_le.2 (by positivity))
  obtain ⟨hDf, hr, hp, hD⟩ := smith_den hd hc hcd hdb hd0'
  rw [divRecover_eq hc hd (Or.inr hd0') h, isFinite_iff, ex, ey] at h
  obtain ⟨hXf, -, hx⟩ := abs_toReal_div_sub_le _ _ h.1 hDf
  obtain ⟨hYf, -, hy⟩ := abs_toReal_div_sub_le _ _ h.2 hDf
  obtain ⟨hqf, hb, hX⟩ := abs_toReal_add_sub_le _ _ hXf
  obtain ⟨hq'f, ha, hY⟩ := abs_toReal_sub_sub_le _ _ hYf
  have hq := Float.abs_toReal_mul_sub_le_add a (c / d) hqf
  have hq' := Float.abs_toReal_mul_sub_le_add b (c / d) hq'f
  refine ⟨(isFinite_of_isFinite_mul hqf).1, (isFinite_of_isFinite_mul hq'f).1, ?_⟩
  have key := abs_smith_main_residual_le (a := b.toReal) (b := -a.toReal) (c := d.toReal)
    (d := -c.toReal) (r := -(c / d).toReal) (q' := -(b * (c / d)).toReal) hd0'
    (by rwa [abs_neg]) hu hu16 hη hηu (eta_le_mul hd0)
    (by rwa [show -(c / d).toReal - -c.toReal / d.toReal = -((c / d).toReal - c.toReal / d.toReal)
      by ring, abs_neg, neg_div, abs_neg])
    (by rwa [neg_mul_neg]) hD
    (by rwa [neg_mul_neg]) hX
    (by rwa [show -(b * (c / d)).toReal - b.toReal * -(c / d).toReal =
      -((b * (c / d)).toReal - b.toReal * (c / d).toReal) by ring, abs_neg, mul_neg, abs_neg])
    (by rwa [show -a.toReal - -(b * (c / d)).toReal = (b * (c / d)).toReal - a.toReal by ring])
    (abs_le_add_of_or hu hη hx) (abs_le_add_of_or hu hη hy)
  rw [abs_neg, abs_neg, ← ex, ← ey] at key
  rw [show c.toReal * x.toReal - d.toReal * y.toReal - a.toReal =
      -(-c.toReal * x.toReal + d.toReal * y.toReal - -a.toReal) by ring, abs_neg,
    show d.toReal * x.toReal + c.toReal * y.toReal - b.toReal =
      d.toReal * x.toReal - -c.toReal * y.toReal - b.toReal by ring]
  linarith

/-- Smith's division with `|c| < |d|`, when the ratio is tiny. -/
theorem abs_residual_tiny_d {a b c d x y : Float} (hc : c.isFinite) (hd : d.isFinite)
    (hcd : |c.toReal| ≤ |d.toReal|) (hd0 : 2 ^ (-1022 : Int) ≤ |d.toReal|)
    (hdb : |d.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (c * (a / d) + b) / (c * (c / d) + d))
    (ey : y = (c * (b / d) - a) / (c * (c / d) + d))
    (h : (divRecover a b c d x y).isFinite) :
    a.isFinite ∧ b.isFinite ∧
    |c.toReal * x.toReal - d.toReal * y.toReal - a.toReal| +
      |d.toReal * x.toReal + c.toReal * y.toReal - b.toReal| ≤
      160 * 2 ^ (-53 : Int) * (|a.toReal| + |b.toReal|) + 32 * 2 ^ (-1075 : Int) +
        66 * (|c.toReal| + |d.toReal|) * 2 ^ (-1075 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hu16 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 16 := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηu : (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-53 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hd0' : d.toReal ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hd0; exact absurd hd0 (not_le.2 (by positivity))
  obtain ⟨hDf, hr, hp, hD⟩ := smith_den hd hc hcd hdb hd0'
  rw [divRecover_eq hc hd (Or.inr hd0') h, isFinite_iff, ex, ey] at h
  obtain ⟨hXf, -, hx⟩ := abs_toReal_div_sub_le _ _ h.1 hDf
  obtain ⟨hYf, -, hy⟩ := abs_toReal_div_sub_le _ _ h.2 hDf
  obtain ⟨hqf, hb, hX⟩ := abs_toReal_add_sub_le _ _ hXf
  obtain ⟨hq'f, ha, hY⟩ := abs_toReal_sub_sub_le _ _ hYf
  have htf := (isFinite_of_isFinite_mul hqf).2
  have ht'f := (isFinite_of_isFinite_mul hq'f).2
  have hq := Float.abs_toReal_mul_sub_le_add c (a / d) hqf
  have hq' := Float.abs_toReal_mul_sub_le_add c (b / d) hq'f
  have ht := abs_le_add_of_or hu hη (abs_toReal_div_sub_le a d htf hd).2.2
  have ht' := abs_le_add_of_or hu hη (abs_toReal_div_sub_le b d ht'f hd).2.2
  refine ⟨ha, hb, ?_⟩
  have key := abs_smith_tiny_residual_le (a := b.toReal) (b := -a.toReal) (c := d.toReal)
    (d := -c.toReal) (r := -(c / d).toReal) (t := -(a / d).toReal)
    (q' := -(c * (b / d)).toReal) hd0'
    (by rwa [abs_neg]) hu hu16 hη hηu (eta_le_mul hd0)
    (by rwa [show -(c / d).toReal - -c.toReal / d.toReal = -((c / d).toReal - c.toReal / d.toReal)
      by ring, abs_neg, neg_div, abs_neg])
    (by rwa [neg_mul_neg]) hD
    (by rwa [show -(a / d).toReal - -a.toReal / d.toReal = -((a / d).toReal - a.toReal / d.toReal)
      by ring, abs_neg, neg_div, abs_neg])
    (by rwa [neg_mul_neg])
    (by rwa [add_comm b.toReal])
    ht'
    (by rwa [show -(c * (b / d)).toReal - -c.toReal * (b / d).toReal =
      -((c * (b / d)).toReal - c.toReal * (b / d).toReal) by ring, abs_neg, neg_mul, abs_neg])
    (by rwa [show -a.toReal - -(c * (b / d)).toReal = (c * (b / d)).toReal - a.toReal by ring])
    (abs_le_add_of_or hu hη hx) (abs_le_add_of_or hu hη hy)
  rw [abs_neg, abs_neg, ← ex, ← ey] at key
  rw [show c.toReal * x.toReal - d.toReal * y.toReal - a.toReal =
      -(-c.toReal * x.toReal + d.toReal * y.toReal - -a.toReal) by ring, abs_neg,
    show d.toReal * x.toReal + c.toReal * y.toReal - b.toReal =
      d.toReal * x.toReal - -c.toReal * y.toReal - b.toReal by ring]
  linarith

/-- Undoing a scaling by `s ≥ 1` of the operands of Smith's division. -/
theorem residual_scale {a b c d x y s : ℝ} (hs : 1 ≤ s)
    (h : |s * c * x - s * d * y - s * a| + |s * d * x + s * c * y - s * b| ≤
      160 * 2 ^ (-53 : Int) * (|s * a| + |s * b|) + 32 * 2 ^ (-1075 : Int) +
        66 * (|s * c| + |s * d|) * 2 ^ (-1075 : Int)) :
    |c * x - d * y - a| + |d * x + c * y - b| ≤
      2 ^ (-45 : Int) * (|a| + |b|) + 2 ^ (-1068 : Int) * (1 + |c| + |d|) := by
  have hs0 : 0 < s := by linarith
  have e₁ : s * c * x - s * d * y - s * a = s * (c * x - d * y - a) := by ring
  have e₂ : s * d * x + s * c * y - s * b = s * (d * x + c * y - b) := by ring
  rw [e₁, e₂, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs0] at h
  have hu : (160 : ℝ) * 2 ^ (-53 : Int) ≤ 2 ^ (-45 : Int) := by
    rw [show (2 : ℝ) ^ (-45 : Int) = 2 ^ (8 : Int) * 2 ^ (-53 : Int) by
      rw [← zpow_add₀ two_ne_zero]; norm_num]
    have : (0 : ℝ) < 2 ^ (-53 : Int) := by positivity
    norm_num
  have hη : (66 : ℝ) * 2 ^ (-1075 : Int) ≤ 2 ^ (-1068 : Int) := by
    rw [show (2 : ℝ) ^ (-1068 : Int) = 2 ^ (7 : Int) * 2 ^ (-1075 : Int) by
      rw [← zpow_add₀ two_ne_zero]; norm_num]
    have : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
    norm_num
  have hη0 : (0 : ℝ) < 2 ^ (-1075 : Int) := by positivity
  generalize (2 : ℝ) ^ (-53 : Int) = u at *
  generalize (2 : ℝ) ^ (-1075 : Int) = η at *
  generalize (2 : ℝ) ^ (-45 : Int) = U at *
  generalize (2 : ℝ) ^ (-1068 : Int) = E at *
  have hA : 0 ≤ |a| + |b| := by positivity
  have hW : 0 ≤ |c| + |d| := by positivity
  have k : s * (|c * x - d * y - a| + |d * x + c * y - b|) ≤
      s * (160 * u * (|a| + |b|) + 66 * (|c| + |d|) * η + 32 * η) := by
    have : 32 * η ≤ s * (32 * η) := by nlinarith
    nlinarith
  have k' := le_of_mul_le_mul_left k hs0
  have := mul_le_mul_of_nonneg_right hu hA
  have := mul_le_mul_of_nonneg_right hη hW
  nlinarith

/-- A branch of `divGfortran` after scaling the operands by `s ≥ 1`, in terms of the operands
before scaling. -/
theorem abs_residual_main_c_scaled {a b c d a' b' c' d' x y : Float} {s : ℝ} (hs : 1 ≤ s)
    (hc' : c'.isFinite) (hd' : d'.isFinite) (ea : a'.isFinite → a'.toReal = s * a.toReal)
    (eb : b'.isFinite → b'.toReal = s * b.toReal) (ec : c'.toReal = s * c.toReal)
    (ed : d'.toReal = s * d.toReal) (hcd : |d'.toReal| ≤ |c'.toReal|)
    (hc0 : 2 ^ (-1022 : Int) ≤ |c'.toReal|) (hcb : |c'.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (b' * (d' / c') + a') / (d' * (d' / c') + c'))
    (ey : y = (b' - a' * (d' / c')) / (d' * (d' / c') + c'))
    (h : (divRecover a' b' c' d' x y).isFinite) :
    |c.toReal * (divRecover a' b' c' d' x y).re.toReal -
        d.toReal * (divRecover a' b' c' d' x y).im.toReal - a.toReal| +
      |d.toReal * (divRecover a' b' c' d' x y).re.toReal +
        c.toReal * (divRecover a' b' c' d' x y).im.toReal - b.toReal| ≤
      2 ^ (-45 : Int) * (|a.toReal| + |b.toReal|) +
        2 ^ (-1068 : Int) * (1 + |c.toReal| + |d.toReal|) := by
  obtain ⟨ha, hb, key⟩ := abs_residual_main_c hc' hd' hcd hc0 hcb ex ey h
  have hne : c'.toReal ≠ 0 ∨ d'.toReal ≠ 0 := Or.inl fun h0 => by
    rw [h0, abs_zero] at hc0; exact absurd hc0 (not_le.2 (by positivity))
  rw [divRecover_eq hc' hd' hne h]
  rw [ea ha, eb hb, ec, ed] at key
  exact residual_scale hs key

/-- A branch of `divGfortran` after scaling the operands by `s ≥ 1`, in terms of the operands
before scaling. -/
theorem abs_residual_tiny_c_scaled {a b c d a' b' c' d' x y : Float} {s : ℝ} (hs : 1 ≤ s)
    (hc' : c'.isFinite) (hd' : d'.isFinite) (ea : a'.isFinite → a'.toReal = s * a.toReal)
    (eb : b'.isFinite → b'.toReal = s * b.toReal) (ec : c'.toReal = s * c.toReal)
    (ed : d'.toReal = s * d.toReal) (hcd : |d'.toReal| ≤ |c'.toReal|)
    (hc0 : 2 ^ (-1022 : Int) ≤ |c'.toReal|) (hcb : |c'.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (a' + d' * (b' / c')) / (d' * (d' / c') + c'))
    (ey : y = (b' - d' * (a' / c')) / (d' * (d' / c') + c'))
    (h : (divRecover a' b' c' d' x y).isFinite) :
    |c.toReal * (divRecover a' b' c' d' x y).re.toReal -
        d.toReal * (divRecover a' b' c' d' x y).im.toReal - a.toReal| +
      |d.toReal * (divRecover a' b' c' d' x y).re.toReal +
        c.toReal * (divRecover a' b' c' d' x y).im.toReal - b.toReal| ≤
      2 ^ (-45 : Int) * (|a.toReal| + |b.toReal|) +
        2 ^ (-1068 : Int) * (1 + |c.toReal| + |d.toReal|) := by
  obtain ⟨ha, hb, key⟩ := abs_residual_tiny_c hc' hd' hcd hc0 hcb ex ey h
  have hne : c'.toReal ≠ 0 ∨ d'.toReal ≠ 0 := Or.inl fun h0 => by
    rw [h0, abs_zero] at hc0; exact absurd hc0 (not_le.2 (by positivity))
  rw [divRecover_eq hc' hd' hne h]
  rw [ea ha, eb hb, ec, ed] at key
  exact residual_scale hs key

/-- A branch of `divGfortran` after scaling the operands by `s ≥ 1`, in terms of the operands
before scaling. -/
theorem abs_residual_main_d_scaled {a b c d a' b' c' d' x y : Float} {s : ℝ} (hs : 1 ≤ s)
    (hc' : c'.isFinite) (hd' : d'.isFinite) (ea : a'.isFinite → a'.toReal = s * a.toReal)
    (eb : b'.isFinite → b'.toReal = s * b.toReal) (ec : c'.toReal = s * c.toReal)
    (ed : d'.toReal = s * d.toReal) (hcd : |c'.toReal| ≤ |d'.toReal|)
    (hd0 : 2 ^ (-1022 : Int) ≤ |d'.toReal|) (hdb : |d'.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (a' * (c' / d') + b') / (c' * (c' / d') + d'))
    (ey : y = (b' * (c' / d') - a') / (c' * (c' / d') + d'))
    (h : (divRecover a' b' c' d' x y).isFinite) :
    |c.toReal * (divRecover a' b' c' d' x y).re.toReal -
        d.toReal * (divRecover a' b' c' d' x y).im.toReal - a.toReal| +
      |d.toReal * (divRecover a' b' c' d' x y).re.toReal +
        c.toReal * (divRecover a' b' c' d' x y).im.toReal - b.toReal| ≤
      2 ^ (-45 : Int) * (|a.toReal| + |b.toReal|) +
        2 ^ (-1068 : Int) * (1 + |c.toReal| + |d.toReal|) := by
  obtain ⟨ha, hb, key⟩ := abs_residual_main_d hc' hd' hcd hd0 hdb ex ey h
  have hne : c'.toReal ≠ 0 ∨ d'.toReal ≠ 0 := Or.inr fun h0 => by
    rw [h0, abs_zero] at hd0; exact absurd hd0 (not_le.2 (by positivity))
  rw [divRecover_eq hc' hd' hne h]
  rw [ea ha, eb hb, ec, ed] at key
  exact residual_scale hs key

/-- A branch of `divGfortran` after scaling the operands by `s ≥ 1`, in terms of the operands
before scaling. -/
theorem abs_residual_tiny_d_scaled {a b c d a' b' c' d' x y : Float} {s : ℝ} (hs : 1 ≤ s)
    (hc' : c'.isFinite) (hd' : d'.isFinite) (ea : a'.isFinite → a'.toReal = s * a.toReal)
    (eb : b'.isFinite → b'.toReal = s * b.toReal) (ec : c'.toReal = s * c.toReal)
    (ed : d'.toReal = s * d.toReal) (hcd : |c'.toReal| ≤ |d'.toReal|)
    (hd0 : 2 ^ (-1022 : Int) ≤ |d'.toReal|) (hdb : |d'.toReal| ≤ 2 ^ (1021 : Int))
    (ex : x = (c' * (a' / d') + b') / (c' * (c' / d') + d'))
    (ey : y = (c' * (b' / d') - a') / (c' * (c' / d') + d'))
    (h : (divRecover a' b' c' d' x y).isFinite) :
    |c.toReal * (divRecover a' b' c' d' x y).re.toReal -
        d.toReal * (divRecover a' b' c' d' x y).im.toReal - a.toReal| +
      |d.toReal * (divRecover a' b' c' d' x y).re.toReal +
        c.toReal * (divRecover a' b' c' d' x y).im.toReal - b.toReal| ≤
      2 ^ (-45 : Int) * (|a.toReal| + |b.toReal|) +
        2 ^ (-1068 : Int) * (1 + |c.toReal| + |d.toReal|) := by
  obtain ⟨ha, hb, key⟩ := abs_residual_tiny_d hc' hd' hcd hd0 hdb ex ey h
  have hne : c'.toReal ≠ 0 ∨ d'.toReal ≠ 0 := Or.inr fun h0 => by
    rw [h0, abs_zero] at hd0; exact absurd hd0 (not_le.2 (by positivity))
  rw [divRecover_eq hc' hd' hne h]
  rw [ea ha, eb hb, ec, ed] at key
  exact residual_scale hs key

/-- Scaling a float of at most `2 ^ 969` in absolute value by `divScale` is exact. -/
theorem scale_up {x : Float} (hx : x.isFinite) (hb : |x.toReal| ≤ 2 ^ (969 : Int)) :
    (x * divScale).isFinite ∧ (x * divScale).toReal = 2 ^ (52 : Int) * x.toReal := by
  rw [divScale_eq]
  have hf : (x * twoPow 52).isFinite := isFinite_mul_of_abs_le hx (isFinite_twoPow 52
    (by norm_num) (by norm_num)) (by
      rw [toReal_twoPow 52 (by norm_num) (by norm_num), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (52 : Int))]
      calc |x.toReal| * 2 ^ (52 : Int) ≤ 2 ^ (969 : Int) * 2 ^ (52 : Int) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = 2 ^ (1021 : Int) := by rw [← zpow_add₀ two_ne_zero]; norm_num
        _ ≤ 2 ^ (1023 : Int) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  exact ⟨hf, (toReal_mul_twoPow hf (by norm_num) (by norm_num) (Or.inl (by norm_num))).trans
    (mul_comm _ _)⟩

/-- A finite scaling by `divScale` is exact. -/
theorem scale_up' {x : Float} (h : (x * divScale).isFinite) :
    (x * divScale).toReal = 2 ^ (52 : Int) * x.toReal := by
  rw [divScale_eq] at h ⊢
  exact (toReal_mul_twoPow h (by norm_num) (by norm_num) (Or.inl (by norm_num))).trans
    (mul_comm _ _)

/-- Bounds on the dominant part `c` of the divisor after scaling by `divScale`. -/
theorem scale_up_bounds {c : Float} (hc0 : c.toReal ≠ 0) (hb : |c.toReal| ≤ 2 ^ (969 : Int)) :
    2 ^ (-1022 : Int) ≤ |2 ^ (52 : Int) * c.toReal| ∧
      |2 ^ (52 : Int) * c.toReal| ≤ 2 ^ (1021 : Int) := by
  have h₁ := le_abs_toReal c hc0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (52 : Int))]
  constructor
  · calc (2 : ℝ) ^ (-1022 : Int) = 2 ^ (52 : Int) * 2 ^ (-1074 : Int) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · calc (2 : ℝ) ^ (52 : Int) * |c.toReal| ≤ 2 ^ (52 : Int) * 2 ^ (969 : Int) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 ^ (1021 : Int) := by rw [← zpow_add₀ two_ne_zero]; norm_num

/-- Bounds on the dominant part `c` of the divisor when it is not scaled. -/
theorem no_scale_bounds {c : Float} (hc : c.isFinite) (h : ¬ c.abs < divMin2)
    (hb : |c.toReal| ≤ 2 ^ (969 : Int)) :
    2 ^ (-1022 : Int) ≤ |c.toReal| ∧ |c.toReal| ≤ 2 ^ (1021 : Int) := by
  have hm := isFinite_twoPow (-52) (by norm_num) (by norm_num)
  rw [divMin2_eq, Float.lt_iff_toReal_lt (by rwa [Float.isFinite_abs]) hm, Float.toReal_abs,
    toReal_twoPow (-52) (by norm_num) (by norm_num)] at h
  constructor
  · exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (not_lt.1 h)
  · exact hb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- The operands are not halved when the divisor is at most `2 ^ 969`. -/
theorem not_divBig_le {c : Float} (hc : c.isFinite) (hb : |c.toReal| ≤ 2 ^ (969 : Int)) :
    ¬ c.abs ≥ divBig := by
  intro h
  rw [GE.ge, le_iff_toReal_le isFinite_divBig (by rwa [Float.isFinite_abs]), Float.toReal_abs] at h
  have := (le_iff_toReal_le (isFinite_twoPow 1022 (by norm_num) (by norm_num))
    isFinite_divBig).1 twoPow_le_divBig
  rw [toReal_twoPow 1022 (by norm_num) (by norm_num)] at this
  have : (2 : ℝ) ^ (969 : Int) < 2 ^ (1022 : Int) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (969 : Int) = A at *
  generalize (2 : ℝ) ^ (1022 : Int) = B at *
  linarith

end ComplexFloat.Gfortran


namespace ComplexFloat

open Gfortran

/-- Backward error of `divGfortran`, the complex division of gfortran (`__divdc3`): if `w` is finite
and non-zero with parts at most `2 ^ 969` in absolute value, and `q = divGfortran z w` is finite,
then `‖w q - z‖ ≤ 2 ^ (-45) ‖z‖ + 2 ^ (-1068) (1 + ‖w‖)`, where `‖z‖ = |z.re| + |z.im|`. -/
theorem abs_divGfortran_residual_le (z w : ComplexFloat) (hw : w.isFinite)
    (hw0 : w.re.toReal ≠ 0 ∨ w.im.toReal ≠ 0) (hre : |w.re.toReal| ≤ 2 ^ (969 : Int))
    (him : |w.im.toReal| ≤ 2 ^ (969 : Int)) (h : (divGfortran z w).isFinite) :
    |(w.toComplex * (divGfortran z w).toComplex - z.toComplex).re| +
      |(w.toComplex * (divGfortran z w).toComplex - z.toComplex).im| ≤
      2 ^ (-45 : Int) * (|z.re.toReal| + |z.im.toReal|) +
        2 ^ (-1068 : Int) * (1 + |w.re.toReal| + |w.im.toReal|) := by
  have e₁ : (w.toComplex * (divGfortran z w).toComplex - z.toComplex).re =
      w.re.toReal * (divGfortran z w).re.toReal - w.im.toReal * (divGfortran z w).im.toReal -
        z.re.toReal := by simp [Complex.mul_re]
  have e₂ : (w.toComplex * (divGfortran z w).toComplex - z.toComplex).im =
      w.im.toReal * (divGfortran z w).re.toReal + w.re.toReal * (divGfortran z w).im.toReal -
        z.im.toReal := by simp [Complex.mul_im]; ring
  rw [e₁, e₂]
  obtain ⟨hc, hd⟩ := (isFinite_iff w).1 hw
  obtain ⟨hcS, ecS⟩ := scale_up hc hre
  obtain ⟨hdS, edS⟩ := scale_up hd him
  have hs1 : (1 : ℝ) ≤ 2 ^ (52 : Int) := one_le_zpow₀ (by norm_num) (by norm_num)
  by_cases hlt : w.re.abs < w.im.abs
  · rw [Float.lt_iff_toReal_lt (by rwa [Float.isFinite_abs]) (by rwa [Float.isFinite_abs]),
      Float.toReal_abs, Float.toReal_abs] at hlt
    have hcd : |w.re.toReal| ≤ |w.im.toReal| := hlt.le
    have hd0 : w.im.toReal ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
    obtain ⟨hlo, hhi⟩ := scale_up_bounds hd0 him
    have hcdS : |2 ^ (52 : Int) * w.re.toReal| ≤ |2 ^ (52 : Int) * w.im.toReal| := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
    have hlt' : w.re.abs < w.im.abs := by
      rwa [Float.lt_iff_toReal_lt (by rwa [Float.isFinite_abs]) (by rwa [Float.isFinite_abs]),
        Float.toReal_abs, Float.toReal_abs]
    simp only [divGfortran, hlt', not_divBig_le hd him, ↓reduceIte] at h ⊢
    split_ifs at h ⊢ with h₁ h₂ h₃
    all_goals dsimp only at h ⊢
    · exact abs_residual_main_d_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [edS]) (by rwa [edS]) rfl rfl h
    · exact abs_residual_tiny_d_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [edS]) (by rwa [edS]) rfl rfl h
    · exact abs_residual_main_d_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [edS]) (by rwa [edS]) rfl rfl h
    · exact abs_residual_tiny_d_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [edS]) (by rwa [edS]) rfl rfl h
    · exact abs_residual_main_d_scaled le_rfl hc hd (fun _ => (one_mul _).symm)
        (fun _ => (one_mul _).symm) (one_mul _).symm (one_mul _).symm hcd
        (no_scale_bounds hd h₁ him).1 (no_scale_bounds hd h₁ him).2 rfl rfl h
    · exact abs_residual_tiny_d_scaled le_rfl hc hd (fun _ => (one_mul _).symm)
        (fun _ => (one_mul _).symm) (one_mul _).symm (one_mul _).symm hcd
        (no_scale_bounds hd h₁ him).1 (no_scale_bounds hd h₁ him).2 rfl rfl h
  · have hcd : |w.im.toReal| ≤ |w.re.toReal| := by
      rw [Float.lt_iff_toReal_lt (by rwa [Float.isFinite_abs]) (by rwa [Float.isFinite_abs]),
        Float.toReal_abs, Float.toReal_abs] at hlt
      exact not_lt.1 hlt
    have hc0 : w.re.toReal ≠ 0 := fun h0 => by
      rcases hw0 with h' | h'
      · exact h' h0
      · rw [h0, abs_zero] at hcd; exact h' (abs_nonpos_iff.1 hcd)
    obtain ⟨hlo, hhi⟩ := scale_up_bounds hc0 hre
    have hcdS : |2 ^ (52 : Int) * w.im.toReal| ≤ |2 ^ (52 : Int) * w.re.toReal| := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
    simp only [divGfortran, hlt, not_divBig_le hc hre, ↓reduceIte] at h ⊢
    split_ifs at h ⊢ with h₁ h₂ h₃
    all_goals dsimp only at h ⊢
    · exact abs_residual_main_c_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [ecS]) (by rwa [ecS]) rfl rfl h
    · exact abs_residual_tiny_c_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [ecS]) (by rwa [ecS]) rfl rfl h
    · exact abs_residual_main_c_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [ecS]) (by rwa [ecS]) rfl rfl h
    · exact abs_residual_tiny_c_scaled hs1 hcS hdS (fun _ => scale_up' ‹_›)
        (fun _ => scale_up' ‹_›) ecS edS (by rwa [ecS, edS]) (by rwa [ecS]) (by rwa [ecS]) rfl rfl h
    · exact abs_residual_main_c_scaled le_rfl hc hd (fun _ => (one_mul _).symm)
        (fun _ => (one_mul _).symm) (one_mul _).symm (one_mul _).symm hcd
        (no_scale_bounds hc h₁ hre).1 (no_scale_bounds hc h₁ hre).2 rfl rfl h
    · exact abs_residual_tiny_c_scaled le_rfl hc hd (fun _ => (one_mul _).symm)
        (fun _ => (one_mul _).symm) (one_mul _).symm (one_mul _).symm hcd
        (no_scale_bounds hc h₁ hre).1 (no_scale_bounds hc h₁ hre).2 rfl rfl h

/-- One element of complex `trsv` with a non-unit diagonal, as the reference BLAS computes it,
dividing by the diagonal element `a` with `divGfortran`: if
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` and `y = divGfortran z a` are finite, and `a`
is finite and non-zero with parts at most `2 ^ 969` in absolute value, then
`‖b - ∑ xᵢ yᵢ - a y‖ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`,
where `ε = 2 ^ (-45)`, `δ = 2 ^ (-1068) (1 + ‖a‖)`, `C = ‖b‖ + ∑ ‖xᵢ‖ ‖yᵢ‖`, `pᵢ = (xᵢ, yᵢ)`,
`‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-53)` and `η = 2 ^ (-1075)`. -/
theorem abs_trsv_divGfortran_residual_le (b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) b) a).isFinite) :
    |(b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a).toComplex).re| +
      |(b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a).toComplex).im| ≤
      (1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 2) - 1) *
          (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-1075 : Int)) +
        2 ^ (-45 : Int) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsv_residual_le b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the right-hand side scaled first and a non-unit diagonal,
as the reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` (parts
of `a` at most `2 ^ 969` in absolute value): the bound of `abs_trsm_residual_le` with
`ε = 2 ^ (-45)` and `δ = 2 ^ (-1068) (1 + ‖a‖)`. -/
theorem abs_trsm_divGfortran_residual_le (α b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) (mulTextbook α b)) a).isFinite) :
    |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex).re| +
      |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex).im| ≤
      (1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 4) - 1) *
          ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 3) * (ps.length + 2) * 2 ^ (-1075 : Int)) +
        2 ^ (-45 : Int) * ((1 + 2 ^ (-53 : Int)) ^ 2 *
            ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-53 : Int)) * 2 ^ (-1075 : Int)) +
        2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsm_residual_le α b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the solution scaled last and a non-unit diagonal, as the
reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` (parts of
`a` at most `2 ^ 969` in absolute value) and then multiplying by `α`: the bound of
`abs_trsmRightT_residual_le` with `ε = 2 ^ (-45)` and `δ = 2 ^ (-1068) (1 + ‖a‖)`. -/
theorem abs_trsmRightT_divGfortran_residual_le (α b a : ComplexFloat)
    (ps : List (ComplexFloat × ComplexFloat))
    (h : (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hre : |a.re.toReal| ≤ 2 ^ (969 : Int)) (him : |a.im.toReal| ≤ 2 ^ (969 : Int))
    (hy : (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
      t - mulTextbook p.1 p.2) b) a)).isFinite) :
    |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex).re| +
      |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat × ComplexFloat) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat × ComplexFloat) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex).im| ≤
      (|α.re.toReal| + |α.im.toReal|) * ((2 * (1 + 2 ^ (-53 : Int)) ^ 2 - 1) *
          ((1 + 2 ^ (-45 : Int)) * (2 * ((1 + 2 ^ (-53 : Int)) ^ (ps.length + 2) - 1) *
              (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
                (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
              4 * (1 + 2 ^ (-53 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-1075 : Int)) +
            2 ^ (-45 : Int) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
            2 ^ (-1068 : Int) * (1 + |a.re.toReal| + |a.im.toReal|)) +
          2 * ((1 + 2 ^ (-53 : Int)) ^ 2 - 1) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum)) +
        4 * (1 + 2 ^ (-53 : Int)) * (|a.re.toReal| + |a.im.toReal|) * 2 ^ (-1075 : Int) := by
  have hq := (abs_mulTextbook_sub_le α _ hy).2.1
  refine abs_trsmRightT_residual_le α b a _ ps (by positivity) h ?_ hy
  have := abs_divGfortran_residual_le _ a ha ha0 hre him hq
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

end ComplexFloat
