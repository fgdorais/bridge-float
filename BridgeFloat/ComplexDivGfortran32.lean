/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.ComplexTrsm32
public import BridgeFloat.Convert
public import BridgeFloat.Real.TextbookDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complex division of gfortran in single precision

gfortran compiles a single-precision complex division to a call of `__divsc3` of libgcc, so the
reference BLAS divides as this function does. Unlike `__divdc3` (see `ComplexFloat.divGfortran`),
`__divsc3` converts its operands to `Float`, computes the textbook quotient
`((a c + b d) / (c ^ 2 + d ^ 2), (b c - a d) / (c ^ 2 + d ^ 2))` there, rounds it to `Float32`, and
then recovers infinities and zeros that came out as `NaN + NaN * I`, in `Float32`.
`ComplexFloat32.divGfortran` is this function, with the same operations in the same order.

The main result is a backward error bound: if `w ≠ 0` is finite and `q = divGfortran z w` is
finite, then `‖w q - z‖ ≤ 2 ^ (-22) ‖z‖ + 2 ^ (-148) ‖w‖`, where `‖z‖ = |z.re| + |z.im|`. No range
hypothesis is needed: the products are exact in `Float` and nothing overflows there.

Core's conversions between `Float32` and `Float` are opaque in this toolchain, so
`divGfortran` uses the copies `Float32.toFloat'` and `Float.toFloat32'` of their definitions in
core's development branch (see `BridgeFloat.Convert`). Until a release of core has these
definitions, the results here are about the modelled conversions, not core's.
-/

public section

namespace ComplexFloat32

/-- The quotient `z / w` that gfortran compiles, by `__divsc3` of libgcc: the textbook quotient,
computed in `Float` and rounded to `Float32`, and then, when both of its parts are `NaN`, the
recovery of infinities and zeros of `__divdc3`, in `Float32`. -/
@[expose] def divGfortran (z w : ComplexFloat32) : ComplexFloat32 :=
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  let ad := a.toFloat'
  let bd := b.toFloat'
  let cd := c.toFloat'
  let dd := d.toFloat'
  let denom := cd * cd + dd * dd
  let x := ((ad * cd + bd * dd) / denom).toFloat32'
  let y := ((bd * cd - ad * dd) / denom).toFloat32'
  let inf : Float32 := 1 / 0
  if x.isNaN && y.isNaN then
    if c == 0 && d == 0 && (!a.isNaN || !b.isNaN) then
      ⟨Float32.copySign inf c * a, Float32.copySign inf c * b⟩
    else if (a.isInf || b.isInf) && c.isFinite && d.isFinite then
      let a := Float32.copySign (if a.isInf then 1 else 0) a
      let b := Float32.copySign (if b.isInf then 1 else 0) b
      ⟨inf * (a * c + b * d), inf * (b * c - a * d)⟩
    else if (c.isInf || d.isInf) && a.isFinite && b.isFinite then
      let c := Float32.copySign (if c.isInf then 1 else 0) c
      let d := Float32.copySign (if d.isInf then 1 else 0) d
      ⟨0 * (a * c + b * d), 0 * (b * c - a * d)⟩
    else ⟨x, y⟩
  else ⟨x, y⟩

/-- The infinity of `divGfortran` is `Float32.inf`. -/
theorem one_div_zero : (1 : Float32) / 0 = Float32.inf := by decide

/-- For a finite non-zero divisor, a finite quotient is the textbook quotient: the recovery of
infinities does not apply. -/
theorem divGfortran_eq {z w : ComplexFloat32} (hw : w.isFinite)
    (hw0 : w.re.toReal ≠ 0 ∨ w.im.toReal ≠ 0) (h : (divGfortran z w).isFinite) :
    divGfortran z w =
      ⟨((z.re.toFloat' * w.re.toFloat' + z.im.toFloat' * w.im.toFloat') /
          (w.re.toFloat' * w.re.toFloat' + w.im.toFloat' * w.im.toFloat')).toFloat32',
        ((z.im.toFloat' * w.re.toFloat' - z.re.toFloat' * w.im.toFloat') /
          (w.re.toFloat' * w.re.toFloat' + w.im.toFloat' * w.im.toFloat')).toFloat32'⟩ := by
  obtain ⟨hc, hd⟩ := (isFinite_iff w).1 hw
  have hc0 : ¬ ((w.re == 0) = true ∧ (w.im == 0) = true) := by
    rw [Float32.beq_zero_iff hc, Float32.beq_zero_iff hd]
    rintro ⟨h1, h2⟩; rcases hw0 with h0 | h0 <;> contradiction
  have hci := ((Float32.isFinite_iff _).1 hc).2
  have hdi := ((Float32.isFinite_iff _).1 hd).2
  unfold divGfortran at h ⊢
  dsimp only at h ⊢
  rw [isFinite_iff] at h
  split at h
  · rename_i hn
    exfalso
    split at h
    · rename_i h1; simp only [Bool.and_eq_true] at h1; exact hc0 h1.1
    · split at h
      · simp only [one_div_zero, isFinite_inf_mul] at h; exact absurd h.1 (by simp)
      · split at h
        · rename_i h3; simp [hci, hdi] at h3
        · simp only [Bool.and_eq_true] at hn
          have := ((Float32.isFinite_iff _).1 h.1).1; rw [hn.1] at this; exact absurd this (by simp)
  · rename_i hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]

/-- The numerator `a c + b d`, computed in `Float`, has relative error at most `2 ^ (-53)`: the
products are exact. -/
theorem abs_num_add_sub_le {a b c d : Float32}
    (h : (a.toFloat' * c.toFloat' + b.toFloat' * d.toFloat').isFinite) :
    |(a.toFloat' * c.toFloat' + b.toFloat' * d.toFloat').toReal -
        (a.toReal * c.toReal + b.toReal * d.toReal)| ≤
      2 ^ (-53 : Int) * |a.toReal * c.toReal + b.toReal * d.toReal| := by
  obtain ⟨h1, h2, herr⟩ := Float.abs_toReal_add_sub_le _ _ h
  rwa [Float32.toReal_mul_toFloat' h1, Float32.toReal_mul_toFloat' h2] at herr

/-- The numerator `b c - a d`, computed in `Float`, has relative error at most `2 ^ (-53)`: the
products are exact. -/
theorem abs_num_sub_sub_le {a b c d : Float32}
    (h : (b.toFloat' * c.toFloat' - a.toFloat' * d.toFloat').isFinite) :
    |(b.toFloat' * c.toFloat' - a.toFloat' * d.toFloat').toReal -
        (b.toReal * c.toReal - a.toReal * d.toReal)| ≤
      2 ^ (-53 : Int) * |b.toReal * c.toReal - a.toReal * d.toReal| := by
  obtain ⟨h1, h2, herr⟩ := Float.abs_toReal_sub_sub_le _ _ h
  rwa [Float32.toReal_mul_toFloat' h1, Float32.toReal_mul_toFloat' h2] at herr

/-- The denominator `c ^ 2 + d ^ 2` of finite `c` and `d`, computed in `Float`, is finite and has
relative error at most `2 ^ (-53)`. -/
theorem den_bounds {c d : Float32} (hc : c.isFinite) (hd : d.isFinite) :
    (c.toFloat' * c.toFloat' + d.toFloat' * d.toFloat').isFinite ∧
    |(c.toFloat' * c.toFloat' + d.toFloat' * d.toFloat').toReal -
        (c.toReal * c.toReal + d.toReal * d.toReal)| ≤
      2 ^ (-53 : Int) * |c.toReal * c.toReal + d.toReal * d.toReal| := by
  have h1 := Float32.isFinite_mul_toFloat' hc hc
  have h2 := Float32.isFinite_mul_toFloat' hd hd
  have hf : (c.toFloat' * c.toFloat' + d.toFloat' * d.toFloat').isFinite := by
    refine Float.isFinite_add_of_abs_le h1 h2 ?_
    rw [Float32.toReal_mul_toFloat' h1, Float32.toReal_mul_toFloat' h2]
    have hc2 : |c.toReal * c.toReal| ≤ 2 ^ (1022 : Int) := by
      rw [abs_mul]
      have := Float32.abs_toReal_lt c
      have e : (2 : ℝ) ^ (128 : Int) * 2 ^ (128 : Int) ≤ 2 ^ (1022 : Int) := by
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact (mul_le_mul this.le this.le (abs_nonneg _) (by positivity)).trans e
    have hd2 : |d.toReal * d.toReal| ≤ 2 ^ (1022 : Int) := by
      rw [abs_mul]
      have := Float32.abs_toReal_lt d
      have e : (2 : ℝ) ^ (128 : Int) * 2 ^ (128 : Int) ≤ 2 ^ (1022 : Int) := by
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact (mul_le_mul this.le this.le (abs_nonneg _) (by positivity)).trans e
    have e2 : (2 : ℝ) ^ (1022 : Int) + 2 ^ (1022 : Int) = 2 ^ (1023 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
    calc _ ≤ |c.toReal * c.toReal| + |d.toReal * d.toReal| := abs_add_le _ _
      _ ≤ 2 ^ (1022 : Int) + 2 ^ (1022 : Int) := add_le_add hc2 hd2
      _ = _ := e2
  exact ⟨hf, abs_num_add_sub_le hf⟩

/-- A part of `divGfortran`, `fl₃₂(fl₆₄(N / D'))` with `N` within `2 ^ (-53) |P|` of `P` and
`D'` the computed `c ^ 2 + d ^ 2`, is within `2 ^ (-23) |X| + 2 ^ (-149)` of
`X = P / (c ^ 2 + d ^ 2)`. -/
theorem abs_part_sub_le {N : Float} {c d : Float32} {P : ℝ} (hc : c.isFinite) (hd : d.isFinite)
    (hD : 0 < c.toReal * c.toReal + d.toReal * d.toReal)
    (h : (N / (c.toFloat' * c.toFloat' + d.toFloat' * d.toFloat')).toFloat32'.isFinite)
    (hN : N.isFinite → |N.toReal - P| ≤ 2 ^ (-53 : Int) * |P|) :
    |(N / (c.toFloat' * c.toFloat' + d.toFloat' * d.toFloat')).toFloat32'.toReal -
        P / (c.toReal * c.toReal + d.toReal * d.toReal)| ≤
      2 ^ (-23 : Int) * |P / (c.toReal * c.toReal + d.toReal * d.toReal)| + 2 ^ (-149 : Int) := by
  obtain ⟨hq, h4⟩ := Float.abs_toReal_toFloat32'_sub_le h
  obtain ⟨hDf, hDe⟩ := den_bounds hc hd
  obtain ⟨hNf, -, h3⟩ := Float.abs_toReal_div_sub_le _ _ hq hDf
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : Int) := by positivity
  have hv : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη₁ : (0 : ℝ) ≤ 2 ^ (-1075 : Int) := by positivity
  have hη₂ : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hu3 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 3 := by
    calc (2 : ℝ) ^ (-53 : Int) ≤ 2 ^ (-2 : Int) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1 / 3 := by norm_num
  have hv1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have key := BridgeFloat.abs_round_div_sub_le hD hu hu3 hv hv1 hη₁ (hN hNf) hDe
    (BridgeFloat.abs_le_add_of_or hu hη₁ h3) (BridgeFloat.abs_le_add_of_or hv hη₂ h4)
  have e1 : (2 : ℝ) ^ (-24 : Int) + 10 * 2 ^ (-53 : Int) ≤ 2 ^ (-23 : Int) := by
    have a1 : 10 * (2 : ℝ) ^ (-53 : Int) ≤ 2 ^ (-24 : Int) := by
      calc 10 * (2 : ℝ) ^ (-53 : Int) ≤ 2 ^ (4 : Int) * 2 ^ (-53 : Int) := by
            gcongr; norm_num
        _ = 2 ^ (-49 : Int) := by rw [← zpow_add₀ two_ne_zero]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ (-24 : Int) + 2 ^ (-24 : Int) = 2 ^ (-23 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
    calc _ ≤ (2 : ℝ) ^ (-24 : Int) + 2 ^ (-24 : Int) := add_le_add le_rfl a1
      _ = _ := a2
  have e2 : 2 * (2 : ℝ) ^ (-1075 : Int) + 2 ^ (-150 : Int) ≤ 2 ^ (-149 : Int) := by
    have a1 : 2 * (2 : ℝ) ^ (-1075 : Int) ≤ 2 ^ (-150 : Int) := by
      rw [← zpow_one_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ (-150 : Int) + 2 ^ (-150 : Int) = 2 ^ (-149 : Int) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
    calc _ ≤ (2 : ℝ) ^ (-150 : Int) + 2 ^ (-150 : Int) := add_le_add a1 le_rfl
      _ = _ := a2
  calc _ ≤ _ := key
    _ = (2 ^ (-24 : Int) + 10 * 2 ^ (-53 : Int)) *
          |P / (c.toReal * c.toReal + d.toReal * d.toReal)| +
        (2 * 2 ^ (-1075 : Int) + 2 ^ (-150 : Int)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right e1 (abs_nonneg _)) e2

/-- The backward error of `divGfortran`: if `w ≠ 0` is finite and `q = divGfortran z w` is finite,
then `‖w q - z‖ ≤ 2 ^ (-22) ‖z‖ + 2 ^ (-148) ‖w‖`, where `‖z‖ = |z.re| + |z.im|`. -/
theorem abs_divGfortran_residual_le (z w : ComplexFloat32) (hw : w.isFinite)
    (hw0 : w.re.toReal ≠ 0 ∨ w.im.toReal ≠ 0) (h : (divGfortran z w).isFinite) :
    |(w.toComplex * (divGfortran z w).toComplex - z.toComplex).re| +
      |(w.toComplex * (divGfortran z w).toComplex - z.toComplex).im| ≤
      2 ^ (-22 : Int) * (|z.re.toReal| + |z.im.toReal|) +
        2 ^ (-148 : Int) * (|w.re.toReal| + |w.im.toReal|) := by
  obtain ⟨hc, hd⟩ := (isFinite_iff w).1 hw
  have hD : 0 < w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal := by
    rcases hw0 with h0 | h0
    · have := mul_self_pos.2 h0; nlinarith [mul_self_nonneg w.im.toReal]
    · have := mul_self_pos.2 h0; nlinarith [mul_self_nonneg w.re.toReal]
  have hq := h
  rw [divGfortran_eq hw hw0 h] at hq ⊢
  obtain ⟨hx, hy⟩ := (isFinite_iff _).1 hq
  dsimp only at hx hy
  have kx := abs_part_sub_le hc hd hD hx (fun hN => abs_num_add_sub_le hN)
  have ky := abs_part_sub_le hc hd hD hy (fun hN => abs_num_sub_sub_le hN)
  have key := BridgeFloat.abs_textbook_residual_le hD (by positivity) kx ky
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im, toComplex_re,
    toComplex_im]
  have e : (2 : ℝ) * 2 ^ (-23 : Int) = 2 ^ (-22 : Int) := by
    rw [← zpow_one_add₀ two_ne_zero]; norm_num
  have e' : (2 : ℝ) * 2 ^ (-149 : Int) = 2 ^ (-148 : Int) := by
    rw [← zpow_one_add₀ two_ne_zero]; norm_num
  calc _ = _ := by ring_nf
    _ ≤ _ := key
    _ = _ := by rw [← e, ← e']; ring

/-- One element of single-precision complex `trsv` with a non-unit diagonal, as the reference
BLAS computes it, dividing by the diagonal element `a` with `divGfortran`: if
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` and `y = divGfortran z a` are finite, and `a`
is finite and non-zero, then
`‖b - ∑ xᵢ yᵢ - a y‖ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`,
where `ε = 2 ^ (-22)`, `δ = 2 ^ (-148) ‖a‖`, `C = ‖b‖ + ∑ ‖xᵢ‖ ‖yᵢ‖`, `pᵢ = (xᵢ, yᵢ)`,
`‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsv_divGfortran_residual_le (b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) b) a).isFinite) :
    |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a).toComplex).re| +
      |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a).toComplex).im| ≤
      (1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
        2 ^ (-22 : Int) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 ^ (-148 : Int) * (|a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsv_residual_le b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the right-hand side scaled first and a non-unit diagonal,
as the reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran`:
the bound of `abs_trsm_residual_le` with `ε = 2 ^ (-22)` and `δ = 2 ^ (-148) ‖a‖`. -/
theorem abs_trsm_divGfortran_residual_le (α b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      (mulTextbook α b)).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) (mulTextbook α b)) a).isFinite) :
    |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex).re| +
      |(α.toComplex * b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex *
          (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) (mulTextbook α b)) a).toComplex).im| ≤
      (1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) - 1) *
          ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) * (ps.length + 2) * 2 ^ (-150 : Int)) +
        2 ^ (-22 : Int) * ((1 + 2 ^ (-24 : Int)) ^ 2 *
            ((|α.re.toReal| + |α.im.toReal|) * (|b.re.toReal| + |b.im.toReal|) + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) +
        2 ^ (-148 : Int) * (|a.re.toReal| + |a.im.toReal|) := by
  refine abs_trsm_residual_le α b a _ ps (by positivity) h ?_
  have := abs_divGfortran_residual_le _ a ha ha0 hy
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

/-- One element of complex `trsm` with the solution scaled last and a non-unit diagonal, as the
reference BLAS computes it, dividing by the diagonal element `a` with `divGfortran` and
then multiplying by `α`: the bound of `abs_trsmRightT_residual_le` with `ε = 2 ^ (-22)` and
`δ = 2 ^ (-148) ‖a‖`. -/
theorem abs_trsmRightT_divGfortran_residual_le (α b a : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (ha : a.isFinite) (ha0 : a.re.toReal ≠ 0 ∨ a.im.toReal ≠ 0)
    (hy : (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t - mulTextbook p.1 p.2) b) a)).isFinite) :
    |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex).re| +
      |(α.toComplex * (b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum) - a.toComplex *
          (mulTextbook α (divGfortran (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
            t - mulTextbook p.1 p.2) b) a)).toComplex).im| ≤
      (|α.re.toReal| + |α.im.toReal|) * ((2 * (1 + 2 ^ (-24 : Int)) ^ 2 - 1) *
          ((1 + 2 ^ (-22 : Int)) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
              (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
                (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
              4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
            2 ^ (-22 : Int) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
              (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
            2 ^ (-148 : Int) * (|a.re.toReal| + |a.im.toReal|)) +
          2 * ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum)) +
        4 * (1 + 2 ^ (-24 : Int)) * (|a.re.toReal| + |a.im.toReal|) * 2 ^ (-150 : Int) := by
  have hq := (abs_mulTextbook_sub_le α _ hy).2.1
  refine abs_trsmRightT_residual_le α b a _ ps (by positivity) h ?_ hy
  have := abs_divGfortran_residual_le _ a ha ha0 hq
  simp only [toComplex_re, toComplex_im] at this ⊢
  exact this

end ComplexFloat32
