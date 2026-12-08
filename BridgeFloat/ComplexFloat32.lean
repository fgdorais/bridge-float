/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexFloat.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32
public import BridgeFloat.Real.TwoProd
public import BatteriesComplexFloat.ComplexFloat32.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `ComplexFloat32` and the complex numbers

`ComplexFloat32.toComplex` is the complex value of a finite `ComplexFloat32`. With `u = 2 ^ (-24)`:

* negation and conjugation are exact;
* each part of a sum or difference has relative error at most `u`;
* each part of a product, computed with the rounding errors of its two products recovered by
  `fma`, has relative error at most `2 u + u ^ 2`, plus a second-order term
  `2 u ^ 2 (1 + u) (|p| + |q|)` where `p` and `q` are the two exact products in that part. This
  holds when each exact product is zero or at least `2 ^ (-102)` in absolute value (so that
  its rounding error is exact) and the recovered error terms are finite.
-/

public section

namespace ComplexFloat32

open BridgeFloat Float.Model.UnpackedFloat

/-- The complex value of a `ComplexFloat32`: the values of its parts. -/
noncomputable def toComplex (z : ComplexFloat32) : ℂ := ⟨z.re.toReal, z.im.toReal⟩

@[simp] theorem toComplex_re (z : ComplexFloat32) : z.toComplex.re = z.re.toReal := by
  simp [toComplex]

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

/-- An infinite factor never gives a finite product. -/
theorem isFinite_inf_mul (v : Float32) : (Float32.inf * v).isFinite = false := by
  cases h : (Float32.inf * v).isFinite
  · rfl
  · have := (Float32.isFinite_of_isFinite_mul h).1
    revert this; decide

/-- A finite product is the compensated textbook formula: the recovery of infinities does not
apply. -/
theorem mul_eq_of_isFinite (z w : ComplexFloat32) (h : (z * w).isFinite) :
    z * w = ⟨(if (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im).isFinite &&
        (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im) != 0 then
        z.re * w.re - z.im * w.im + (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im)
        else z.re * w.re - z.im * w.im),
      (if (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re).isFinite &&
        (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re) != 0 then
        z.re * w.im + z.im * w.re + (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re)
        else z.re * w.im + z.im * w.re)⟩ := by
  revert h
  show (ComplexFloat32.mul z w).isFinite = true → ComplexFloat32.mul z w = _
  intro h
  simp only [ComplexFloat32.mul] at h ⊢
  generalize (if (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im).isFinite &&
        (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im) != 0 then
        z.re * w.re - z.im * w.im + (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im)
        else z.re * w.re - z.im * w.im) = X at h ⊢
  generalize (if (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re).isFinite &&
        (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re) != 0 then
        z.re * w.im + z.im * w.re + (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re)
        else z.re * w.im + z.im * w.re) = Y at h ⊢
  by_cases hc : (X.isNaN && Y.isNaN) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h ⊢
    split at h
    · simp only [isFinite, isFinite_inf_mul, Bool.false_and] at h; exact absurd h (by decide)
    · rename_i hd; rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- The rounding error of a product, recovered by `mulErr`, when the exact product is zero or at
least `2 ^ (-102)`: `mulErr x y = x * y - fl(x * y)`, and `fl(x * y)` has relative error at
most `2 ^ (-24)`. -/
theorem toReal_mulErr {x y : Float32} (h : (Float32.mulErr x y).isFinite)
    (hxy : x.toReal * y.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |x.toReal * y.toReal|) :
    (Float32.mulErr x y).toReal = x.toReal * y.toReal - (x * y).toReal ∧
    |(Float32.mulErr x y).toReal| ≤ 2 ^ (-24 : Int) * |x.toReal * y.toReal| := by
  have he : (Float32.mulErr x y).toReal = x.toReal * y.toReal - (x * y).toReal :=
    Float32.toReal_fma_neg_mul h hxy
  refine ⟨he, ?_⟩
  have hf : (x * y).isFinite := by
    have := (Float32.abs_toReal_fma_sub_le x y (-(x * y)) h).2.2.1
    rwa [Float32.isFinite_neg] at this
  rw [he]
  rcases hxy with h0 | hxy
  · rw [Float32.toReal_mul_of_representable hf (by rw [h0]; exact representable_zero _), h0]
    simp
  · rcases (Float32.abs_toReal_mul_sub_le x y hf).2.2 with hr | ha
    · rwa [abs_sub_comm]
    · rw [abs_sub_comm]
      refine ha.trans ?_
      calc (2 : ℝ) ^ (-150 : Int) ≤ 2 ^ (-24 + -102 : Int) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ (-24 : Int) * 2 ^ (-102 : Int) := zpow_add₀ (by norm_num) _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)

/-- The real part of a product: `fl(fl(a c - b d) + fl(mulErr a c - mulErr b d))`, where the
correction is skipped when it is zero, approximates `a c - b d` with relative error at most
`2 u + u ^ 2` plus `2 u ^ 2 (1 + u) (|a c| + |b d|)`, `u = 2 ^ (-24)`. -/
theorem abs_compensated_sub_sub_le (a c b d : Float32)
    (hE : (Float32.mulErr a c - Float32.mulErr b d).isFinite)
    (h : (if (Float32.mulErr a c - Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c - Float32.mulErr b d) != 0 then
        a * c - b * d + (Float32.mulErr a c - Float32.mulErr b d) else a * c - b * d).isFinite)
    (hac : a.toReal * c.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |a.toReal * c.toReal|)
    (hbd : b.toReal * d.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |b.toReal * d.toReal|) :
    |(if (Float32.mulErr a c - Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c - Float32.mulErr b d) != 0 then
        a * c - b * d + (Float32.mulErr a c - Float32.mulErr b d) else a * c - b * d).toReal -
      (a.toReal * c.toReal - b.toReal * d.toReal)| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) *
          |a.toReal * c.toReal - b.toReal * d.toReal| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) *
          (|a.toReal * c.toReal| + |b.toReal * d.toReal|) := by
  obtain ⟨h1, h2, ht⟩ := Float32.abs_toReal_sub_sub_le _ _ hE
  obtain ⟨he1, hb1⟩ := toReal_mulErr h1 hac
  obtain ⟨he2, hb2⟩ := toReal_mulErr h2 hbd
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hS : (a * c - b * d).isFinite := by
    by_cases hc : ((Float32.mulErr a c - Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c - Float32.mulErr b d) != 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      exact (Float32.abs_toReal_add_sub_le _ _ h).1
    · rwa [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  have hs := (Float32.abs_toReal_sub_sub_le _ _ hS).2.2
  by_cases hc : ((Float32.mulErr a c - Float32.mulErr b d).isFinite &&
      (Float32.mulErr a c - Float32.mulErr b d) != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h ⊢
    have hx := (Float32.abs_toReal_add_sub_le _ _ h).2.2
    exact abs_compensated_sub_le hu (by linarith) (by linarith) hb1 hb2 hs ht hx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have h0 : ((Float32.mulErr a c - Float32.mulErr b d) == 0) = true := by
      simpa [hE, bne] using hc
    have hE0 := (Float32.beq_zero_iff hE).1 h0
    rw [hE0] at ht
    refine abs_compensated_sub_le (t := 0) hu (by linarith) (by linarith) hb1 hb2 hs ht ?_
    simp only [add_zero, sub_self, abs_zero]; positivity

/-- The imaginary part of a product: `fl(fl(a d + b c) + fl(mulErr a d + mulErr b c))`, as for
`abs_compensated_sub_sub_le`. -/
theorem abs_compensated_add_sub_le (a c b d : Float32)
    (hE : (Float32.mulErr a c + Float32.mulErr b d).isFinite)
    (h : (if (Float32.mulErr a c + Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c + Float32.mulErr b d) != 0 then
        a * c + b * d + (Float32.mulErr a c + Float32.mulErr b d) else a * c + b * d).isFinite)
    (hac : a.toReal * c.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |a.toReal * c.toReal|)
    (hbd : b.toReal * d.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |b.toReal * d.toReal|) :
    |(if (Float32.mulErr a c + Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c + Float32.mulErr b d) != 0 then
        a * c + b * d + (Float32.mulErr a c + Float32.mulErr b d) else a * c + b * d).toReal -
      (a.toReal * c.toReal + b.toReal * d.toReal)| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) *
          |a.toReal * c.toReal + b.toReal * d.toReal| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) *
          (|a.toReal * c.toReal| + |b.toReal * d.toReal|) := by
  obtain ⟨h1, h2, ht⟩ := Float32.abs_toReal_add_sub_le _ _ hE
  obtain ⟨he1, hb1⟩ := toReal_mulErr h1 hac
  obtain ⟨he2, hb2⟩ := toReal_mulErr h2 hbd
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hS : (a * c + b * d).isFinite := by
    by_cases hc : ((Float32.mulErr a c + Float32.mulErr b d).isFinite &&
        (Float32.mulErr a c + Float32.mulErr b d) != 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      exact (Float32.abs_toReal_add_sub_le _ _ h).1
    · rwa [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  have hs := (Float32.abs_toReal_add_sub_le _ _ hS).2.2
  by_cases hc : ((Float32.mulErr a c + Float32.mulErr b d).isFinite &&
      (Float32.mulErr a c + Float32.mulErr b d) != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h ⊢
    have hx := (Float32.abs_toReal_add_sub_le _ _ h).2.2
    exact abs_compensated_add_le hu (by linarith) (by linarith) hb1 hb2 hs ht hx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have h0 : ((Float32.mulErr a c + Float32.mulErr b d) == 0) = true := by
      simpa [hE, bne] using hc
    have hE0 := (Float32.beq_zero_iff hE).1 h0
    rw [hE0] at ht
    refine abs_compensated_add_le (t := 0) hu (by linarith) (by linarith) hb1 hb2 hs ht ?_
    simp only [add_zero, sub_self, abs_zero]; positivity

/-- Error bound for `*`: if `z * w` is finite, the four exact products `z.re * w.re`,
`z.im * w.im`, `z.re * w.im`, `z.im * w.re` are each zero or at least `2 ^ (-102)` in
absolute value, and the two recovered error terms are finite, then each part of the product has
relative error at most `2 u + u ^ 2` plus `2 u ^ 2 (1 + u)` times the sum of the absolute values
of its two exact products, `u = 2 ^ (-24)`. -/
theorem abs_mul_sub_le (z w : ComplexFloat32) (h : (z * w).isFinite)
    (hre : (Float32.mulErr z.re w.re - Float32.mulErr z.im w.im).isFinite)
    (him : (Float32.mulErr z.re w.im + Float32.mulErr z.im w.re).isFinite)
    (h₁ : z.re.toReal * w.re.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.re.toReal * w.re.toReal|)
    (h₂ : z.im.toReal * w.im.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.im.toReal * w.im.toReal|)
    (h₃ : z.re.toReal * w.im.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.re.toReal * w.im.toReal|)
    (h₄ : z.im.toReal * w.re.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.im.toReal * w.re.toReal|) :
    |(z * w).toComplex.re - (z.toComplex * w.toComplex).re| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) * |(z.toComplex * w.toComplex).re| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) *
          (|z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal|) ∧
    |(z * w).toComplex.im - (z.toComplex * w.toComplex).im| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) * |(z.toComplex * w.toComplex).im| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) *
          (|z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal|) := by
  have hf := (isFinite_iff _).1 h
  rw [mul_eq_of_isFinite z w h] at hf ⊢
  simp only [toComplex_re, toComplex_im, Complex.mul_re, Complex.mul_im]
  exact ⟨abs_compensated_sub_sub_le _ _ _ _ hre hf.1 h₁ h₂,
    abs_compensated_add_sub_le _ _ _ _ him hf.2 h₃ h₄⟩

end ComplexFloat32
