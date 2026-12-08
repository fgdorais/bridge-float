/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexFloat.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Scalar32
public import BridgeFloat.Real.TwoProd
public import BridgeFloat.Real.Quotient
public import BatteriesComplexFloat.ComplexFloat32.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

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

/-- Error bound for `dotFma p q r s`, Kahan's algorithm for `p q + r s`: relative error at most
`2 u + u ^ 2`, up to a term `u ^ 2 (1 + u) |r s|` and an absolute term below `5 η`. -/
theorem abs_dotFma_sub_le (p q r s : Float32) (h : (dotFma p q r s).isFinite) :
    |(dotFma p q r s).toReal - (p.toReal * q.toReal + r.toReal * s.toReal)| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) * |p.toReal * q.toReal + r.toReal * s.toReal| +
        (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |r.toReal * s.toReal| +
        (1 + 2 ^ (-24 : Int)) * (4 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  simp only [dotFma] at h ⊢
  obtain ⟨hf, he, hx⟩ := Float32.abs_toReal_sub_sub_le _ _ h
  obtain ⟨-, -, hw, hf'⟩ := Float32.abs_toReal_fma_sub_le _ _ _ hf
  obtain ⟨-, -, hw'⟩ := Float32.abs_toReal_mul_sub_le _ _ hw
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  refine (abs_kahan_sub_le hu (Float32.abs_toReal_fma_neg_left_mul_sub_le he)
    (abs_le_add_of_or hu hη hw') (abs_le_add_of_or hu hη hf') hx).trans (le_of_eq ?_)
  ring

/-- `divScaled n d s` is `n / d * 2 ^ s` with relative error at most `2 u + u ^ 2` or absolute
error at most `2 ^ (-149)`. -/
theorem abs_divScaled_sub_le {n d : Float32} {s : Int} (h : (divScaled n d s).isFinite)
    (hd : d.isFinite) (hd0 : d.toReal ≠ 0) :
    |(divScaled n d s).toReal - n.toReal / d.toReal * 2 ^ s| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) * |n.toReal / d.toReal * 2 ^ s| +
        2 ^ (-149 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-149 : Int) := by positivity
  have hX := abs_nonneg (n.toReal / d.toReal * 2 ^ s)
  obtain ⟨ed, hed⟩ := Float32.exists_exponent?_eq_some hd hd0
  obtain ⟨-, hdl, hdh⟩ := Float32.exponent?_eq_some hed
  cases hen : n.exponent? with
  | none =>
    simp only [divScaled, hen, hed] at h ⊢
    have hq := Float32.isFinite_of_isFinite_ldexp h
    have hn := (Float32.abs_toReal_div_sub_le n d hq hd).1
    have hn0 : n.toReal = 0 := (Float32.exponent?_eq_none_iff.1 hen).resolve_left (by simp [hn])
    have hq0 := Float32.toReal_div_of_toReal_eq_zero hq hd hn0
    rw [hn0, zero_div, zero_mul, sub_zero, abs_zero, mul_zero, zero_add]
    rcases Float32.abs_toReal_ldexp_sub_le h with h' | h' <;>
      simp only [hq0, zero_mul, sub_zero, abs_zero, mul_zero] at h' <;> linarith
  | some en =>
    simp only [divScaled, hen, hed] at h ⊢
    obtain ⟨hn, hnl, hnh⟩ := Float32.exponent?_eq_some hen
    -- the operands scaled to `[1, 2)`
    have hscale : ∀ {x : Float32} {e : Int}, 2 ^ e ≤ |x.toReal| → |x.toReal| < 2 ^ (e + 1) →
        1 ≤ |x.toReal * 2 ^ (-e)| ∧ |x.toReal * 2 ^ (-e)| < 2 := fun {x e} hl hh => by
      rw [abs_mul_two_zpow]
      have hp : (0 : ℝ) < 2 ^ (-e) := zpow_pos (by norm_num) _
      have h₁ : (2 : ℝ) ^ e * 2 ^ (-e) = 1 := by rw [two_zpow_mul_two_zpow]; simp
      have h₂ : (2 : ℝ) ^ (e + 1) * 2 ^ (-e) = 2 := by rw [two_zpow_mul_two_zpow]; norm_num
      constructor
      · calc (1 : ℝ) = 2 ^ e * 2 ^ (-e) := h₁.symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hl hp.le
      · calc |x.toReal| * 2 ^ (-e) < 2 ^ (e + 1) * 2 ^ (-e) := mul_lt_mul_of_pos_right hh hp
          _ = 2 := h₂
    have hfin : ∀ {x : Float32} {e : Int}, x.isFinite → 2 ^ e ≤ |x.toReal| →
        |x.toReal| < 2 ^ (e + 1) → (Float32.ldexp x (-e)).isFinite ∧
          (Float32.ldexp x (-e)).toReal = x.toReal * 2 ^ (-e) := fun {x e} hx hl hh => by
      obtain ⟨h₁, h₂⟩ := hscale hl hh
      have h2 : (2 : ℝ) ≤ 2 ^ (127 : Int) := by
        calc (2 : ℝ) = 2 ^ (1 : Int) := by norm_num
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hf := Float32.isFinite_ldexp hx (h₂.le.trans h2)
      have h1 : (2 : ℝ) ^ (-126 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      exact ⟨hf, Float32.toReal_ldexp hf (.inr (h1.trans h₁))⟩
    obtain ⟨hn1, en1⟩ := hfin hn hnl hnh
    obtain ⟨hd1, ed1⟩ := hfin hd hdl hdh
    obtain ⟨hN1, hN2⟩ := hscale hnl hnh
    obtain ⟨hD1, hD2⟩ := hscale hdl hdh
    have hq := Float32.isFinite_of_isFinite_ldexp h
    obtain ⟨-, -, hqd⟩ := Float32.abs_toReal_div_sub_le _ _ hq hd1
    rw [en1, ed1] at hqd
    have hr := Float32.abs_toReal_ldexp_sub_le h
    generalize ((Float32.ldexp n (-en)) / (Float32.ldexp d (-ed))).toReal = q at hqd hr
    have hv : n.toReal * 2 ^ (-en) / (d.toReal * 2 ^ (-ed)) * 2 ^ (en - ed + s) =
        n.toReal / d.toReal * 2 ^ s := by
      have h₁ : (2 : ℝ) ^ (en - ed + s) = 2 ^ en * 2 ^ (-ed) * 2 ^ s := by
        rw [two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]; ring_nf
      have h₂ : (2 : ℝ) ^ (-en) * 2 ^ en = 1 := by rw [two_zpow_mul_two_zpow]; simp
      have h₃ : (2 : ℝ) ^ (-ed) ≠ 0 := (zpow_pos (by norm_num) _).ne'
      rw [h₁]
      field_simp
      rw [mul_assoc, h₂, mul_one]
    have hvl : 1 / 2 ≤ |n.toReal * 2 ^ (-en) / (d.toReal * 2 ^ (-ed))| := by
      rw [abs_div]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < |d.toReal * 2 ^ (-ed)|)]
      linarith
    generalize n.toReal * 2 ^ (-en) / (d.toReal * 2 ^ (-ed)) = v at hqd hv hvl
    have hqv : |q - v| ≤ 2 ^ (-24 : Int) * |v| := by
      rcases hqd with hqd | hqd
      · exact hqd
      · refine hqd.trans ?_
        calc (2 : ℝ) ^ (-150 : Int) = 2 ^ (-24 : Int) * 2 ^ (-126 : Int) := by
              rw [two_zpow_mul_two_zpow]; norm_num
          _ ≤ 2 ^ (-24 : Int) * (1 / 2) := by
              gcongr
              rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ _ := by gcongr
    have hK : (0 : ℝ) < 2 ^ (en - ed + s) := zpow_pos (by norm_num) _
    have h₁ : |q * 2 ^ (en - ed + s) - n.toReal / d.toReal * 2 ^ s| ≤
        2 ^ (-24 : Int) * |n.toReal / d.toReal * 2 ^ s| := by
      rw [← hv, ← sub_mul, abs_mul_two_zpow, abs_mul_two_zpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqv hK.le
    have h₂ : |q * 2 ^ (en - ed + s)| ≤
        (1 + 2 ^ (-24 : Int)) * |n.toReal / d.toReal * 2 ^ s| := by
      have := abs_add_le (n.toReal / d.toReal * 2 ^ s)
        (q * 2 ^ (en - ed + s) - n.toReal / d.toReal * 2 ^ s)
      rw [add_sub_cancel] at this
      linarith
    have h₃ := abs_sub_le (Float32.ldexp (Float32.ldexp n (-en) / Float32.ldexp d (-ed))
      (en - ed + s)).toReal (q * 2 ^ (en - ed + s)) (n.toReal / d.toReal * 2 ^ s)
    rcases hr with hr | hr
    · have := mul_le_mul_of_nonneg_left h₂ hu
      nlinarith
    · nlinarith

/-- The scaling step of `ComplexFloat32.div`: `u` and `v` scaled by `2 ^ (-j)` so that the larger
one is in `[2 ^ 61, 2 ^ 62)`, each within `2 ^ (-149)`; both unchanged when zero. -/
theorem scale_spec {u v : Float32} (hu : u.isFinite) (hv : v.isFinite) :
    let T := match (u.abs.maximum v.abs).exponent? with
      | some k => (u.ldexp (61 - k), v.ldexp (61 - k), k - 61)
      | none => (u, v, 0)
    T.1.isFinite ∧ T.2.1.isFinite ∧
      |T.1.toReal - u.toReal * 2 ^ (-T.2.2)| ≤ 2 ^ (-149 : Int) ∧
      |T.2.1.toReal - v.toReal * 2 ^ (-T.2.2)| ≤ 2 ^ (-149 : Int) ∧
      |u.toReal * 2 ^ (-T.2.2)| < 2 ^ (62 : Int) ∧ |v.toReal * 2 ^ (-T.2.2)| < 2 ^ (62 : Int) ∧
      ((u.toReal = 0 ∧ v.toReal = 0 ∧ T.1.toReal = 0 ∧ T.2.1.toReal = 0) ∨
        2 ^ (61 : Int) ≤ max |u.toReal * 2 ^ (-T.2.2)| |v.toReal * 2 ^ (-T.2.2)|) := by
  intro T
  have hm := Float32.toReal_maximum ((Float32.isFinite_abs u).trans hu) ((Float32.isFinite_abs v).trans hv)
  rw [Float32.toReal_abs, Float32.toReal_abs] at hm
  have hmf := Float32.isFinite_maximum ((Float32.isFinite_abs u).trans hu) ((Float32.isFinite_abs v).trans hv)
  have hη : (0 : ℝ) ≤ 2 ^ (-149 : Int) := by positivity
  cases he : (u.abs.maximum v.abs).exponent? with
  | none =>
    have h0 := (Float32.exponent?_eq_none_iff.1 he).resolve_left (by simp [hmf])
    rw [hm] at h0
    have hu0 : u.toReal = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _))
    have hv0 : v.toReal = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _))
    simp only [T, he, hu0, hv0, zero_mul, sub_zero, abs_zero, true_and]
    exact ⟨hu, hv, hη, hη, by positivity, by positivity, .inl trivial⟩
  | some k =>
    obtain ⟨-, hkl, hkh⟩ := Float32.exponent?_eq_some he
    rw [hm, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hkl hkh
    simp only [T, he, neg_sub]
    have hp : (0 : ℝ) < 2 ^ (61 - k) := zpow_pos (by norm_num) _
    have h₁ : (2 : ℝ) ^ k * 2 ^ (61 - k) = 2 ^ (61 : Int) := by
      rw [two_zpow_mul_two_zpow]; congr 1; ring
    have h₂ : (2 : ℝ) ^ (k + 1) * 2 ^ (61 - k) = 2 ^ (62 : Int) := by
      rw [two_zpow_mul_two_zpow]; congr 1; ring
    have hlt : ∀ y : Float32, |y.toReal| ≤ max |u.toReal| |v.toReal| →
        |y.toReal * 2 ^ (61 - k)| < 2 ^ (62 : Int) := fun y hy => by
      rw [abs_mul_two_zpow, ← h₂]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hy hkh) hp
    have hfin : ∀ y : Float32, y.isFinite → |y.toReal| ≤ max |u.toReal| |v.toReal| →
        (y.ldexp (61 - k)).isFinite := fun y hy hy' => by
      refine Float32.isFinite_ldexp hy ((hlt y hy').le.trans ?_)
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hfu := hfin u hu (le_max_left _ _)
    have hfv := hfin v hv (le_max_right _ _)
    refine ⟨hfu, hfv, Float32.abs_toReal_ldexp_sub_le' hfu, Float32.abs_toReal_ldexp_sub_le' hfv,
      hlt u (le_max_left _ _), hlt v (le_max_right _ _), .inr ?_⟩
    rw [abs_mul_two_zpow, abs_mul_two_zpow, ← max_mul_of_nonneg _ _ hp.le, ← h₁]
    exact mul_le_mul_of_nonneg_right hkl hp.le


end ComplexFloat32
