/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/ComplexFloat64/Basic.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.Float32.Scalar
public import BridgeFloat.Real.Rounding.TwoProd
public import BridgeFloat.Real.Complex.Quotient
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

/-- The norm `|z.re| + |z.im|` of a `ComplexFloat32`, in real numbers: `‖z.toComplex‖₁`. -/
scoped[BridgeFloat] notation (name := norm1ComplexFloat32) "‖" z "‖₁" =>
  |Float32.toReal (ComplexFloat32.re z)| + |Float32.toReal (ComplexFloat32.im z)|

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

/-- If `z * w` is finite, so are the four real products `z.re * w.re`, `z.im * w.im`,
`z.re * w.im` and `z.im * w.re`. -/
theorem isFinite_products_of_isFinite_mul {z w : ComplexFloat32} (h : (z * w).isFinite) :
    (z.re * w.re).isFinite ∧ (z.im * w.im).isFinite ∧ (z.re * w.im).isFinite ∧
      (z.im * w.re).isFinite := by
  have hf := (isFinite_iff _).1 h
  rw [mul_eq_of_isFinite z w h] at hf
  obtain ⟨h₁, h₂⟩ := hf
  dsimp only at h₁ h₂
  have k₁ : (z.re * w.re - z.im * w.im).isFinite := by
    split at h₁
    · exact (Float32.isFinite_of_isFinite_add h₁).1
    · exact h₁
  have k₂ : (z.re * w.im + z.im * w.re).isFinite := by
    split at h₂
    · exact (Float32.isFinite_of_isFinite_add h₂).1
    · exact h₂
  obtain ⟨p₁, p₂⟩ := Float32.isFinite_of_isFinite_sub k₁
  obtain ⟨p₃, p₄⟩ := Float32.isFinite_of_isFinite_add k₂
  exact ⟨p₁, p₂, p₃, p₄⟩

/-- Error bound for `*`: if `z * w` is finite, the four exact products `z.re * w.re`,
`z.im * w.im`, `z.re * w.im`, `z.im * w.re` are each zero or at least `2 ^ (-102)` in
absolute value, then each part of the product has relative error at most `2 u + u ^ 2` plus
`2 u ^ 2 (1 + u)` times the sum of the absolute values of its two exact products,
`u = 2 ^ (-24)`. -/
theorem abs_mul_sub_le (z w : ComplexFloat32) (h : (z * w).isFinite)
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
  obtain ⟨p₁, p₂, p₃, p₄⟩ := isFinite_products_of_isFinite_mul h
  have hre := Float32.isFinite_mulErr_sub_mulErr p₁ p₂
  have him := Float32.isFinite_mulErr_add_mulErr p₃ p₄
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
  obtain ⟨-, hdl, hdh⟩ := Float32.abs_toReal_of_exponent?_eq_some hed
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
    obtain ⟨hn, hnl, hnh⟩ := Float32.abs_toReal_of_exponent?_eq_some hen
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
    obtain ⟨-, hkl, hkh⟩ := Float32.abs_toReal_of_exponent?_eq_some he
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


/-- `dotFma p q r s` is zero when `p` and `r` are. -/
theorem toReal_dotFma_of_toReal_eq_zero {p q r s : Float32} (h : (dotFma p q r s).isFinite)
    (hp : p.toReal = 0) (hr : r.toReal = 0) : (dotFma p q r s).toReal = 0 := by
  have z : ∀ x : Float32, |x.toReal| ≤ 0 ∨ |x.toReal| ≤ 2 ^ (-150 : Int) → x.toReal = 0 :=
    fun x h => h.elim abs_nonpos_iff.1 Float32.toReal_eq_zero_of_abs_le
  simp only [dotFma] at h ⊢
  obtain ⟨hf, he, hx⟩ := Float32.abs_toReal_sub_sub_le _ _ h
  obtain ⟨-, -, hw, hf'⟩ := Float32.abs_toReal_fma_sub_le _ _ _ hf
  obtain ⟨-, -, hw'⟩ := Float32.abs_toReal_mul_sub_le _ _ hw
  simp only [hr, zero_mul, sub_zero, abs_zero, mul_zero] at hw'
  have hw0 := z _ hw'
  have he0 : (Float32.fma (-r) s (r * s)).toReal = 0 := by
    rw [Float32.toReal_fma_neg_left_mul he (.inl (by rw [hr, zero_mul])), hw0, hr, zero_mul,
      sub_zero]
  simp only [hp, hw0, zero_mul, add_zero, sub_zero, abs_zero, mul_zero] at hf'
  have hf0 := z _ hf'
  rw [hf0, he0, sub_zero, abs_zero, mul_zero, sub_zero] at hx
  exact abs_nonpos_iff.1 hx

/-- A finite `divScaled n d s` with a finite divisor has a finite numerator. -/
theorem isFinite_of_isFinite_divScaled {n d : Float32} {s : Int} (h : (divScaled n d s).isFinite)
    (hd : d.isFinite) : n.isFinite := by
  cases hen : n.exponent? with
  | none =>
    simp only [divScaled, hen] at h
    exact (Float32.abs_toReal_div_sub_le n d (Float32.isFinite_of_isFinite_ldexp h) hd).1
  | some en => exact (Float32.abs_toReal_of_exponent?_eq_some hen).1

/-- The denominator `c * c + d * d` of division has relative error at most `2 u + u ^ 2`, up to
`2 (1 + u) η`. -/
theorem abs_denom_sub_le {c d : Float32} (h : (c * c + d * d).isFinite) :
    |(c * c + d * d).toReal - (c.toReal * c.toReal + d.toReal * d.toReal)| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) *
          (c.toReal * c.toReal + d.toReal * d.toReal) +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨h₁, h₂, hs⟩ := Float32.abs_toReal_add_sub_le _ _ h
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have e₁ := abs_le_add_of_or hu hη (Float32.abs_toReal_mul_sub_le _ _ h₁).2.2
  have e₂ := abs_le_add_of_or hu hη (Float32.abs_toReal_mul_sub_le _ _ h₂).2.2
  rw [abs_mul_self] at e₁ e₂
  have hc := mul_self_nonneg c.toReal
  have hd := mul_self_nonneg d.toReal
  generalize (2 : ℝ) ^ (-24 : Int) = u at hu hs e₁ e₂ ⊢
  generalize (2 : ℝ) ^ (-150 : Int) = η at hη e₁ e₂ ⊢
  generalize (c * c).toReal = x at hs e₁
  generalize (d * d).toReal = y at hs e₂
  generalize (c * c + d * d).toReal = r at hs
  have hxy : |x + y| ≤ (1 + u) * (c.toReal * c.toReal + d.toReal * d.toReal) + 2 * η := by
    have := abs_add_le x y
    rw [abs_le] at e₁ e₂ ⊢; constructor <;> nlinarith
  have := mul_le_mul_of_nonneg_left hxy hu
  rw [abs_le] at e₁ e₂ hs ⊢; constructor <;> nlinarith


/-- The denominator of division on scaled operands: `c' * c' + d' * d'` is finite, the exact
`C ^ 2 + D ^ 2` is at least `2 ^ 122`, and the relative error is at most `2 u + 2 u ^ 2`, when
`c'` and `d'` are within `2 ^ (-149)` of `C` and `D`, below `2 ^ 62`, the larger at least
`2 ^ 61`. -/
theorem denom_spec {c' d' : Float32} {C D : ℝ} (hc' : c'.isFinite) (hd' : d'.isFinite)
    (hc : |c'.toReal - C| ≤ 2 ^ (-149 : Int)) (hd : |d'.toReal - D| ≤ 2 ^ (-149 : Int))
    (hC : |C| < 2 ^ (62 : Int)) (hD : |D| < 2 ^ (62 : Int))
    (hCD : 2 ^ (61 : Int) ≤ max |C| |D|) :
    (c' * c' + d' * d').isFinite ∧ 2 ^ (122 : Int) ≤ C * C + D * D ∧
      |(c' * c' + d' * d').toReal - (C * C + D * D)| ≤
        (2 * 2 ^ (-24 : Int) + 2 * (2 ^ (-24 : Int)) ^ 2) * (C * C + D * D) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hη1 : (2 : ℝ) ^ (-150 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hε0 : (0 : ℝ) ≤ 2 ^ (-149 : Int) := by positivity
  have hε1 : (2 : ℝ) ^ (-149 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hM4 : (4 : ℝ) ≤ 2 ^ (62 : Int) := by
    rw [show (4 : ℝ) = 2 ^ (2 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hT : (2 : ℝ) ^ (127 : Int) = 8 * (2 ^ (62 : Int) * 2 ^ (62 : Int)) := by
    rw [two_zpow_mul_two_zpow, show (127 : Int) = 3 + (62 + 62) by norm_num,
      ← two_zpow_mul_two_zpow]; norm_num
  have hQl : (2 : ℝ) ^ (122 : Int) = 2 ^ (61 : Int) * 2 ^ (61 : Int) := by
    rw [two_zpow_mul_two_zpow]; norm_num
  have hu2 : (8 : ℝ) ≤ (2 ^ (-24 : Int)) ^ 2 * 2 ^ (122 : Int) := by
    rw [sq, two_zpow_mul_two_zpow, two_zpow_mul_two_zpow,
      show (8 : ℝ) = 2 ^ (3 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hεM : 2 ^ (-149 : Int) * (2 * 2 ^ (62 : Int) + 2 ^ (-149 : Int)) ≤ (1 : ℝ) := by
    have h₁ : (2 : ℝ) ^ (-149 : Int) * (2 * 2 ^ (62 : Int)) = 2 ^ (-86 : Int) := by
      rw [mul_left_comm, two_zpow_mul_two_zpow, two_zpow_eq_mul (-86) (-149 + 62)]; norm_num
    have h₂ : (2 : ℝ) ^ (-86 : Int) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h₃ : (2 : ℝ) ^ (-149 : Int) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : Int) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [mul_add, h₁]
    generalize (2 : ℝ) ^ (-149 : Int) = ε at *
    generalize (2 : ℝ) ^ (-86 : Int) = t at *
    nlinarith
  have hm1 := abs_mul_sub_mul_le_of_near hc hc hC.le hC.le
  have hm2 := abs_mul_sub_mul_le_of_near hd hd hD.le hD.le
  have hm0 : (0 : ℝ) ≤ 2 ^ (61 : Int) := by positivity
  have hq0 : 2 ^ (61 : Int) * 2 ^ (61 : Int) ≤ C * C + D * D := by
    have := mul_le_mul hCD hCD hm0 (hm0.trans hCD)
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    rcases le_total |C| |D| with h | h
    · rw [max_eq_right h, abs_mul_abs_self D] at this; nlinarith [mul_self_nonneg C]
    · rw [max_eq_left h, abs_mul_abs_self C] at this; nlinarith [mul_self_nonneg D]
  have key : ∀ x : ℝ, |x - C| ≤ 2 ^ (-149 : Int) ∨ |x - D| ≤ 2 ^ (-149 : Int) →
      x * x ≤ 2 * (2 ^ (62 : Int) * 2 ^ (62 : Int)) := fun x hx => by
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    have hx' : |x| ≤ M + ε := by
      rcases hx with hx | hx
      · have := abs_add_le C (x - C); rw [add_sub_cancel] at this; linarith
      · have := abs_add_le D (x - D); rw [add_sub_cancel] at this; linarith
    rw [← abs_mul_abs_self]
    have := mul_le_mul hx' hx' (abs_nonneg _) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hε1 (by linarith : (0 : ℝ) ≤ M)
    have h2 := mul_le_mul hε1 hε1 hε0 zero_le_one
    have h3 := mul_le_mul_of_nonneg_left hM4 (by linarith : (0 : ℝ) ≤ M)
    linarith only [this, h1, h2, h3, hM4]
  have hcc := key _ (.inl hc)
  have hdd := key _ (.inr hd)
  have hM0 : (0 : ℝ) ≤ 2 ^ (62 : Int) * 2 ^ (62 : Int) := by positivity
  have f1 : (c' * c').isFinite := by
    refine Float32.isFinite_mul_of_abs_le hc' hc' ?_
    rw [abs_mul_self, hT]
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    linarith only [hcc, hM0]
  have f2 : (d' * d').isFinite := by
    refine Float32.isFinite_mul_of_abs_le hd' hd' ?_
    rw [abs_mul_self, hT]
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    linarith only [hdd, hM0]
  have e1 := abs_le_add_of_or hu hη (Float32.abs_toReal_mul_sub_le _ _ f1).2.2
  have e2 := abs_le_add_of_or hu hη (Float32.abs_toReal_mul_sub_le _ _ f2).2.2
  rw [abs_mul_self] at e1 e2
  have fq : (c' * c' + d' * d').isFinite := by
    refine Float32.isFinite_add_of_abs_le f1 f2 ?_
    rw [hT]
    have := abs_add_le (c' * c').toReal (d' * d').toReal
    have k1 := (abs_sub_abs_le_abs_sub (c' * c').toReal (c'.toReal * c'.toReal)).trans e1
    have k2 := (abs_sub_abs_le_abs_sub (d' * d').toReal (d'.toReal * d'.toReal)).trans e2
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    rw [abs_mul_self] at k1 k2
    have hMM : 16 ≤ M * M := by nlinarith only [hM4]
    have g1 := mul_le_mul_of_nonneg_left hcc hu
    have g2 := mul_le_mul_of_nonneg_left hdd hu
    have g3 := mul_le_mul_of_nonneg_right hu1 hM0
    linarith only [this, g1, g2, g3, k1, k2, hcc, hdd, hη1, hMM]
  have hd := abs_denom_sub_le fq
  rw [hQl]
  refine ⟨fq, hq0, ?_⟩
  have hQ'Q : |(c'.toReal * c'.toReal + d'.toReal * d'.toReal) - (C * C + D * D)| ≤ 2 := by
    have := abs_add_le (c'.toReal * c'.toReal - C * C) (d'.toReal * d'.toReal - D * D)
    rw [show c'.toReal * c'.toReal - C * C + (d'.toReal * d'.toReal - D * D) =
      c'.toReal * c'.toReal + d'.toReal * d'.toReal - (C * C + D * D) by ring] at this
    generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
    linarith only [this, hm1, hm2, hεM]
  rw [hQl] at hu2
  have hQ := hu2.trans (mul_le_mul_of_nonneg_left hq0 (sq_nonneg _))
  generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
      generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
      generalize (2 : ℝ) ^ (61 : Int) = m at *
  generalize c'.toReal * c'.toReal + d'.toReal * d'.toReal = Q' at *
  generalize (c' * c' + d' * d').toReal = q at *
  generalize C * C + D * D = Q at *
  have g := mul_le_mul_of_nonneg_left (abs_le.1 hQ'Q).2 (by positivity : (0 : ℝ) ≤ 2 * u + u ^ 2)
  have g' := mul_le_mul_of_nonneg_left (abs_le.1 hQ'Q).1 (by positivity : (0 : ℝ) ≤ 2 * u + u ^ 2)
  have h1 := mul_le_mul hu1 hu1 hu (by norm_num)
  have h2 := mul_le_mul hu1 hη1 hη (by norm_num)
  clear hT hQl key
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ'Q
  rw [abs_le]
  constructor <;> nlinarith

/-- The numerator of division on scaled operands: `dotFma p c' r d'` has relative error at most
`2 u + u ^ 2` with respect to `P C + R D`, up to `u ^ 2 (1 + u) |R D| + 2 ^ (-82)`, when the
operands are within `2 ^ (-149)` of `P`, `C`, `R`, `D`, all below `2 ^ 62`. -/
theorem num_spec {p c' r d' : Float32} {P C R D : ℝ} (h : (dotFma p c' r d').isFinite)
    (hp : |p.toReal - P| ≤ 2 ^ (-149 : Int)) (hc : |c'.toReal - C| ≤ 2 ^ (-149 : Int))
    (hr : |r.toReal - R| ≤ 2 ^ (-149 : Int)) (hd : |d'.toReal - D| ≤ 2 ^ (-149 : Int))
    (hP : |P| < 2 ^ (62 : Int)) (hC : |C| < 2 ^ (62 : Int)) (hR : |R| < 2 ^ (62 : Int))
    (hD : |D| < 2 ^ (62 : Int)) :
    |(dotFma p c' r d').toReal - (P * C + R * D)| ≤
      (2 * 2 ^ (-24 : Int) + (2 ^ (-24 : Int)) ^ 2) * |P * C + R * D| +
        ((2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |R * D| + 2 ^ (-82 : Int)) := by
  have h0 := abs_dotFma_sub_le p c' r d' h
  have m1 := abs_mul_sub_mul_le_of_near hp hc hP.le hC.le
  have m2 := abs_mul_sub_mul_le_of_near hr hd hR.le hD.le
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  have hk : 2 ^ (-149 : Int) * (2 * 2 ^ (62 : Int) + 2 ^ (-149 : Int)) ≤
      (2 : ℝ) ^ (-85 : Int) := by
    have h₁ : (2 : ℝ) ^ (-149 : Int) * (2 * 2 ^ (62 : Int)) = 2 ^ (-86 : Int) := by
      rw [mul_left_comm, two_zpow_mul_two_zpow, two_zpow_eq_mul (-86) (-149 + 62)]; norm_num
    have h₂ : (2 : ℝ) ^ (-149 : Int) * 2 ^ (-149 : Int) ≤ 2 ^ (-86 : Int) := by
      rw [two_zpow_mul_two_zpow]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h₃ : (2 : ℝ) ^ (-85 : Int) = 2 * 2 ^ (-86 : Int) := by
      rw [two_zpow_eq_mul (-85) (-86)]; norm_num
    rw [mul_add, h₁, h₃]; linarith
  have hη8 : 8 * 2 ^ (-150 : Int) ≤ (2 : ℝ) ^ (-85 : Int) := by
    rw [show (8 : ℝ) = 2 ^ (3 : Int) by norm_num, two_zpow_mul_two_zpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h559 : (2 : ℝ) ^ (-82 : Int) = 8 * 2 ^ (-85 : Int) := by
    rw [two_zpow_eq_mul (-82) (-85)]; norm_num
  rw [h559]
  generalize (2 : ℝ) ^ (-24 : Int) = u at *; generalize (2 : ℝ) ^ (-150 : Int) = η at *;
    generalize (2 : ℝ) ^ (-149 : Int) = ε at *; generalize (2 : ℝ) ^ (62 : Int) = M at *;
    generalize (2 : ℝ) ^ (-85 : Int) = t at *
  generalize (dotFma p c' r d').toReal = n at *
  generalize p.toReal * c'.toReal = pc at *
  generalize r.toReal * d'.toReal = rd at *
  have ht : 0 ≤ t := le_trans (by positivity) hη8
  have hk0 : 0 ≤ ε * (2 * M + ε) := (abs_nonneg _).trans m1
  -- `|n' - N| ≤ 2 k` and `|r d'| ≤ |R D| + k`
  have a1 : |pc + rd| ≤ |P * C + R * D| + 2 * t := by
    have := abs_add_le (P * C + R * D) ((pc - P * C) + (rd - R * D))
    have := abs_add_le (pc - P * C) (rd - R * D)
    rw [show P * C + R * D + (pc - P * C + (rd - R * D)) = pc + rd by ring] at *
    linarith
  have a2 : |pc + rd - (P * C + R * D)| ≤ 2 * t := by
    have := abs_add_le (pc - P * C) (rd - R * D)
    rw [show pc - P * C + (rd - R * D) = pc + rd - (P * C + R * D) by ring] at this
    linarith
  have a3 : |rd| ≤ |R * D| + t := by
    have := abs_add_le (R * D) (rd - R * D); rw [add_sub_cancel] at this; linarith
  have hα : 0 ≤ 2 * u + u ^ 2 := by positivity
  have hβ : 0 ≤ u ^ 2 * (1 + u) := by positivity
  have b1 := mul_le_mul_of_nonneg_left a1 hα
  have b2 := mul_le_mul_of_nonneg_left a3 hβ
  have hαt : (2 * u + u ^ 2) * t ≤ t := by
    have : 2 * u + u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hβt : u ^ 2 * (1 + u) * t ≤ t := by
    have : u ^ 2 * (1 + u) ≤ 1 := by nlinarith
    nlinarith
  have hγ : (1 + u) * (4 + u) * η ≤ 6 * η := by nlinarith
  have := abs_sub_le n (pc + rd) (P * C + R * D)
  nlinarith

/-- One part of the main branch of division on scaled operands: `divScaled (dotFma p c' r d')
(c' * c' + d' * d') s` is within `7 u` of `(P C + R D) / (C ^ 2 + D ^ 2) * 2 ^ s`, up to
`2 (u ^ 2 (1 + u) |R D| + 2 ^ (-82)) / (C ^ 2 + D ^ 2) * 2 ^ s + 2 ^ (-149)`. -/
theorem abs_divPart_sub_le {p r c' d' : Float32} {P C R D : ℝ} {s : Int}
    (h : (divScaled (dotFma p c' r d') (c' * c' + d' * d') s).isFinite)
    (hc' : c'.isFinite) (hd' : d'.isFinite)
    (hp : |p.toReal - P| ≤ 2 ^ (-149 : Int)) (hc : |c'.toReal - C| ≤ 2 ^ (-149 : Int))
    (hr : |r.toReal - R| ≤ 2 ^ (-149 : Int)) (hd : |d'.toReal - D| ≤ 2 ^ (-149 : Int))
    (hP : |P| < 2 ^ (62 : Int)) (hC : |C| < 2 ^ (62 : Int)) (hR : |R| < 2 ^ (62 : Int))
    (hD : |D| < 2 ^ (62 : Int)) (hCD : 2 ^ (61 : Int) ≤ max |C| |D|) :
    |(divScaled (dotFma p c' r d') (c' * c' + d' * d') s).toReal -
        (P * C + R * D) / (C * C + D * D) * 2 ^ s| ≤
      7 * 2 ^ (-24 : Int) * |(P * C + R * D) / (C * C + D * D) * 2 ^ s| +
        2 * (((2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |R * D| + 2 ^ (-82 : Int)) /
          (C * C + D * D) * 2 ^ s) + 2 ^ (-149 : Int) := by
  obtain ⟨fq, hQ0, hq⟩ := denom_spec hc' hd' hc hd hC hD hCD
  have hn := num_spec (isFinite_of_isFinite_divScaled h fq) hp hc hr hd hP hC hR hD
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 / 32 := by
    rw [show (1 / 32 : ℝ) = 2 ^ (-5 : Int) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hQ : (0 : ℝ) < C * C + D * D := lt_of_lt_of_le (by positivity) hQ0
  have hq0 : (c' * c' + d' * d').toReal ≠ 0 := by
    intro h0
    rw [h0] at hq
    have h1 := (abs_le.1 hq).1
    have h2 : 2 * (2 : ℝ) ^ (-24 : Int) + 2 * ((2 : ℝ) ^ (-24 : Int)) ^ 2 < 1 := by
      generalize (2 : ℝ) ^ (-24 : Int) = u at hu hu1 ⊢; nlinarith
    generalize C * C + D * D = Q at h1 hQ
    generalize 2 * (2 : ℝ) ^ (-24 : Int) + 2 * ((2 : ℝ) ^ (-24 : Int)) ^ 2 = γ at h1 h2
    nlinarith
  have hx := abs_divScaled_sub_le h fq hq0
  exact abs_quot_chain hu hu1 hQ (zpow_pos (by norm_num) _) (by positivity) hn hq hx


/-- The absolute term of division, back on the original operands. -/
theorem abs_term_le {Qs t γ π : ℝ} (hQ0 : 2 ^ (122 : Int) ≤ Qs) (ht : t * γ ≤ 4 * π)
    (hγ : 0 < γ) (htp : 0 < t) :
    2 * (2 ^ (-82 : Int) / Qs * t) ≤ 2 ^ (-200 : Int) * π / γ := by
  have hc : 8 * 2 ^ (-82 : Int) * 2 ^ (-122 : Int) ≤ (2 : ℝ) ^ (-200 : Int) := by
    rw [show (8 : ℝ) = 2 ^ (3 : Int) by norm_num, two_zpow_mul_two_zpow, two_zpow_mul_two_zpow]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hQ1 : (0 : ℝ) < 2 ^ (122 : Int) := by positivity
  have hinv : 2 ^ (122 : Int) * 2 ^ (-122 : Int) = (1 : ℝ) := by
    rw [two_zpow_mul_two_zpow]; norm_num
  have h5 : (0 : ℝ) < 2 ^ (-82 : Int) := by positivity
  have hC : (0 : ℝ) < 2 ^ (-122 : Int) := by positivity
  have hQs0 : 0 < Qs := lt_of_lt_of_le hQ1 hQ0
  rw [le_div_iff₀ hγ, div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hQs0]
  generalize (2 : ℝ) ^ (-200 : Int) = A at hc ⊢
  generalize (2 : ℝ) ^ (-82 : Int) = B at hc h5 ⊢
  generalize (2 : ℝ) ^ (-122 : Int) = C at hc hinv hC
  generalize (2 : ℝ) ^ (122 : Int) = D at hQ1 hQ0 hinv
  have hπ : 0 ≤ π := by nlinarith
  have k1 : 2 * B * t * γ ≤ 8 * B * π := by nlinarith
  have k2 : 8 * B * π ≤ A * π * D := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ π * D)
    calc 8 * B * π = 8 * B * C * (π * D) := by
          rw [show 8 * B * C * (π * D) = 8 * B * π * (D * C) by ring, hinv,
            mul_one]
      _ ≤ A * (π * D) := this
      _ = A * π * D := by ring
  have k3 : A * π * D ≤ A * π * Qs := by
    have : 0 ≤ A * π := mul_nonneg (le_trans (by positivity) hc) hπ
    exact mul_le_mul_of_nonneg_left hQ0 this
  linarith

/-- One part of the main branch of division, from the scaled operands back to the originals:
with `p' r'` the dividend parts `p r` scaled by `2 ^ (-j)` and `c' d'` the divisor parts `c d`
scaled by `2 ^ (-k)` (as `scale_spec` gives them), the part is within `7 u` of
`(p c + r d) / (c ^ 2 + d ^ 2)`, up to `2 u ^ 2 (1 + u) |r d| / (c ^ 2 + d ^ 2)`,
`2 ^ (-200) (|p| + |r|) / (|c| + |d|)` and `2 ^ (-149)`. -/
theorem abs_divMain_sub_le {p r c d p' r' c' d' : Float32} {j k : Int}
    (h : (divScaled (dotFma p' c' r' d') (c' * c' + d' * d') (j - k)).isFinite)
    (hc' : c'.isFinite) (hd' : d'.isFinite)
    (hp : |p'.toReal - p.toReal * 2 ^ (-j)| ≤ 2 ^ (-149 : Int))
    (hr : |r'.toReal - r.toReal * 2 ^ (-j)| ≤ 2 ^ (-149 : Int))
    (hc : |c'.toReal - c.toReal * 2 ^ (-k)| ≤ 2 ^ (-149 : Int))
    (hd : |d'.toReal - d.toReal * 2 ^ (-k)| ≤ 2 ^ (-149 : Int))
    (hpb : |p.toReal * 2 ^ (-j)| < 2 ^ (62 : Int)) (hrb : |r.toReal * 2 ^ (-j)| < 2 ^ (62 : Int))
    (hcb : |c.toReal * 2 ^ (-k)| < 2 ^ (62 : Int)) (hdb : |d.toReal * 2 ^ (-k)| < 2 ^ (62 : Int))
    (hpr : (p.toReal = 0 ∧ r.toReal = 0 ∧ p'.toReal = 0 ∧ r'.toReal = 0) ∨
      2 ^ (61 : Int) ≤ max |p.toReal * 2 ^ (-j)| |r.toReal * 2 ^ (-j)|)
    (hcd : 2 ^ (61 : Int) ≤ max |c.toReal * 2 ^ (-k)| |d.toReal * 2 ^ (-k)|) :
    |(divScaled (dotFma p' c' r' d') (c' * c' + d' * d') (j - k)).toReal -
        (p.toReal * c.toReal + r.toReal * d.toReal) /
          (c.toReal * c.toReal + d.toReal * d.toReal)| ≤
      7 * 2 ^ (-24 : Int) * |(p.toReal * c.toReal + r.toReal * d.toReal) /
          (c.toReal * c.toReal + d.toReal * d.toReal)| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |r.toReal * d.toReal| /
          (c.toReal * c.toReal + d.toReal * d.toReal) +
        2 ^ (-200 : Int) * (|p.toReal| + |r.toReal|) / (|c.toReal| + |d.toReal|) +
        2 ^ (-149 : Int) := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hε : (0 : ℝ) ≤ 2 ^ (-149 : Int) := by positivity
  have hkp : (0 : ℝ) < 2 ^ (-k) := zpow_pos (by norm_num) _
  have hjp : (0 : ℝ) < 2 ^ (-j) := zpow_pos (by norm_num) _
  -- the divisor is not zero
  have hcd0 : 0 < |c.toReal| + |d.toReal| := by
    by_contra h0
    have hc0 : c.toReal = 0 := abs_eq_zero.1 (by linarith [abs_nonneg c.toReal, abs_nonneg d.toReal])
    have hd0 : d.toReal = 0 := abs_eq_zero.1 (by linarith [abs_nonneg c.toReal, abs_nonneg d.toReal])
    rw [hc0, hd0, zero_mul, abs_zero, max_self] at hcd
    exact absurd hcd (not_le.2 (zpow_pos (by norm_num) _))
  have hQ : 0 < c.toReal * c.toReal + d.toReal * d.toReal := by
    by_contra h0
    have := mul_self_nonneg c.toReal
    have := mul_self_nonneg d.toReal
    have hc0 : c.toReal = 0 := mul_self_eq_zero.1 (by linarith)
    have hd0 : d.toReal = 0 := mul_self_eq_zero.1 (by linarith)
    rw [hc0, hd0, abs_zero, add_zero] at hcd0; exact lt_irrefl _ hcd0
  have hR : 0 ≤ 2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |r.toReal * d.toReal| /
      (c.toReal * c.toReal + d.toReal * d.toReal) := by positivity
  have hA : 0 ≤ 2 ^ (-200 : Int) * (|p.toReal| + |r.toReal|) / (|c.toReal| + |d.toReal|) := by
    positivity
  rcases hpr with ⟨hp0, hr0, hp'0, hr'0⟩ | hpr
  · -- a zero dividend
    obtain ⟨fq, -, hq⟩ := denom_spec hc' hd' hc hd hcb hdb hcd
    have hn := toReal_dotFma_of_toReal_eq_zero (isFinite_of_isFinite_divScaled h fq) hp'0 hr'0
    have hq0 : (c' * c' + d' * d').toReal ≠ 0 := by
      intro h0
      rw [h0] at hq
      have h1 := (abs_le.1 hq).1
      have hQ' : 0 < c.toReal * 2 ^ (-k) * (c.toReal * 2 ^ (-k)) +
          d.toReal * 2 ^ (-k) * (d.toReal * 2 ^ (-k)) := by
        rw [show c.toReal * 2 ^ (-k) * (c.toReal * 2 ^ (-k)) +
          d.toReal * 2 ^ (-k) * (d.toReal * 2 ^ (-k)) =
          (c.toReal * c.toReal + d.toReal * d.toReal) * (2 ^ (-k) * 2 ^ (-k)) by ring]
        positivity
      have h2 : 2 * (2 : ℝ) ^ (-24 : Int) + 2 * ((2 : ℝ) ^ (-24 : Int)) ^ 2 < 1 := by
        have hu1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 / 4 := by
          rw [show (1 / 4 : ℝ) = 2 ^ (-2 : Int) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        generalize (2 : ℝ) ^ (-24 : Int) = u at hu hu1 ⊢; nlinarith
      generalize c.toReal * 2 ^ (-k) * (c.toReal * 2 ^ (-k)) +
          d.toReal * 2 ^ (-k) * (d.toReal * 2 ^ (-k)) = Q at h1 hQ'
      generalize 2 * (2 : ℝ) ^ (-24 : Int) + 2 * ((2 : ℝ) ^ (-24 : Int)) ^ 2 = γ at h1 h2
      nlinarith
    have hx := abs_divScaled_sub_le h fq hq0
    rw [hn, zero_div, zero_mul, abs_zero, mul_zero, zero_add, sub_zero] at hx
    rw [hp0, hr0]
    simpa only [zero_mul, mul_zero, zero_div, add_zero, zero_add, sub_zero, abs_zero, abs_mul]
      using hx
  · have hm := abs_divPart_sub_le h hc' hd' hp hc hr hd hpb hcb hrb hdb hcd
    obtain ⟨-, hQ0, -⟩ := denom_spec hc' hd' hc hd hcb hdb hcd
    have htα : (2 : ℝ) ^ (j - k) * 2 ^ (-j) = 2 ^ (-k) := by
      rw [two_zpow_mul_two_zpow]; congr 1; ring
    have htp : (0 : ℝ) < 2 ^ (j - k) := zpow_pos (by norm_num) _
    -- `2 ^ (j - k) ≤ 4 (|p| + |r|) / (|c| + |d|)`
    have ht : 2 ^ (j - k) * (|c.toReal| + |d.toReal|) ≤ 4 * (|p.toReal| + |r.toReal|) := by
      simp only [abs_mul_two_zpow] at hpb hrb hcb hdb hpr hcd
      have h1 : 2 ^ (61 : Int) ≤ (|p.toReal| + |r.toReal|) * 2 ^ (-j) := by
        refine hpr.trans (max_le ?_ ?_) <;> nlinarith [abs_nonneg p.toReal, abs_nonneg r.toReal]
      have h2 : (|c.toReal| + |d.toReal|) * 2 ^ (-k) < 2 * 2 ^ (62 : Int) := by linarith
      have h3 : (2 : ℝ) ^ (62 : Int) = 2 * 2 ^ (61 : Int) := by
        rw [two_zpow_eq_mul 62 61]; norm_num
      rw [h3] at h2
      rw [← htα] at h2
      generalize (2 : ℝ) ^ (61 : Int) = m at h1 h2
      generalize (2 : ℝ) ^ (j - k) = t at htp h2 ⊢
      generalize (2 : ℝ) ^ (-j) = α at hjp h1 h2
      generalize |c.toReal| + |d.toReal| = γ at h2 ⊢
      generalize |p.toReal| + |r.toReal| = π at h1 ⊢
      nlinarith
    have hQs : (c.toReal * 2 ^ (-k)) * (c.toReal * 2 ^ (-k)) +
        (d.toReal * 2 ^ (-k)) * (d.toReal * 2 ^ (-k)) =
        (c.toReal * c.toReal + d.toReal * d.toReal) * (2 ^ (-k) * 2 ^ (-k)) := by ring
    have e1 : (p.toReal * 2 ^ (-j) * (c.toReal * 2 ^ (-k)) +
        r.toReal * 2 ^ (-j) * (d.toReal * 2 ^ (-k))) /
        ((c.toReal * 2 ^ (-k)) * (c.toReal * 2 ^ (-k)) +
          (d.toReal * 2 ^ (-k)) * (d.toReal * 2 ^ (-k))) * 2 ^ (j - k) =
        (p.toReal * c.toReal + r.toReal * d.toReal) /
          (c.toReal * c.toReal + d.toReal * d.toReal) := by
      rw [hQs, ← htα]; field_simp
    have e2 : ∀ K : ℝ, K * |r.toReal * 2 ^ (-j) * (d.toReal * 2 ^ (-k))| /
        ((c.toReal * 2 ^ (-k)) * (c.toReal * 2 ^ (-k)) +
          (d.toReal * 2 ^ (-k)) * (d.toReal * 2 ^ (-k))) * 2 ^ (j - k) =
        K * |r.toReal * d.toReal| / (c.toReal * c.toReal + d.toReal * d.toReal) := fun K => by
      rw [hQs, show r.toReal * 2 ^ (-j) * (d.toReal * 2 ^ (-k)) =
        (r.toReal * d.toReal) * (2 ^ (-j) * 2 ^ (-k)) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-j) * 2 ^ (-k)), ← htα]
      field_simp
    rw [e1, show ∀ A B Q t : ℝ, (A + B) / Q * t = A / Q * t + B / Q * t from
      fun A B Q t => by ring, e2] at hm
    have e3 := abs_term_le hQ0 ht hcd0 htp
    refine hm.trans ?_
    rw [mul_add, show 2 * ((2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |r.toReal * d.toReal| /
      (c.toReal * c.toReal + d.toReal * d.toReal)) = 2 * (2 ^ (-24 : Int)) ^ 2 *
        (1 + 2 ^ (-24 : Int)) * |r.toReal * d.toReal| /
          (c.toReal * c.toReal + d.toReal * d.toReal) by ring, ← add_assoc]
    gcongr


/-- An infinity with any sign is not finite. -/
theorem isFinite_copySign_inf (c : Float32) : (Float32.copySign Float32.inf c).isFinite = false := by
  unfold Float32.copySign
  cases c.signBit <;> decide

/-- A `NaN` is not finite. -/
theorem isFinite_of_isNaN {x : Float32} (h : x.isNaN = true) : x.isFinite = false := by
  cases hx : x.isFinite
  · rfl
  · rw [(Float32.isFinite_iff x).1 hx |>.1] at h; exact absurd h (by decide)

/-- A finite float is not infinite. -/
theorem isInf_of_isFinite {x : Float32} (h : x.isFinite = true) : x.isInf = false :=
  ((Float32.isFinite_iff x).1 h).2

/-- A float within rounding error of zero is zero. -/
theorem toReal_eq_zero_of_abs_or {x : Float32} {u : ℝ}
    (h : |x.toReal - 0| ≤ u * |(0 : ℝ)| ∨ |x.toReal - 0| ≤ 2 ^ (-150 : Int)) : x.toReal = 0 := by
  rw [sub_zero, abs_zero, mul_zero] at h
  exact h.elim abs_nonpos_iff.1 Float32.toReal_eq_zero_of_abs_le

/-- `x * y + v * w` is zero when both exact products are. -/
theorem toReal_add_mul_eq_zero {x y v w : Float32} (h : (x * y + v * w).isFinite)
    (h₁ : x.toReal * y.toReal = 0) (h₂ : v.toReal * w.toReal = 0) :
    (x * y + v * w).toReal = 0 := by
  obtain ⟨f₁, f₂, hs⟩ := Float32.abs_toReal_add_sub_le _ _ h
  have e₁ := (Float32.abs_toReal_mul_sub_le _ _ f₁).2.2
  have e₂ := (Float32.abs_toReal_mul_sub_le _ _ f₂).2.2
  rw [h₁] at e₁; rw [h₂] at e₂
  rw [toReal_eq_zero_of_abs_or e₁, toReal_eq_zero_of_abs_or e₂, add_zero, sub_zero, abs_zero,
    mul_zero] at hs
  exact abs_nonpos_iff.1 hs

/-- `x * y - v * w` is zero when both exact products are. -/
theorem toReal_sub_mul_eq_zero {x y v w : Float32} (h : (x * y - v * w).isFinite)
    (h₁ : x.toReal * y.toReal = 0) (h₂ : v.toReal * w.toReal = 0) :
    (x * y - v * w).toReal = 0 := by
  obtain ⟨f₁, f₂, hs⟩ := Float32.abs_toReal_sub_sub_le _ _ h
  have e₁ := (Float32.abs_toReal_mul_sub_le _ _ f₁).2.2
  have e₂ := (Float32.abs_toReal_mul_sub_le _ _ f₂).2.2
  rw [h₁] at e₁; rw [h₂] at e₂
  rw [toReal_eq_zero_of_abs_or e₁, toReal_eq_zero_of_abs_or e₂, sub_zero, sub_zero, abs_zero,
    mul_zero] at hs
  exact abs_nonpos_iff.1 hs

/-- A real or imaginary divisor: `x / y` within `u |x / y| + 2 ^ (-149)`, and so within the
bound for division. -/
theorem abs_div_part_le {x y : Float32} {X K L : ℝ} (h : (x / y).isFinite) (hy : y.isFinite)
    (hX : x.toReal / y.toReal = X) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    |(x / y).toReal - X| ≤ 7 * 2 ^ (-24 : Int) * |X| + K + L + 2 ^ (-149 : Int) := by
  obtain ⟨-, -, h'⟩ := Float32.abs_toReal_div_sub_le x y h hy
  rw [hX] at h'
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (2 : ℝ) ^ (-150 : Int) ≤ 2 ^ (-149 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have := abs_le_add_of_or hu (by positivity) h'
  have hX0 := abs_nonneg X
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  generalize (2 : ℝ) ^ (-149 : Int) = ε at *
  nlinarith

/-- The recovery of `NaN` results in division leaves a finite result unchanged. -/
theorem ite_recover_eq {x y : Float32} {c : Bool} {R : ComplexFloat32} (hR : R.isFinite = false)
    (h : (if (x.isNaN && y.isNaN) = true then (if c = true then R else ⟨x, y⟩)
      else (⟨x, y⟩ : ComplexFloat32)).isFinite = true) :
    (if (x.isNaN && y.isNaN) = true then (if c = true then R else ⟨x, y⟩)
      else (⟨x, y⟩ : ComplexFloat32)) = ⟨x, y⟩ := by
  by_cases hn : (x.isNaN && y.isNaN) = true
  · simp only [hn, ↓reduceIte] at h ⊢
    by_cases hc : c = true
    · simp only [hc, ↓reduceIte, hR] at h; exact absurd h (by decide)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]


/-- Error bound for `/`: if `z` and `w ≠ 0` are finite and `z / w` is finite, then each part of
the quotient has relative error at most `7 u`, up to `2 u ^ 2 (1 + u) |b d| / |w| ^ 2` (resp.
`|a d|`), `2 ^ (-200) (|a| + |b|) / (|c| + |d|)` and `2 ^ (-149)`, where `z = a + b i`,
`w = c + d i` and `u = 2 ^ (-24)`. -/
theorem abs_div_sub_le (z w : ComplexFloat32) (hz : z.isFinite) (hw : w.isFinite)
    (hw0 : w.re.toReal ≠ 0 ∨ w.im.toReal ≠ 0) (h : (z / w).isFinite) :
    |(z / w).toComplex.re - (z.toComplex / w.toComplex).re| ≤
      7 * 2 ^ (-24 : Int) * |(z.toComplex / w.toComplex).re| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |z.im.toReal * w.im.toReal| /
          (w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal) +
        2 ^ (-200 : Int) * ‖z‖₁ /
          ‖w‖₁ + 2 ^ (-149 : Int) ∧
    |(z / w).toComplex.im - (z.toComplex / w.toComplex).im| ≤
      7 * 2 ^ (-24 : Int) * |(z.toComplex / w.toComplex).im| +
        2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |z.re.toReal * w.im.toReal| /
          (w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal) +
        2 ^ (-200 : Int) * ‖z‖₁ /
          ‖w‖₁ + 2 ^ (-149 : Int) := by
  obtain ⟨hzr, hzi⟩ := (isFinite_iff z).1 hz
  obtain ⟨hwr, hwi⟩ := (isFinite_iff w).1 hw
  have hQ : Complex.normSq w.toComplex = w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal := by
    rw [Complex.normSq_apply, toComplex_re, toComplex_im]
  rw [Complex.div_re, Complex.div_im, hQ, toComplex_re, toComplex_re, toComplex_im, toComplex_im,
    ← add_div, ← sub_div]
  have hdiv : z / w = ComplexFloat32.div z w := rfl
  rw [hdiv] at h ⊢
  simp only [toComplex_re, toComplex_im]
  simp only [ComplexFloat32.div] at h ⊢
  obtain ⟨fa, fb, ha, hb, hab, hbb, hzab⟩ := scale_spec hzr hzi
  obtain ⟨fc, fd, hc, hd, hcb, hdb, hwcd⟩ := scale_spec hwr hwi
  simp only [isInf_of_isFinite hzr, isInf_of_isFinite hzi, isInf_of_isFinite hwr,
    isInf_of_isFinite hwi, hz, hzr, hzi, hwr, hwi, Bool.or_false,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have e := ite_recover_eq (by
    cases h' : (Float32.inf.copySign w.re * z.re).isFinite
    · simp [ComplexFloat32.isFinite, h']
    · have := (Float32.isFinite_of_isFinite_mul h').1
      rw [isFinite_copySign_inf] at this; exact absurd this (by decide)) h
  rw [e] at h ⊢
  clear e
  simp only [isFinite_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  have hQ0 : 0 ≤ w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hK₁ : 0 ≤ 2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |z.im.toReal * w.im.toReal| /
      (w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal) := div_nonneg (by positivity) hQ0
  have hK₂ : 0 ≤ 2 * (2 ^ (-24 : Int)) ^ 2 * (1 + 2 ^ (-24 : Int)) * |z.re.toReal * w.im.toReal| /
      (w.re.toReal * w.re.toReal + w.im.toReal * w.im.toReal) := div_nonneg (by positivity) hQ0
  have hL : 0 ≤ 2 ^ (-200 : Int) * ‖z‖₁ /
      ‖w‖₁ := by positivity
  have hε : (0 : ℝ) ≤ 2 ^ (-149 : Int) := by positivity
  have hX0 : ∀ X : ℝ, 0 ≤ 7 * 2 ^ (-24 : Int) * |X| := fun X => by positivity
  by_cases c₁ : (w.im == 0 && w.re != 0) = true
  · simp only [c₁, ↓reduceIte] at h₁ h₂ ⊢
    simp only [Bool.and_eq_true] at c₁
    have hd0 := (Float32.beq_zero_iff hwi).1 c₁.1
    have hc0 : w.re.toReal ≠ 0 := fun h0 => by
      rw [← Float32.beq_zero_iff hwr] at h0; simp [bne, h0] at c₁
    constructor
    · by_cases ha : (z.re == 0) = true
      · simp only [ha, ↓reduceIte] at h₁ ⊢
        have ha0 := (Float32.beq_zero_iff hzr).1 ha
        have hX : z.re.toReal * w.re.toReal + z.im.toReal * w.im.toReal = 0 := by
          rw [ha0, hd0]; ring
        rw [toReal_add_mul_eq_zero h₁ (by rw [ha0, zero_mul]) (by rw [hd0, mul_zero]), hX,
          zero_div, sub_zero, abs_zero]
        exact add_nonneg (add_nonneg (add_nonneg (by positivity) hK₁) hL) hε
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h₁ ⊢
        exact abs_div_part_le h₁ hwr (by rw [hd0]; field_simp; ring) hK₁ hL
    · by_cases hb : (z.im == 0) = true
      · simp only [hb, ↓reduceIte] at h₂ ⊢
        have hb0 := (Float32.beq_zero_iff hzi).1 hb
        have hY : z.im.toReal * w.re.toReal - z.re.toReal * w.im.toReal = 0 := by
          rw [hb0, hd0]; ring
        rw [toReal_sub_mul_eq_zero h₂ (by rw [hb0, zero_mul]) (by rw [hd0, mul_zero]), hY,
          zero_div, sub_zero, abs_zero]
        exact add_nonneg (add_nonneg (add_nonneg (by positivity) hK₂) hL) hε
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₂ ⊢
        exact abs_div_part_le h₂ hwr (by rw [hd0]; field_simp; ring) hK₂ hL
  simp only [c₁, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
  by_cases c₂ : (w.re == 0 && w.im != 0) = true
  · simp only [c₂, ↓reduceIte] at h₁ h₂ ⊢
    simp only [Bool.and_eq_true] at c₂
    have hc0 := (Float32.beq_zero_iff hwr).1 c₂.1
    have hd0 : w.im.toReal ≠ 0 := fun h0 => by
      rw [← Float32.beq_zero_iff hwi] at h0; simp [bne, h0] at c₂
    constructor
    · by_cases hb : (z.im == 0) = true
      · simp only [hb, ↓reduceIte] at h₁ ⊢
        have hb0 := (Float32.beq_zero_iff hzi).1 hb
        have hX : z.re.toReal * w.re.toReal + z.im.toReal * w.im.toReal = 0 := by
          rw [hb0, hc0]; ring
        rw [toReal_add_mul_eq_zero h₁ (by rw [hc0, mul_zero]) (by rw [hb0, zero_mul]), hX,
          zero_div, sub_zero, abs_zero]
        exact add_nonneg (add_nonneg (add_nonneg (by positivity) hK₁) hL) hε
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₁ ⊢
        exact abs_div_part_le h₁ hwi (by rw [hc0]; field_simp; ring) hK₁ hL
    · by_cases ha : (z.re == 0) = true
      · simp only [ha, ↓reduceIte] at h₂ ⊢
        have ha0 := (Float32.beq_zero_iff hzr).1 ha
        have hY : z.im.toReal * w.re.toReal - z.re.toReal * w.im.toReal = 0 := by
          rw [ha0, hc0]; ring
        rw [toReal_sub_mul_eq_zero h₂ (by rw [hc0, mul_zero]) (by rw [ha0, zero_mul]), hY,
          zero_div, sub_zero, abs_zero]
        exact add_nonneg (add_nonneg (add_nonneg (by positivity) hK₂) hL) hε
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h₂ ⊢
        exact abs_div_part_le h₂ hwi (by rw [hc0, Float32.toReal_neg]; field_simp; ring) hK₂ hL
  simp only [c₂, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
  have hcd := hwcd.resolve_left (fun h0 => hw0.elim (· h0.1) (· h0.2.1))
  constructor
  · exact abs_divMain_sub_le h₁ fc fd ha hb hc hd hab hbb hcb hdb hzab hcd
  · have hm := abs_divMain_sub_le (r := -z.re) h₂ fc fd hb
      (by rw [Float32.toReal_neg, Float32.toReal_neg, neg_mul, neg_sub_neg, abs_sub_comm]; exact ha)
      hc hd hbb (by rw [Float32.toReal_neg, neg_mul, abs_neg]; exact hab) hcb hdb
      (by
        rw [Float32.toReal_neg, Float32.toReal_neg, neg_mul, abs_neg, neg_eq_zero, neg_eq_zero,
          max_comm]
        exact hzab.imp (fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₂, h₁, h₄, h₃⟩) id) hcd
    simp only [Float32.toReal_neg, neg_mul, abs_neg, ← sub_eq_add_neg] at hm
    rw [add_comm |z.im.toReal|] at hm
    exact hm

/-- The absolute value `z.abs` (computed by `hypot`) is within `2 u` of `|z|`, up to the
underflow term `2 ^ (-149)`, whenever it is finite. Here `u = 2 ^ (-24)`. -/
theorem abs_toReal_abs_sub_le (z : ComplexFloat32) (hz : z.isFinite) (h : z.abs.isFinite) :
    |z.abs.toReal - √(Complex.normSq z.toComplex)| ≤
      2 * (2 ^ (-24 : Int) * √(Complex.normSq z.toComplex)) + 2 ^ (-149 : Int) := by
  have hz' := (isFinite_iff z).1 hz
  rw [Complex.normSq_apply, toComplex_re, toComplex_im]
  exact Float32.abs_hypot_sub_le hz'.1 hz'.2 h

end ComplexFloat32
