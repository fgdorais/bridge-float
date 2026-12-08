/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Error analysis of `hypot`

The rounding error chain of `hypotCore`, the core of `hypot` in batteries-complex-float, over the
reals: each step `fl(v)` is within `u |v| + η` of `v`, and the result is within `1.6 u` of
`√(a ^ 2 + b ^ 2)` when `0 ≤ b ≤ a` and `256 η` is at most `u a` and `u a ^ 2`.
-/

public section

namespace BridgeFloat

/-- The first steps of `hypot`: `h = fl(√(fl(a a + fl(b b))))` is within `4 u` of
`r = √(a ^ 2 + b ^ 2)`, for `0 ≤ b ≤ a` with `η` tiny next to `a` and `a ^ 2`. -/
theorem abs_hypot_sqrt_sub_le {a b s q h u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1048576)
    (hb : 0 ≤ b) (hba : b ≤ a) (hη0 : 0 ≤ η) (hη₁ : η ≤ u * (a * a) / 256)
    (hη₂ : η ≤ u * a / 256)
    (h₁ : |s - b * b| ≤ u * (b * b) + η) (h₂ : |q - (a * a + s)| ≤ u * |a * a + s| + η)
    (hq : 0 ≤ q) (h₃ : |h - √q| ≤ u * √q + η) :
    |h - √(a * a + b * b)| ≤ 4 * u * √(a * a + b * b) := by
  have ha : 0 ≤ a := hb.trans hba
  set r := √(a * a + b * b) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r * r = a * a + b * b := Real.mul_self_sqrt (by positivity)
  have hra : a ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbb : b * b ≤ a * a := mul_le_mul hba hba hb ha
  -- `|q - r ^ 2| ≤ 3 u r ^ 2`
  obtain ⟨h₁l, h₁r⟩ := abs_le.1 h₁
  have hur : u * (r * r) = u * (a * a) + u * (b * b) := by rw [hr2]; ring
  have hu0 : u * (r * r) ≤ r * r / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu1 (mul_self_nonneg r); linarith
  have hua : 0 ≤ u * (a * a) := mul_nonneg hu (mul_self_nonneg a)
  have hubb : 0 ≤ u * (b * b) := mul_nonneg hu (mul_self_nonneg b)
  have hs : |a * a + s| ≤ 2 * (r * r) := by
    rw [abs_le]; constructor <;> linarith [mul_self_nonneg a, mul_self_nonneg b]
  have h₂' := mul_le_mul_of_nonneg_left hs hu
  obtain ⟨h₂l, h₂r⟩ := abs_le.1 h₂
  have hqr : |q - r * r| ≤ 3 * u * (r * r) := by
    rw [abs_le]; constructor <;> linarith
  -- `|√q - r| ≤ 3 u r`
  have hsq : |√q - r| ≤ 3 * u * r := by
    rcases eq_or_lt_of_le hr0 with h0 | hrp
    · rw [← h0] at hqr ⊢
      simp only [mul_zero, abs_le, neg_zero] at hqr
      rw [show q = 0 by linarith [hqr.2]]; simp
    have hsq0 := Real.sqrt_nonneg q
    have e : (√q - r) * (√q + r) = q - r * r := by
      rw [show (√q - r) * (√q + r) = √q * √q - r * r by ring, Real.mul_self_sqrt hq]
    have hpos : 0 < √q + r := by linarith
    have : |√q - r| * (√q + r) ≤ 3 * u * r * (√q + r) := by
      rw [← abs_of_pos hpos, ← abs_mul, e, abs_of_pos hpos]
      calc |q - r * r| ≤ 3 * u * (r * r) := hqr
        _ ≤ 3 * u * r * (√q + r) := by
          have : 0 ≤ 3 * u * r * √q := by positivity
          linarith
    exact le_of_mul_le_mul_right this hpos
  -- refined: `|√q - r| ≤ 2 u r`
  have hsq2 : |√q - r| ≤ 2 * u * r := by
    rcases eq_or_lt_of_le hr0 with h0 | hrp
    · rw [← h0] at hsq ⊢; simpa using hsq
    have hsq0 := Real.sqrt_nonneg q
    have hlo : r / 2 ≤ √q := by
      have := (abs_le.1 hsq).1
      have : 3 * u * r ≤ r / 2 := by
        have := mul_le_mul_of_nonneg_right hu1 hr0; linarith
      linarith
    have e : (√q - r) * (√q + r) = q - r * r := by
      rw [show (√q - r) * (√q + r) = √q * √q - r * r by ring, Real.mul_self_sqrt hq]
    have hpos : 0 < √q + r := by linarith
    have : |√q - r| * (√q + r) ≤ 2 * u * r * (√q + r) := by
      rw [← abs_of_pos hpos, ← abs_mul, e, abs_of_pos hpos]
      calc |q - r * r| ≤ 3 * u * (r * r) := hqr
        _ ≤ 2 * u * r * (√q + r) := by
          have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * u * r)
          nlinarith
    exact le_of_mul_le_mul_right this hpos
  have hsqr : √q ≤ r + 2 * u * r := by
    have := (abs_le.1 hsq2).2
    linarith
  have hηa : η ≤ u * r / 256 := hη₂.trans (by gcongr)
  obtain ⟨h₃l, h₃r⟩ := abs_le.1 h₃
  obtain ⟨hsl, hsr⟩ := abs_le.1 hsq2
  have : u * (u * r) ≤ u * r / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu hr0); linarith
  have := mul_le_mul_of_nonneg_left hsqr hu
  have : 0 ≤ u * √q := mul_nonneg hu (Real.sqrt_nonneg q)
  have : 0 ≤ u * r := mul_nonneg hu hr0
  rw [abs_le]; constructor <;> linarith

/-- The correction term of `hypot`: `x = fl(fl(fma (-b) b fl(hh - aa) + Eh) - Ea)`, with `hh`, `aa`
the rounded squares of `h`, `a` and `Eh`, `Ea` their recovered errors, is `h ^ 2 - r ^ 2` up to
`u r ^ 2 + 100 u ^ 2 r ^ 2 + 3 η`, when `|h - r| ≤ 4 u r` and `r ^ 2 = a ^ 2 + b ^ 2`. -/
theorem abs_hypot_corr_sub_le {a b r h hh aa t₁ t₂ eh ea t₃ x u η : ℝ} (hu : 0 ≤ u)
    (hu1 : u ≤ 1 / 1048576) (hη0 : 0 ≤ η) (hr0 : 0 ≤ r) (hr2 : r * r = a * a + b * b)
    (hη : η ≤ u * (r * r) / 256) (hh0 : |h - r| ≤ 4 * u * r)
    (h₄ : |hh - h * h| ≤ u * (h * h) + η) (h₅ : |aa - a * a| ≤ u * (a * a) + η)
    (h₆ : |t₁ - (hh - aa)| ≤ u * |hh - aa|)
    (h₇ : |t₂ - (-b * b + t₁)| ≤ u * |-b * b + t₁| + η)
    (h₈ : |eh - (h * h + -hh)| ≤ u * |h * h + -hh| + η)
    (h₉ : |ea - (a * a + -aa)| ≤ u * |a * a + -aa| + η)
    (h₁₀ : |t₃ - (t₂ + eh)| ≤ u * |t₂ + eh|) (h₁₁ : |x - (t₃ - ea)| ≤ u * |t₃ - ea|) :
    |x - (h * h - r * r)| ≤ u * (r * r) + 100 * u * u * (r * r) + 3 * η := by
  set R := r * r with hR
  have hR0 : 0 ≤ R := mul_self_nonneg r
  have hu2 : u * u ≤ u / 1048576 := by
    have := mul_le_mul_of_nonneg_left hu1 hu; linarith
  have huR : 0 ≤ u * R := mul_nonneg hu hR0
  have huuR : 0 ≤ u * u * R := by positivity
  have huuR' : u * u * R ≤ u * R / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu2 hR0; linarith
  have huR' : u * R ≤ R / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu1 hR0; linarith
  have ha2 : a * a ≤ R := by nlinarith [mul_self_nonneg b]
  have hb2 : b * b ≤ R := by nlinarith [mul_self_nonneg a]
  have ha0 : 0 ≤ a * a := mul_self_nonneg a
  have hb0 : 0 ≤ b * b := mul_self_nonneg b
  -- `|h ^ 2 - r ^ 2| ≤ 9 u r ^ 2`
  have hH : |h * h - R| ≤ 9 * (u * R) := by
    obtain ⟨l, rr⟩ := abs_le.1 hh0
    have e : h * h - R = (h - r) * (h - r) + 2 * r * (h - r) := by rw [hR]; ring
    have h1 : |h - r| * |h - r| ≤ (4 * u * r) * (4 * u * r) :=
      mul_le_mul hh0 hh0 (abs_nonneg _) (by positivity)
    have h2 : 2 * r * |h - r| ≤ 2 * r * (4 * u * r) := mul_le_mul_of_nonneg_left hh0 (by positivity)
    have : (4 * u * r) * (4 * u * r) = 16 * (u * u * R) := by rw [hR]; ring
    have : 2 * r * (4 * u * r) = 8 * (u * R) := by rw [hR]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
    linarith
  obtain ⟨hHl, hHr⟩ := abs_le.1 hH
  have hHh : h * h ≤ R + R / 2 := by linarith
  have hH0 : 0 ≤ h * h := mul_self_nonneg h
  -- the rounded squares
  have e₄ : |hh - h * h| ≤ 2 * (u * R) := by
    have := mul_le_mul_of_nonneg_left hHh hu; linarith
  have e₅ : |aa - a * a| ≤ 2 * (u * R) := by
    have := mul_le_mul_of_nonneg_left ha2 hu; linarith
  obtain ⟨e₄l, e₄r⟩ := abs_le.1 e₄
  obtain ⟨e₅l, e₅r⟩ := abs_le.1 e₅
  -- step 6
  have a₆ : |hh - aa| ≤ b * b + 13 * (u * R) := by
    rw [abs_le]; constructor <;> linarith
  have b₆ := (h₆.trans (mul_le_mul_of_nonneg_left a₆ hu))
  have hub : u * (b * b) ≤ u * R := mul_le_mul_of_nonneg_left hb2 hu
  obtain ⟨b₆l, b₆r⟩ := abs_le.1 b₆
  -- step 7
  have a₇ : |-b * b + t₁| ≤ 18 * (u * R) := by
    rw [abs_le]; constructor <;> linarith
  have b₇ := h₇.trans (add_le_add (mul_le_mul_of_nonneg_left a₇ hu) le_rfl)
  obtain ⟨b₇l, b₇r⟩ := abs_le.1 b₇
  -- steps 8 and 9
  have a₈ : |h * h + -hh| ≤ 2 * (u * R) := by rw [abs_le]; constructor <;> linarith
  have a₉ : |a * a + -aa| ≤ 2 * (u * R) := by rw [abs_le]; constructor <;> linarith
  have b₈ := h₈.trans (add_le_add (mul_le_mul_of_nonneg_left a₈ hu) le_rfl)
  have b₉ := h₉.trans (add_le_add (mul_le_mul_of_nonneg_left a₉ hu) le_rfl)
  obtain ⟨b₈l, b₈r⟩ := abs_le.1 b₈
  obtain ⟨b₉l, b₉r⟩ := abs_le.1 b₉
  -- step 10
  have a₁₀ : |t₂ + eh| ≤ 18 * (u * R) := by
    rw [abs_le]; constructor <;> linarith
  have b₁₀ := h₁₀.trans (mul_le_mul_of_nonneg_left a₁₀ hu)
  obtain ⟨b₁₀l, b₁₀r⟩ := abs_le.1 b₁₀
  -- step 11
  have a₁₁ : |t₃ - ea| ≤ 18 * (u * R) := by
    rw [abs_le]; constructor <;> linarith
  have b₁₁ := h₁₁.trans (mul_le_mul_of_nonneg_left a₁₁ hu)
  obtain ⟨b₁₁l, b₁₁r⟩ := abs_le.1 b₁₁
  have k : u * (u * R) = u * u * R := by ring
  rw [abs_le]; constructor <;> linarith

/-- The last steps of `hypot`: `fl(h - fl(x / fl(2 h)))` is within `1.6 u` of `r`, when `h` is
within `4 u` of `r > 0` and `x` is `h ^ 2 - r ^ 2` up to `u r ^ 2 + 100 u ^ 2 r ^ 2 + 3 η`. -/
theorem abs_hypot_final_sub_le {r h x d y z u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1048576)
    (hη0 : 0 ≤ η) (hr : 0 < r) (hη₁ : η ≤ u * (r * r) / 256) (hη₂ : η ≤ u * r / 256)
    (hh0 : |h - r| ≤ 4 * u * r)
    (hx : |x - (h * h - r * r)| ≤ u * (r * r) + 100 * u * u * (r * r) + 3 * η)
    (h₁₂ : |d - 2 * h| ≤ u * |2 * h| + η) (h₁₃ : |y - x / d| ≤ u * |x / d| + η)
    (h₁₄ : |z - (h - y)| ≤ u * |h - y|) :
    |z - r| ≤ 8 / 5 * (u * r) := by
  have hur : 0 ≤ u * r := mul_nonneg hu hr.le
  have hu2 : u * u ≤ u / 1048576 := by
    have := mul_le_mul_of_nonneg_left hu1 hu; linarith
  have hur1 : u * r ≤ r / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu1 hr.le; linarith
  have huur : u * u * r ≤ u * r / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu2 hr.le; linarith
  obtain ⟨hl, hr'⟩ := abs_le.1 hh0
  have hh : r / 2 ≤ h := by linarith
  have hpos : 0 < h := by linarith
  -- the denominator
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * h)] at h₁₂
  have huh : u * h ≤ h / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu1 hpos.le; linarith
  obtain ⟨dl, dr⟩ := abs_le.1 h₁₂
  have hdh : h ≤ d := by linarith
  have hd : 0 < d := by linarith
  -- `|x| ≤ 11 u r ^ 2`
  have hH : |h * h - r * r| ≤ 9 * (u * (r * r)) := by
    have e : h * h - r * r = (h - r) * (h - r) + 2 * r * (h - r) := by ring
    have h1 : |h - r| * |h - r| ≤ (4 * u * r) * (4 * u * r) :=
      mul_le_mul hh0 hh0 (abs_nonneg _) (by positivity)
    have h2 : 2 * r * |h - r| ≤ 2 * r * (4 * u * r) := mul_le_mul_of_nonneg_left hh0 (by positivity)
    have : (4 * u * r) * (4 * u * r) ≤ 16 * (u * (r * r)) / 1048576 := by
      have := mul_le_mul_of_nonneg_right huur (by positivity : (0 : ℝ) ≤ 16 * r); nlinarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
    nlinarith
  have huuR : u * u * (r * r) ≤ u * (r * r) / 1048576 := by
    have := mul_le_mul_of_nonneg_right hu2 (mul_self_nonneg r); linarith
  have hX : |x| ≤ 11 * (u * (r * r)) := by
    have := abs_sub_abs_le_abs_sub x (h * h - r * r)
    linarith
  -- `|x / d| ≤ 22 u r`
  have hxd : |x / d| ≤ 22 * (u * r) := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 22 * (u * r))
    nlinarith
  -- `|x / d - x / (2 h)| ≤ 23 u ^ 2 r`
  have hxx : |x / d - x / (2 * h)| ≤ 23 * (u * u * r) := by
    have hd2 : 0 < d * (2 * h) := mul_pos hd (by linarith)
    rw [show x / d - x / (2 * h) = x * (2 * h - d) / (d * (2 * h)) by field_simp,
      abs_div, abs_of_pos hd2, div_le_iff₀ hd2,
      abs_mul]
    have h1 : |2 * h - d| ≤ 2 * (u * h) + η := by rw [abs_sub_comm, abs_le]; constructor <;> linarith
    have h2 := mul_le_mul hX h1 (abs_nonneg _) (by positivity)
    have h3 : d * (2 * h) ≥ h * (2 * h) := by nlinarith
    have h4 : 2 * (h * h) ≥ r * h := by nlinarith
    have h5 : η ≤ u * h / 128 := by nlinarith
    have h6 : 0 ≤ u * u * r := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 h6
    have h8 := mul_le_mul_of_nonneg_left h4 h6
    have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 11 * (u * (r * r)))
    nlinarith
  -- `|y - x / (2 h)| ≤ 46 u ^ 2 r`
  have hy : |y - x / (2 * h)| ≤ 45 * (u * u * r) + η := by
    have := mul_le_mul_of_nonneg_left hxd hu
    have := abs_sub_le y (x / d) (x / (2 * h))
    nlinarith
  -- `|h - x / (2 h) - r| ≤ 0.51 u r`
  have hm : |h - x / (2 * h) - r| ≤ 51 / 100 * (u * r) := by
    rw [show h - x / (2 * h) - r = ((h - r) * (h - r) - (x - (h * h - r * r))) / (2 * h) by
      field_simp; ring, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * h),
      div_le_iff₀ (by linarith : (0 : ℝ) < 2 * h)]
    have h1 : |h - r| * |h - r| ≤ (4 * u * r) * (4 * u * r) :=
      mul_le_mul hh0 hh0 (abs_nonneg _) (by positivity)
    have h2 := abs_sub ((h - r) * (h - r)) (x - (h * h - r * r))
    rw [abs_mul] at h2
    have h3 : (4 * u * r) * (4 * u * r) = 16 * (u * u * (r * r)) := by ring
    have h4 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 51 / 100 * (u * r))
    linarith
  have hyr : |h - y - r| ≤ 52 / 100 * (u * r) := by
    have := abs_sub_le (h - y - r) (h - x / (2 * h) - r) 0
    rw [show h - y - r - (h - x / (2 * h) - r) = -(y - x / (2 * h)) by ring, abs_neg] at this
    simp only [sub_zero] at this
    linarith
  have hhy : |h - y| ≤ r + 52 / 100 * (u * r) := by
    have := abs_sub_abs_le_abs_sub (h - y) r
    rw [abs_of_pos hr] at this; linarith
  have := mul_le_mul_of_nonneg_left hhy hu
  have := abs_sub_le z (h - y) r
  have : u * (52 / 100 * (u * r)) = 52 / 100 * (u * u * r) := by ring
  linarith

/-- `√(p + s ^ 2)` is `1`-Lipschitz in `s`. -/
theorem abs_sqrt_add_mul_self_sub_le {p s t : ℝ} (hp : 0 ≤ p) :
    |√(p + s * s) - √(p + t * t)| ≤ |s - t| := by
  have key : ∀ s t : ℝ, √(p + s * s) ≤ √(p + t * t) + |s - t| := fun s t => by
    have h0 : 0 ≤ √(p + t * t) + |s - t| := by positivity
    rw [← Real.sqrt_sq h0]
    refine Real.sqrt_le_sqrt ?_
    have h1 : |t| ≤ √(p + t * t) := by
      rw [← Real.sqrt_mul_self_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (s - t))
    have h3 : s * s ≤ t * t + 2 * (|t| * |s - t|) + |s - t| * |s - t| := by
      have e : s * s = t * t + 2 * (t * (s - t)) + (s - t) * (s - t) := by ring
      have := le_abs_self (t * (s - t))
      rw [abs_mul] at this
      rw [e, ← abs_mul_abs_self (s - t)]; linarith
    have h4 : √(p + t * t) * √(p + t * t) = p + t * t :=
      Real.mul_self_sqrt (add_nonneg hp (mul_self_nonneg t))
    nlinarith
  rw [abs_le]; constructor
  · have := key t s; rw [abs_sub_comm] at this; linarith
  · have := key s t; linarith

end BridgeFloat
