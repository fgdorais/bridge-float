/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smith's division in the reals

Smith's algorithm divides `a + b i` by `c + d i`, with `|d| ≤ |c|`, as
`((a + b ρ) + (b - a ρ) i) / (c + d ρ)`, where `ρ = d / c`. This file bounds the backward error
`‖(c + d i) (x + y i) - (a + b i)‖₁`, with `‖z‖₁ = |z.re| + |z.im|`, of computed parts `x` and `y`
in terms of the errors of the computed numerators and denominator.
-/

public section

namespace BridgeFloat

/-- Backward error of Smith's division: with `|d| ≤ |c|`, `ρ = d / c`, a computed denominator
`D` within `θ |c + d ρ|` of `c + d ρ` (`θ ≤ 1 / 2`), computed numerators `X` and `Y` within `eX`
and `eY` of `a + b ρ` and `b - a ρ`, and computed quotients `x` and `y` of `X` and `Y` by `D`
with relative error `u` or absolute error `η`, the residual of `x + y i` is at most
`4 ((u + θ) 2 (|a| + |b|) + (1 + u) (eX + eY)) + 2 (|c| + |d|) η`. -/
theorem abs_smith_residual_le {a b c d D X Y x y u η θ eX eY : ℝ} (hc : c ≠ 0) (hcd : |d| ≤ |c|)
    (hu : 0 ≤ u) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hD : |D - (c + d * (d / c))| ≤ θ * |c + d * (d / c)|)
    (hX : |X - (a + b * (d / c))| ≤ eX) (hY : |Y - (b - a * (d / c))| ≤ eY)
    (hx : |x - X / D| ≤ u * |X / D| + η) (hy : |y - Y / D| ≤ u * |Y / D| + η) :
    |c * x - d * y - a| + |d * x + c * y - b| ≤
      4 * ((u + θ) * (2 * (|a| + |b|)) + (1 + u) * (eX + eY)) + 2 * (|c| + |d|) * η := by
  set ρ := d / c with hρ
  have hρ1 : |ρ| ≤ 1 := by
    rw [hρ, abs_div]; exact (div_le_one (abs_pos.2 hc)).2 hcd
  have hcpos := abs_pos.2 hc
  have eD : c + d * ρ = c * (1 + ρ ^ 2) := by rw [hρ]; field_simp
  set S := c + d * ρ with hS
  have hSc : |c| ≤ |S| := by
    rw [eD, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + ρ ^ 2)]
    nlinarith [sq_nonneg ρ]
  have hS0 : 0 < |S| := lt_of_lt_of_le hcpos hSc
  have hDS : |S| / 2 ≤ |D| := by
    have := abs_sub_abs_le_abs_sub S D
    rw [abs_sub_comm] at this
    nlinarith
  have hD0 : 0 < |D| := by linarith
  have hDne : D ≠ 0 := abs_pos.1 hD0
  have hSne : S ≠ 0 := abs_pos.1 hS0
  -- the exact quotient
  set X' := a + b * ρ with hX'
  set Y' := b - a * ρ with hY'
  have hres₁ : c * (X' / S) - d * (Y' / S) - a = 0 := by
    rw [hX', hY', hS, hρ]; field_simp; ring
  have hres₂ : d * (X' / S) + c * (Y' / S) - b = 0 := by
    rw [hX', hY', hS, hρ]; field_simp; ring
  have hXb : |X'| ≤ |a| + |b| := by
    have := abs_add_le a (b * ρ); rw [abs_mul] at this
    nlinarith [abs_nonneg b, abs_nonneg ρ]
  have hYb : |Y'| ≤ |a| + |b| := by
    have := abs_sub b (a * ρ); rw [abs_mul] at this
    nlinarith [abs_nonneg a, abs_nonneg ρ]
  -- one part
  have part : ∀ {Z Z' e z : ℝ}, |Z - Z'| ≤ e → |z - Z / D| ≤ u * |Z / D| + η →
      (|c| + |d|) * |z - Z' / S| ≤ 4 * ((u + θ) * |Z'| + (1 + u) * e) + (|c| + |d|) * η := by
    intro Z Z' e z hZ hz
    have he : 0 ≤ e := (abs_nonneg _).trans hZ
    have k₁ : |Z / D - Z' / S| ≤ (e + θ * |Z'|) / |D| := by
      rw [div_sub_div _ _ hDne hSne, abs_div, abs_mul, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : |Z * S - D * Z'| ≤ e * |S| + |Z'| * (θ * |S|) := by
        have h₁ := abs_add_le ((Z - Z') * S) (Z' * (S - D))
        rw [show (Z - Z') * S + Z' * (S - D) = Z * S - D * Z' by ring, abs_mul, abs_mul,
          abs_sub_comm S D] at h₁
        have := mul_le_mul_of_nonneg_right hZ (abs_nonneg S)
        have := mul_le_mul_of_nonneg_left hD (abs_nonneg Z')
        linarith
      have h₂ : 0 ≤ |D| := abs_nonneg D
      calc |Z * S - D * Z'| * |D| ≤ (e * |S| + |Z'| * (θ * |S|)) * |D| :=
            mul_le_mul_of_nonneg_right this h₂
        _ = (e + θ * |Z'|) * (|D| * |S|) := by ring
    have k₂ : |Z / D| ≤ (|Z'| + e) / |D| := by
      rw [abs_div]
      gcongr
      have := abs_sub_abs_le_abs_sub Z Z'; linarith
    have k₃ : |z - Z' / S| ≤ ((u + θ) * |Z'| + (1 + u) * e) / |D| + η := by
      have := abs_sub_le z (Z / D) (Z' / S)
      have := mul_le_mul_of_nonneg_left k₂ hu
      have e₁ : u * ((|Z'| + e) / |D|) + (e + θ * |Z'|) / |D| =
          ((u + θ) * |Z'| + (1 + u) * e) / |D| := by field_simp; ring
      linarith
    have hcd2 : |c| + |d| ≤ 2 * |S| := by linarith
    have hN : 0 ≤ (u + θ) * |Z'| + (1 + u) * e := by positivity
    have k₄ : (|c| + |d|) * (((u + θ) * |Z'| + (1 + u) * e) / |D|) ≤
        4 * ((u + θ) * |Z'| + (1 + u) * e) := by
      rw [mul_div_assoc', div_le_iff₀ hD0]
      have := mul_le_mul_of_nonneg_right hcd2 hN
      nlinarith
    have := mul_le_mul_of_nonneg_left k₃ (by positivity : (0 : ℝ) ≤ |c| + |d|)
    nlinarith
  have p₁ := part hX hx
  have p₂ := part hY hy
  -- the residual
  have r₁ : |c * x - d * y - a| ≤ |c| * |x - X' / S| + |d| * |y - Y' / S| := by
    have := abs_sub (c * (x - X' / S)) (d * (y - Y' / S))
    rw [abs_mul, abs_mul] at this
    rw [show c * x - d * y - a = c * (x - X' / S) - d * (y - Y' / S) +
      (c * (X' / S) - d * (Y' / S) - a) by ring, hres₁, add_zero]
    exact this
  have r₂ : |d * x + c * y - b| ≤ |d| * |x - X' / S| + |c| * |y - Y' / S| := by
    have := abs_add_le (d * (x - X' / S)) (c * (y - Y' / S))
    rw [abs_mul, abs_mul] at this
    rw [show d * x + c * y - b = d * (x - X' / S) + c * (y - Y' / S) +
      (d * (X' / S) + c * (Y' / S) - b) by ring, hres₂, add_zero]
    exact this
  have := mul_le_mul_of_nonneg_left hXb (by positivity : (0 : ℝ) ≤ 4 * (u + θ))
  have := mul_le_mul_of_nonneg_left hYb (by positivity : (0 : ℝ) ≤ 4 * (u + θ))
  nlinarith

/-- A computed ratio `r` of `ρ`, with `|ρ| ≤ 1`, is at most `2` in absolute value. -/
theorem abs_le_two_of_ratio {r ρ u η : ℝ} (hρ1 : |ρ| ≤ 1) (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16)
    (hηu : η ≤ u) (hr : |r - ρ| ≤ u * |ρ| + η) : |r| ≤ 2 := by
  have h₁ := abs_sub_abs_le_abs_sub r ρ
  have h₂ : u * |ρ| ≤ u * 1 := mul_le_mul_of_nonneg_left hρ1 hu
  linarith

/-- The denominator `p + c` of Smith's division, with `p` a computed `d r` and `r` a computed
`ρ = d / c`, is within `5 u |c + d ρ|` of `c + d ρ`. -/
theorem abs_smith_den_sub_le {c d ρ r p u η : ℝ} (hu : 0 ≤ u) (hηu : η ≤ u)
    (hηc : η ≤ u * |c|) (hcd : |d| ≤ |c|) (hρ1 : |ρ| ≤ 1) (hSc : |c| ≤ |c + d * ρ|)
    (hr : |r - ρ| ≤ u * |ρ| + η) (hr2 : |r| ≤ 2) (hp : |p - d * r| ≤ u * |d * r| + η) :
    |p - d * ρ| ≤ 5 * u * |c + d * ρ| := by
  have k₁ := abs_sub_le p (d * r) (d * ρ)
  rw [← mul_sub, abs_mul] at k₁
  rw [abs_mul] at hp
  have hd := abs_nonneg d
  have k₂ : |d| * |r - ρ| ≤ |d| * (u * |ρ| + η) := mul_le_mul_of_nonneg_left hr hd
  have k₃ : u * (|d| * |r|) ≤ u * (|d| * 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hd) hu
  have k₄ : |d| * (u * |ρ|) ≤ u * |d| := by
    rw [mul_left_comm, ← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg hu hd) hρ1
  have k₅ : |d| * η ≤ |d| * u := mul_le_mul_of_nonneg_left hηu hd
  have k₆ : u * |d| ≤ u * |c| := mul_le_mul_of_nonneg_left hcd hu
  have k₇ : u * |c| ≤ u * |c + d * ρ| := mul_le_mul_of_nonneg_left hSc hu
  rw [mul_add] at k₂
  linarith

/-- The computed denominator of Smith's division is within `7 u |c + d ρ|` of `c + d ρ`. -/
theorem abs_smith_den_le {c d ρ p D u : ℝ} (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16)
    (hpS : |p - d * ρ| ≤ 5 * u * |c + d * ρ|) (hD : |D - (p + c)| ≤ u * |p + c|) :
    |D - (c + d * ρ)| ≤ 7 * u * |c + d * ρ| := by
  have k₁ := abs_sub_le D (p + c) (c + d * ρ)
  rw [show p + c - (c + d * ρ) = p - d * ρ by ring] at k₁
  have k₂ : |p + c| ≤ |c + d * ρ| + |p - d * ρ| := by
    have := abs_add_le (c + d * ρ) (p - d * ρ)
    rwa [show c + d * ρ + (p - d * ρ) = p + c by ring] at this
  have k₃ := mul_le_mul_of_nonneg_left k₂ hu
  have k₄ := mul_le_mul_of_nonneg_left hpS hu
  have k₅ : u * (5 * u * |c + d * ρ|) ≤ u * |c + d * ρ| := by
    have : 0 ≤ u * |c + d * ρ| := by positivity
    nlinarith
  linarith

/-- A numerator of Smith's division, when the ratio is not tiny: if `Q` is a computed `B r`,
with `r` a computed `ρ` (`|ρ| ≤ 1`, `|r| ≤ 2`), and `Z` a computed `s Q + A` (`s = ±1`), then `Z`
is within `6 u (|A| + |B|) + 2 η` of `A + s B ρ`. -/
theorem abs_smith_num_sub_le {A B Q Z s r ρ u η : ℝ} (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16)
    (hη : 0 ≤ η) (hηu : η ≤ u) (hρ1 : |ρ| ≤ 1) (hr : |r - ρ| ≤ u * |ρ| + η)
    (hr2 : |r| ≤ 2) (hs : |s| = 1)
    (hQ : |Q - B * r| ≤ u * |B * r| + η) (hZ : |Z - (s * Q + A)| ≤ u * |s * Q + A|) :
    |Z - (A + s * B * ρ)| ≤ 6 * u * (|A| + |B|) + 2 * η := by
  have hB := abs_nonneg B
  have k₁ : |Q - B * ρ| ≤ 4 * u * |B| + η := by
    have h₁ := abs_sub_le Q (B * r) (B * ρ)
    rw [← mul_sub, abs_mul] at h₁
    rw [abs_mul] at hQ
    have h₂ : |B| * |r - ρ| ≤ |B| * (u * |ρ| + η) := mul_le_mul_of_nonneg_left hr hB
    have h₃ : u * (|B| * |r|) ≤ u * (|B| * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hB) hu
    have h₄ : |B| * (u * |ρ|) ≤ u * |B| := by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg hu hB) hρ1
    have h₅ : |B| * η ≤ |B| * u := mul_le_mul_of_nonneg_left hηu hB
    rw [mul_add] at h₂
    linarith
  have k₂ : |s * Q + A| ≤ |A| + |B| + (4 * u * |B| + η) := by
    have h₁ := abs_add_le (s * Q) A
    rw [abs_mul, hs, one_mul] at h₁
    have h₂ := abs_sub_abs_le_abs_sub Q (B * ρ)
    have h₃ : |B * ρ| ≤ |B| := by rw [abs_mul]; exact mul_le_of_le_one_right hB hρ1
    linarith
  have k₃ := abs_sub_le Z (s * Q + A) (A + s * B * ρ)
  rw [show s * Q + A - (A + s * B * ρ) = s * (Q - B * ρ) by ring, abs_mul, hs, one_mul] at k₃
  have k₄ := mul_le_mul_of_nonneg_left k₂ hu
  have k₅ : u * (4 * u * |B|) ≤ u * |B| := by
    have : 0 ≤ u * |B| := by positivity
    nlinarith
  have k₆ : u * η ≤ η := by nlinarith
  have : 0 ≤ u * |A| := by positivity
  linarith

/-- A numerator of Smith's division, when the ratio is tiny: if `T` is a computed `B / c`, `Q` a
computed `d T` (`|d| ≤ |c|`) and `Z` a computed `A + s Q` (`s = ±1`), then `Z` is within
`5 u (|A| + |B|) + 2 η + 4 |d| η` of `A + s B (d / c)`. -/
theorem abs_smith_tiny_num_sub_le {A B T Q Z s c d u η : ℝ} (hc : c ≠ 0) (hcd : |d| ≤ |c|)
    (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16) (hη : 0 ≤ η) (hs : |s| = 1)
    (hT : |T - B / c| ≤ u * |B / c| + η) (hQ : |Q - d * T| ≤ u * |d * T| + η)
    (hZ : |Z - (A + s * Q)| ≤ u * |A + s * Q|) :
    |Z - (A + s * B * (d / c))| ≤ 5 * u * (|A| + |B|) + 2 * η + 4 * |d| * η := by
  have hcpos := abs_pos.2 hc
  have hd := abs_nonneg d
  have hBc : |d| * |B / c| ≤ |B| := by
    rw [abs_div, mul_div_assoc', div_le_iff₀ hcpos]
    exact mul_comm |B| |c| ▸ mul_le_mul_of_nonneg_right hcd (abs_nonneg B)
  have eB : B * (d / c) = d * (B / c) := by ring
  have k₁ : |Q - B * (d / c)| ≤ 3 * u * |B| + η + 2 * |d| * η := by
    rw [eB]
    have h₁ := abs_sub_le Q (d * T) (d * (B / c))
    rw [← mul_sub, abs_mul] at h₁
    rw [abs_mul] at hQ
    have h₂ : |d| * |T - B / c| ≤ |d| * (u * |B / c| + η) := mul_le_mul_of_nonneg_left hT hd
    have hTb : |T| ≤ |B / c| + (u * |B / c| + η) := by
      have := abs_sub_abs_le_abs_sub T (B / c); linarith
    have h₃ : |d| * |T| ≤ |d| * (|B / c| + (u * |B / c| + η)) := mul_le_mul_of_nonneg_left hTb hd
    have h₄ : u * (|d| * |T|) ≤ u * (|d| * (|B / c| + (u * |B / c| + η))) :=
      mul_le_mul_of_nonneg_left h₃ hu
    have e₁ : |d| * (|B / c| + (u * |B / c| + η)) = (1 + u) * (|d| * |B / c|) + |d| * η := by
      ring
    have h₅ : u * ((1 + u) * (|d| * |B / c|)) ≤ u * ((1 + u) * |B|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc (by linarith)) hu
    have h₆ : u * (|d| * η) ≤ |d| * η := by
      have : 0 ≤ |d| * η := by positivity
      nlinarith
    have h₇ : u * (u * |B|) ≤ u * |B| := by
      have : 0 ≤ u * |B| := by positivity
      nlinarith
    have h₈ : |d| * (u * |B / c|) ≤ u * |B| := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hBc hu
    rw [e₁] at h₄
    rw [mul_add] at h₂
    nlinarith
  have k₂ : |A + s * Q| ≤ |A| + |B| + (3 * u * |B| + η + 2 * |d| * η) := by
    have h₁ := abs_add_le A (s * Q)
    rw [abs_mul, hs, one_mul] at h₁
    have h₂ := abs_sub_abs_le_abs_sub Q (B * (d / c))
    have h₃ : |B * (d / c)| ≤ |B| := by
      rw [eB, abs_mul]; exact hBc
    linarith
  have k₃ := abs_sub_le Z (A + s * Q) (A + s * B * (d / c))
  rw [show A + s * Q - (A + s * B * (d / c)) = s * (Q - B * (d / c)) by ring, abs_mul, hs,
    one_mul] at k₃
  have k₄ := mul_le_mul_of_nonneg_left k₂ hu
  have k₅ : u * (3 * u * |B| + η + 2 * |d| * η) ≤ u * |B| + η + 2 * |d| * η := by
    have h₁ : 3 * u * (u * |B|) ≤ 1 * (u * |B|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h₂ : u * η ≤ η := mul_le_of_le_one_left hη (by linarith)
    have h₃ : u * (2 * |d| * η) ≤ 2 * |d| * η := mul_le_of_le_one_left (by positivity) (by linarith)
    have e : u * (3 * u * |B| + η + 2 * |d| * η) =
        3 * u * (u * |B|) + u * η + u * (2 * |d| * η) := by
      ring
    linarith
  have : 0 ≤ u * |A| := by positivity
  linarith

/-- Smith's division as `__divdc3` computes it, when the ratio is not tiny: with `|d| ≤ |c|`, a
computed ratio `r` of `d / c`, denominator `D` of `p + c` where `p` is a computed `d r`, and
numerators `X` of `q + a` and `Y` of `b - q'`, where `q` and `q'` are computed `b r` and `a r`, the
residual of the computed quotients `x` and `y` of `X` and `Y` by `D` is at most
`160 u (|a| + |b|) + 32 η + 66 (|c| + |d|) η`, when `u ≤ 1 / 16` and `η ≤ u`, `η ≤ u |c|`. -/
theorem abs_smith_main_residual_le {a b c d r p D q X q' Y x y u η : ℝ} (hc : c ≠ 0)
    (hcd : |d| ≤ |c|) (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16) (hη : 0 ≤ η) (hηu : η ≤ u)
    (hηc : η ≤ u * |c|)
    (hr : |r - d / c| ≤ u * |d / c| + η) (hp : |p - d * r| ≤ u * |d * r| + η)
    (hD : |D - (p + c)| ≤ u * |p + c|)
    (hq : |q - b * r| ≤ u * |b * r| + η) (hX : |X - (q + a)| ≤ u * |q + a|)
    (hq' : |q' - a * r| ≤ u * |a * r| + η) (hY : |Y - (b - q')| ≤ u * |b - q'|)
    (hx : |x - X / D| ≤ u * |X / D| + η) (hy : |y - Y / D| ≤ u * |Y / D| + η) :
    |c * x - d * y - a| + |d * x + c * y - b| ≤
      160 * u * (|a| + |b|) + 32 * η + 66 * (|c| + |d|) * η := by
  have hcpos := abs_pos.2 hc
  have hρ1 : |d / c| ≤ 1 := by rw [abs_div]; exact (div_le_one hcpos).2 hcd
  have hSc : |c| ≤ |c + d * (d / c)| := by
    rw [show c + d * (d / c) = c * (1 + (d / c) ^ 2) by field_simp, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + (d / c) ^ 2)]
    nlinarith [sq_nonneg (d / c)]
  have hr2 := abs_le_two_of_ratio hρ1 hu hu8 hηu hr
  have hDS := abs_smith_den_le hu hu8 (abs_smith_den_sub_le hu hηu hηc hcd hρ1 hSc hr hr2 hp) hD
  have hXe := abs_smith_num_sub_le (s := 1) hu hu8 hη hηu hρ1 hr hr2 (by simp) hq
    (by rwa [one_mul])
  have hYe := abs_smith_num_sub_le (s := -1) hu hu8 hη hηu hρ1 hr hr2 (by simp) hq'
    (by rwa [show -1 * q' + b = b - q' by ring])
  simp only [one_mul] at hXe
  rw [show b + -1 * a * (d / c) = b - a * (d / c) by ring] at hYe
  have key := abs_smith_residual_le (θ := 7 * u) hc hcd hu (by positivity) (by linarith)
    hDS hXe hYe hx hy
  have e : 4 * ((u + 7 * u) * (2 * (|a| + |b|)) +
      (1 + u) * (6 * u * (|a| + |b|) + 2 * η + (6 * u * (|b| + |a|) + 2 * η))) =
      64 * u * (|a| + |b|) + (1 + u) * (48 * u * (|a| + |b|) + 16 * η) := by ring
  rw [e] at key
  have k₁ : (1 + u) * (48 * u * (|a| + |b|) + 16 * η) ≤ 2 * (48 * u * (|a| + |b|) + 16 * η) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : 0 ≤ (|c| + |d|) * η := by positivity
  linarith

/-- Smith's division as `__divdc3` computes it, when the ratio is tiny: as
`abs_smith_main_residual_le`, but with the numerators `X` of `a + q` and `Y` of `b - q'`, where
`q` and `q'` are computed `d t` and `d t'`, and `t` and `t'` are computed `b / c` and `a / c`. -/
theorem abs_smith_tiny_residual_le {a b c d r p D t q X t' q' Y x y u η : ℝ} (hc : c ≠ 0)
    (hcd : |d| ≤ |c|) (hu : 0 ≤ u) (hu8 : u ≤ 1 / 16) (hη : 0 ≤ η) (hηu : η ≤ u)
    (hηc : η ≤ u * |c|)
    (hr : |r - d / c| ≤ u * |d / c| + η) (hp : |p - d * r| ≤ u * |d * r| + η)
    (hD : |D - (p + c)| ≤ u * |p + c|)
    (ht : |t - b / c| ≤ u * |b / c| + η) (hq : |q - d * t| ≤ u * |d * t| + η)
    (hX : |X - (a + q)| ≤ u * |a + q|)
    (ht' : |t' - a / c| ≤ u * |a / c| + η) (hq' : |q' - d * t'| ≤ u * |d * t'| + η)
    (hY : |Y - (b - q')| ≤ u * |b - q'|)
    (hx : |x - X / D| ≤ u * |X / D| + η) (hy : |y - Y / D| ≤ u * |Y / D| + η) :
    |c * x - d * y - a| + |d * x + c * y - b| ≤
      160 * u * (|a| + |b|) + 32 * η + 66 * (|c| + |d|) * η := by
  have hcpos := abs_pos.2 hc
  have hρ1 : |d / c| ≤ 1 := by rw [abs_div]; exact (div_le_one hcpos).2 hcd
  have hSc : |c| ≤ |c + d * (d / c)| := by
    rw [show c + d * (d / c) = c * (1 + (d / c) ^ 2) by field_simp, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + (d / c) ^ 2)]
    nlinarith [sq_nonneg (d / c)]
  have hr2 := abs_le_two_of_ratio hρ1 hu hu8 hηu hr
  have hDS := abs_smith_den_le hu hu8 (abs_smith_den_sub_le hu hηu hηc hcd hρ1 hSc hr hr2 hp) hD
  have hXe := abs_smith_tiny_num_sub_le (s := 1) hc hcd hu hu8 hη (by simp) ht hq
    (by rwa [one_mul])
  have hYe := abs_smith_tiny_num_sub_le (s := -1) hc hcd hu hu8 hη (by simp) ht' hq'
    (by rwa [show b + -1 * q' = b - q' by ring])
  rw [one_mul] at hXe
  rw [show b + -1 * a * (d / c) = b - a * (d / c) by ring] at hYe
  have key := abs_smith_residual_le (θ := 7 * u) hc hcd hu (by positivity) (by linarith)
    hDS hXe hYe hx hy
  have e : 4 * ((u + 7 * u) * (2 * (|a| + |b|)) +
      (1 + u) * (5 * u * (|a| + |b|) + 2 * η + 4 * |d| * η +
        (5 * u * (|b| + |a|) + 2 * η + 4 * |d| * η))) =
      64 * u * (|a| + |b|) + (1 + u) * (40 * u * (|a| + |b|) + 16 * η + 32 * (|d| * η)) := by
    ring
  rw [e] at key
  have k₁ : (1 + u) * (40 * u * (|a| + |b|) + 16 * η + 32 * (|d| * η)) ≤
      2 * (40 * u * (|a| + |b|) + 16 * η + 32 * (|d| * η)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : 0 ≤ |c| * η := by positivity
  have : 0 ≤ |d| * η := by positivity
  have : 0 ≤ u * (|a| + |b|) := by positivity
  linarith

end BridgeFloat
