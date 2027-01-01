/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Rounding.Ops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fused multiply-add on unpacked floats

`fma` rounds the exact value of `a * b + c` once. For canonical operands with a finite result, all
three operands are finite and the result has relative error at most `2 ^ (-p)` or absolute error
at most `2 ^ (minExponent - 1)`.
-/

public section

namespace Float.Model.UnpackedFloat

/-- `normalize` rounds `N * 2 ^ E`, with relative error at most `2 ^ (-p)` or absolute error at
most `2 ^ (minExponent - 1)`. -/
theorem normalize_error' (spec : Format) (N : Int) (E : Int) (zs : Sign) :
    Canonical spec (normalize spec N E zs) ∧ (normalize spec N E zs).isFinite ∧
    (|(normalize spec N E zs).toReal - N * 2 ^ E| ≤
      2 ^ (-(spec.mantissaBits : Int)) * |(N : ℝ) * 2 ^ E| ∨
      |(normalize spec N E zs).toReal - N * 2 ^ E| ≤ 2 ^ (spec.minExponent - 1)) := by
  simp only [normalize]
  split
  · rename_i h
    have hN : N < 0 := Int.compare_eq_lt.mp h
    have hv : Sign.negative.applyReal (((-N).toNat : Nat) * 2 ^ E) = N * 2 ^ E := by
      simp only [Sign.applyReal]
      rw [show (((-N).toNat : Nat) : ℝ) = -N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
      ring
    obtain ⟨h1, h2, h3⟩ := round_error spec .negative (-N).toNat E (by lia)
    rw [hv] at h3
    exact ⟨h1, h2, h3.imp id And.left⟩
  · rename_i h
    have hN : N = 0 := Int.compare_eq_eq.mp h
    subst hN
    simp [Canonical, isFinite, toReal]
  · rename_i h
    have hN : 0 < N := Int.compare_eq_gt.mp h
    have hv : Sign.positive.applyReal ((N.toNat : Nat) * 2 ^ E) = N * 2 ^ E := by
      simp only [Sign.applyReal]
      rw [show ((N.toNat : Nat) : ℝ) = N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
    obtain ⟨h1, h2, h3⟩ := round_error spec .positive N.toNat E (by lia)
    rw [hv] at h3
    exact ⟨h1, h2, h3.imp id And.left⟩

/-- Infinities and `NaN` are absorbing for `fma`: a finite result has finite operands. -/
theorem isFinite_of_isFinite_fma (spec : Format) (a b c : UnpackedFloat)
    (hf : (fma spec a b c).isFinite) : a.isFinite ∧ b.isFinite ∧ c.isFinite := by
  cases a <;> cases b <;> cases c <;> simp only [fma] at hf <;> (try split at hf) <;>
    simp_all [isFinite]

/-- Absorbing and standard model for `fma`: if `fma a b c` is finite, so are `a`, `b` and `c`, and
the result is `a * b + c` rounded once, with relative error at most `2 ^ (-p)` or absolute error
at most `2 ^ (minExponent - 1)`. -/
theorem fma_error (spec : Format) (a b c : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hc : Canonical spec c) (hf : (fma spec a b c).isFinite) :
    a.isFinite ∧ b.isFinite ∧ c.isFinite ∧ Canonical spec (fma spec a b c) ∧
    (|(fma spec a b c).toReal - (a.toReal * b.toReal + c.toReal)| ≤
        2 ^ (-(spec.mantissaBits : Int)) * |a.toReal * b.toReal + c.toReal| ∨
      |(fma spec a b c).toReal - (a.toReal * b.toReal + c.toReal)| ≤
        2 ^ (spec.minExponent - 1)) := by
  obtain ⟨fa, fb, fc⟩ := isFinite_of_isFinite_fma spec a b c hf
  refine ⟨fa, fb, fc, ?_⟩
  cases a with
  | notANumber | infinity => simp [isFinite] at fa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at fb
    | zero s₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at fc
      | zero s₃ => simp only [fma]; split <;> simp [Canonical, toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, hc, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at fc
      | zero s₃ => simp only [fma]; split <;> simp [Canonical, toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, hc, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at fb
    | zero s₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at fc
      | zero s₃ => simp only [fma]; split <;> simp [Canonical, toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, hc, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      have hab : (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal =
          (s₁ * s₂).applyReal (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) := by
        rw [show ((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂) = (m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂) by
          push_cast; rw [zpow_add₀ (by norm_num)]; ring, Sign.applyReal_mul]
        rfl
      cases c with
      | notANumber | infinity => simp [isFinite] at fc
      | zero s₃ =>
        simp only [fma]
        obtain ⟨c, _, err⟩ := roundWithAccuracy_exact_error spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂)
          (Nat.mul_pos h₁ h₂) (mul_exponent_le spec m₁ m₂ e₁ e₂ h₁ h₂ ha hb)
        refine ⟨c, ?_⟩
        have h0 : (zero s₃).toReal = 0 := rfl
        rw [h0, add_zero, hab]
        exact err.imp id And.left
      | finite s₃ m₃ e₃ h₃ =>
        simp only [fma]
        obtain ⟨c, _, err⟩ := normalize_error' spec
          ((s₁ * s₂).apply (decreaseExponent (m₁ * m₂) (e₁ + e₂) (min (e₁ + e₂) e₃)).1 +
            s₃.apply (decreaseExponent m₃ e₃ (min (e₁ + e₂) e₃)).1) (min (e₁ + e₂) e₃) .positive
        refine ⟨c, ?_⟩
        have hv : (((s₁ * s₂).apply (decreaseExponent (m₁ * m₂) (e₁ + e₂)
            (min (e₁ + e₂) e₃)).1 + s₃.apply (decreaseExponent m₃ e₃ (min (e₁ + e₂) e₃)).1 :
              Int) : ℝ) * 2 ^ min (e₁ + e₂) e₃ =
            (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal +
              (finite s₃ m₃ e₃ h₃).toReal := by
          push_cast
          rw [Sign.cast_apply, Sign.cast_apply, add_mul, hab]
          simp only [toReal]
          congr 1
          · cases s₁ * s₂ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
              rw [decreaseExponent_val _ _ _ (min_le_left ..)]
          · cases s₃ <;> simp only [Sign.applyReal, neg_mul, Int.cast_natCast] <;>
              rw [decreaseExponent_val _ _ _ (min_le_right ..)]
        rw [hv] at err
        exact err

end Float.Model.UnpackedFloat
