/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Fma
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact operations

A real number is representable in a format when it is `N * 2 ^ E` with `|N| < 2 ^ p` and `E` at
least the minimum exponent. Rounding a representable number gives it back exactly, so `mul` and
`fma` are exact when the exact result is representable. Two consequences:

* multiplying by a power of two `2 ^ k` is exact when `k ≥ 0` or the result is at least the
  smallest normal number;
* the rounding error `a * b - fl(a * b)` of a product is representable when `|a * b|` is at least
  `2 ^ (minExponent + 2 * p - 1)`, so `fma a b (-(a * b))` computes it exactly.
-/

public section

namespace Float.Model.UnpackedFloat

/-- `x` is representable in the format `spec`: `x = N * 2 ^ E` with `|N| < 2 ^ p` and
`E ≥ minExponent`. -/
@[expose] def Representable (spec : Format) (x : ℝ) : Prop :=
  ∃ N : Int, ∃ E : Int, N.natAbs < 2 ^ spec.mantissaBits ∧ spec.minExponent ≤ E ∧ x = N * 2 ^ E

/-- Representable numbers are closed under negation. -/
theorem Representable.neg {spec : Format} {x : ℝ} (h : Representable spec x) :
    Representable spec (-x) := by
  obtain ⟨N, E, hN, hE, rfl⟩ := h
  exact ⟨-N, E, by rwa [Int.natAbs_neg], hE, by push_cast; ring⟩

/-- `0` is representable. -/
theorem representable_zero (spec : Format) : Representable spec 0 :=
  ⟨0, spec.minExponent, by simp, le_refl _, by simp⟩

/-- A canonical finite float has a mantissa of at most `p` bits. -/
theorem mantissa_lt_of_canonical {spec : Format} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : Canonical spec (.finite s m e hm)) : m < 2 ^ spec.mantissaBits := by
  simp only [Canonical, Format.targetExponent, totalExponent] at h
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by lia))

/-- The value of a canonical finite float is representable. -/
theorem representable_toReal (spec : Format) (a : UnpackedFloat) (ha : Canonical spec a) :
    Representable spec a.toReal := by
  cases a with
  | finite s m e hm =>
    refine ⟨s.apply m, e, ?_, minExponent_le_of_canonical ha, ?_⟩
    · cases s <;> simpa [Sign.apply] using mantissa_lt_of_canonical ha
    · rw [Sign.cast_apply]; cases s <;> simp [toReal, Sign.applyReal]
  | _ => exact representable_zero spec

/-- A difference of two multiples of `2 ^ E` is representable if it is less than `2 ^ (E + p)` in
absolute value and `E` is at least the minimum exponent. -/
theorem representable_sub (spec : Format) (A B : Int) (E : Int) (hE : spec.minExponent ≤ E)
    (h : |(A : ℝ) * 2 ^ E - B * 2 ^ E| < 2 ^ (E + spec.mantissaBits)) :
    Representable spec (A * 2 ^ E - B * 2 ^ E) := by
  refine ⟨A - B, E, ?_, hE, by push_cast; ring⟩
  have h2 : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
  rw [show (A : ℝ) * 2 ^ E - B * 2 ^ E = ((A - B : Int) : ℝ) * 2 ^ E by push_cast; ring,
    abs_mul, abs_of_pos h2, zpow_add₀ (by norm_num), zpow_natCast] at h
  have h' : |((A - B : Int) : ℝ)| < 2 ^ spec.mantissaBits := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc h2.le]
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at h'
  exact_mod_cast h'

/-- Rounding `M * 2 ^ e` gives it back when it is representable. -/
theorem toReal_roundWithAccuracy_exact_of_representable (spec : Format) (s : Sign) (M : Nat)
    (e : Int) (hM : 0 < M) (he : e ≤ spec.targetExponent (totalExponent M e))
    (hx : Representable spec (M * 2 ^ e)) :
    (roundWithAccuracy spec s M e .exact).toReal = s.applyReal (M * 2 ^ e) := by
  obtain ⟨N, E, hN, hE, hx⟩ := hx
  have ht' : spec.targetExponent (totalExponent M e) =
      max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := rfl
  generalize ht : spec.targetExponent (totalExponent M e) = t at he ht'
  generalize hk : (t - e).toNat = k
  generalize hR : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R
  obtain ⟨hv, -, -⟩ := toReal_roundWithAccuracy_exact spec s M e hM t ht he k hk R hR
  rw [hv]
  congr 1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < M * 2 ^ e := by positivity
  have hN0 : 0 ≤ N := by
    by_contra h0
    have : (N : ℝ) < 0 := by exact_mod_cast (by lia : N < 0)
    have : (N : ℝ) * 2 ^ E < 0 := mul_neg_of_neg_of_pos this (by positivity)
    linarith
  have hNn : (N : ℝ) = (N.natAbs : ℝ) := by
    conv_lhs => rw [← Int.natAbs_of_nonneg hN0]
    exact Int.cast_natCast _
  rw [hNn] at hx
  generalize N.natAbs = n at hN hx
  -- the target exponent is at most `E`
  have htE : t ≤ E := by
    have h1 : (2 : ℝ) ^ ((M.log2 : Int) + e) < 2 ^ ((spec.mantissaBits : Int) + E) := by
      have hL : ((2 ^ M.log2 : Nat) : ℝ) ≤ M := by
        exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hM)
      have hn : (n : ℝ) < ((2 ^ spec.mantissaBits : Nat) : ℝ) := by exact_mod_cast hN
      push_cast at hL hn
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
      calc (2 : ℝ) ^ M.log2 * 2 ^ e ≤ M * 2 ^ e := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = n * 2 ^ E := hx
        _ < 2 ^ spec.mantissaBits * 2 ^ E := mul_lt_mul_of_pos_right hn (by positivity)
    rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h1
    lia
  -- so `M = n * 2 ^ d * 2 ^ k` with `d = E - t`
  have hk' : (k : Int) = t - e := by rw [← hk]; lia
  generalize hd : (E - t).toNat = d
  have hd' : (d : Int) = E - t := by rw [← hd]; lia
  have hE' : (2 : ℝ) ^ E = 2 ^ d * 2 ^ k * 2 ^ e := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; lia
  have hMeq : M = n * 2 ^ d * 2 ^ k := by
    have : (M : ℝ) = n * 2 ^ d * 2 ^ k := by
      have h2 : (0 : ℝ) < 2 ^ e := by positivity
      rw [hE'] at hx
      field_simp at hx
      linarith
    exact_mod_cast this
  have ⟨hR1, hR2⟩ := ExtendedMantissa.roundedMantissa_shiftRight_exact M k
  rw [hR] at hR1 hR2
  have hP := Nat.two_pow_pos k
  have hP2 : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hP (by decide)
  have hRQ : R = n * 2 ^ d := by
    rw [hMeq] at hR1 hR2
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ k)
      rw [Nat.succ_mul]; lia
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ k)
      rw [Nat.succ_mul]; lia
  rw [hRQ, hx]
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; lia

/-- `round` gives `M * 2 ^ e` back when it is representable. -/
theorem toReal_round_of_representable (spec : Format) (s : Sign) (M : Nat) (e : Int)
    (hM : 0 < M) (hx : Representable spec (M * 2 ^ e)) :
    (round spec s M e).toReal = s.applyReal (M * 2 ^ e) := by
  rw [round_eq]
  generalize hd : (e - spec.targetExponent (totalExponent M e)).toNat = d
  have hM' : 0 < M <<< d := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hM (Nat.two_pow_pos d)
  have htot := totalExponent_shiftLeft M d e hM
  have hval : ((M <<< d : Nat) : ℝ) * 2 ^ (e - d) = M * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num), zpow_natCast]; push_cast
    field_simp
  rw [← hval] at hx ⊢
  exact toReal_roundWithAccuracy_exact_of_representable spec s _ _ hM' (by rw [htot]; lia) hx

/-- `normalize` gives `N * 2 ^ E` back when it is representable. -/
theorem toReal_normalize_of_representable (spec : Format) (N : Int) (E : Int) (zs : Sign)
    (hx : Representable spec (N * 2 ^ E)) : (normalize spec N E zs).toReal = N * 2 ^ E := by
  simp only [normalize]
  split
  · rename_i h
    have hN : N < 0 := Int.compare_eq_lt.mp h
    have hv : Sign.negative.applyReal (((-N).toNat : Nat) * 2 ^ E) = N * 2 ^ E := by
      simp only [Sign.applyReal]
      rw [show (((-N).toNat : Nat) : ℝ) = -N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
      ring
    have hx' : Representable spec (((-N).toNat : Nat) * 2 ^ E) := by
      rw [show (((-N).toNat : Nat) : ℝ) * 2 ^ E = -(N * 2 ^ E) by
        rw [show (((-N).toNat : Nat) : ℝ) = -N by exact_mod_cast Int.toNat_of_nonneg (by lia)]
        ring]
      exact hx.neg
    rw [toReal_round_of_representable spec .negative _ E (by lia) hx', hv]
  · rename_i h
    have hN : N = 0 := Int.compare_eq_eq.mp h
    subst hN
    simp [toReal]
  · rename_i h
    have hN : 0 < N := Int.compare_eq_gt.mp h
    have hc : ((N.toNat : Nat) : ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg (by lia)
    have hx' : Representable spec ((N.toNat : Nat) * 2 ^ E) := by rw [hc]; exact hx
    rw [toReal_round_of_representable spec .positive _ E (by lia) hx']
    simp only [Sign.applyReal, hc]

/-- `mul` is exact when the exact product is representable. -/
theorem toReal_mul_of_representable (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite)
    (hx : Representable spec (a.toReal * b.toReal)) :
    (mul spec a b).toReal = a.toReal * b.toReal := by
  cases a with
  | notANumber | infinity => simp [isFinite] at hfa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ => simp [mul, toReal]
    | finite s₂ m₂ e₂ h₂ => simp [mul, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ => simp [mul, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      simp only [mul]
      have hv : (s₁ * s₂).applyReal (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) =
          (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal := by
        rw [show ((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂) = (m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂) by
          push_cast; rw [zpow_add₀ (by norm_num)]; ring, Sign.applyReal_mul]
        rfl
      have hx' : Representable spec (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) := by
        rw [← hv] at hx
        cases h : s₁ * s₂ <;> rw [h] at hx <;> simp only [Sign.applyReal] at hx
        · simpa using hx.neg
        · exact hx
      rw [toReal_roundWithAccuracy_exact_of_representable spec _ _ _ (Nat.mul_pos h₁ h₂)
        (mul_exponent_le spec m₁ m₂ e₁ e₂ h₁ h₂ ha hb) hx', hv]

/-- `fma` is exact when the exact result is representable. -/
theorem toReal_fma_of_representable (spec : Format) (a b c : UnpackedFloat)
    (ha : Canonical spec a) (hb : Canonical spec b) (hfa : a.isFinite) (hfb : b.isFinite)
    (hfc : c.isFinite) (hx : Representable spec (a.toReal * b.toReal + c.toReal)) :
    (fma spec a b c).toReal = a.toReal * b.toReal + c.toReal := by
  cases a with
  | notANumber | infinity => simp [isFinite] at hfa
  | zero s₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at hfc
      | zero s₃ => simp only [fma]; split <;> simp [toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at hfc
      | zero s₃ => simp only [fma]; split <;> simp [toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, toReal]
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | notANumber | infinity => simp [isFinite] at hfb
    | zero s₂ =>
      cases c with
      | notANumber | infinity => simp [isFinite] at hfc
      | zero s₃ => simp only [fma]; split <;> simp [toReal]
      | finite s₃ m₃ e₃ h₃ => simp [fma, toReal]
    | finite s₂ m₂ e₂ h₂ =>
      have hab : (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal =
          (s₁ * s₂).applyReal (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) := by
        rw [show ((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂) = (m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂) by
          push_cast; rw [zpow_add₀ (by norm_num)]; ring, Sign.applyReal_mul]
        rfl
      cases c with
      | notANumber | infinity => simp [isFinite] at hfc
      | zero s₃ =>
        have h0 : (zero s₃).toReal = 0 := rfl
        rw [h0, add_zero] at hx ⊢
        have := toReal_mul_of_representable spec _ _ ha hb rfl rfl hx
        simpa only [fma, mul] using this
      | finite s₃ m₃ e₃ h₃ =>
        simp only [fma]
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
        rw [← hv] at hx ⊢
        exact toReal_normalize_of_representable spec _ _ _ hx

/-- Applying a sign keeps representability. -/
theorem Representable.applyReal {spec : Format} {x : ℝ} (s : Sign) (h : Representable spec x) :
    Representable spec (s.applyReal x) := by
  cases s
  · exact h.neg
  · exact h

/-- Scaling a canonical float by `2 ^ k` is representable when `k ≥ 0` or the result is at least
the smallest normal number `2 ^ (minExponent + p - 1)`. -/
theorem representable_mul_two_pow (spec : Format) (a : UnpackedFloat) (ha : Canonical spec a)
    (k : Int) (hk : 0 ≤ k ∨ 2 ^ (spec.minExponent + spec.mantissaBits - 1) ≤ |a.toReal * 2 ^ k|) :
    Representable spec (a.toReal * 2 ^ k) := by
  cases a with
  | finite s m e hm =>
    have hlt := mantissa_lt_of_canonical ha
    have he := minExponent_le_of_canonical ha
    have hval : (finite s m e hm).toReal * 2 ^ k = s.applyReal (m * 2 ^ (e + k)) := by
      simp only [toReal]
      rw [zpow_add₀ (by norm_num)]
      cases s <;> simp only [Sign.applyReal] <;> ring
    rw [hval] at hk ⊢
    refine Representable.applyReal s ⟨m, e + k, by simpa using hlt, ?_, by simp⟩
    rcases hk with hk | hk
    · lia
    · rw [Sign.abs_applyReal, abs_of_nonneg (by positivity)] at hk
      have hm' : (m : ℝ) < 2 ^ spec.mantissaBits := by exact_mod_cast hlt
      have : (2 : ℝ) ^ (spec.minExponent + spec.mantissaBits - 1) <
          2 ^ ((spec.mantissaBits : Int) + (e + k)) := by
        calc _ ≤ (m : ℝ) * 2 ^ (e + k) := hk
          _ < 2 ^ spec.mantissaBits * 2 ^ (e + k) :=
            mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) _)
          _ = _ := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at this
      lia
  | _ => simpa [toReal] using representable_zero spec

/-- The rounding error of a product is representable when the product is at least
`2 ^ (minExponent + 2 * p - 1)` in absolute value. -/
theorem representable_mul_sub_mul (spec : Format) (a b : UnpackedFloat) (ha : Canonical spec a)
    (hb : Canonical spec b)
    (hab : 2 ^ (spec.minExponent + 2 * spec.mantissaBits - 1) ≤ |a.toReal * b.toReal|) :
    Representable spec (a.toReal * b.toReal - (mul spec a b).toReal) := by
  have hpos : (0 : ℝ) < 2 ^ (spec.minExponent + 2 * spec.mantissaBits - 1) :=
    zpow_pos (by norm_num) _
  cases a with
  | finite s₁ m₁ e₁ h₁ =>
    cases b with
    | finite s₂ m₂ e₂ h₂ =>
      simp only [mul]
      have hv : (finite s₁ m₁ e₁ h₁).toReal * (finite s₂ m₂ e₂ h₂).toReal =
          (s₁ * s₂).applyReal (((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂)) := by
        rw [show ((m₁ * m₂ : Nat) : ℝ) * 2 ^ (e₁ + e₂) = (m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂) by
          push_cast; rw [zpow_add₀ (by norm_num)]; ring, Sign.applyReal_mul]
        rfl
      rw [hv] at hab ⊢
      have hM : 0 < m₁ * m₂ := Nat.mul_pos h₁ h₂
      have hMlt : m₁ * m₂ < 2 ^ (2 * spec.mantissaBits) := by
        rw [Nat.two_mul, Nat.pow_add]
        exact Nat.mul_lt_mul'' (mantissa_lt_of_canonical ha) (mantissa_lt_of_canonical hb)
      have hte := mul_exponent_le spec m₁ m₂ e₁ e₂ h₁ h₂ ha hb
      generalize m₁ * m₂ = M at hM hMlt hab hte ⊢
      generalize e₁ + e₂ = e at hab hte ⊢
      generalize s₁ * s₂ = s at hab ⊢
      rw [Sign.abs_applyReal, abs_of_nonneg (by positivity)] at hab
      -- the exponent `e` of the exact product is at least the minimum exponent
      have he : spec.minExponent ≤ e := by
        have hM' : (M : ℝ) < 2 ^ (2 * spec.mantissaBits) := by exact_mod_cast hMlt
        have : (2 : ℝ) ^ (spec.minExponent + 2 * spec.mantissaBits - 1) <
            2 ^ (((2 * spec.mantissaBits : Nat) : Int) + e) := by
          calc _ ≤ (M : ℝ) * 2 ^ e := hab
            _ < 2 ^ (2 * spec.mantissaBits) * 2 ^ e :=
              mul_lt_mul_of_pos_right hM' (zpow_pos (by norm_num) _)
            _ = _ := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at this
        lia
      have ht' : spec.targetExponent (totalExponent M e) =
          max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := rfl
      generalize ht : spec.targetExponent (totalExponent M e) = t at hte ht'
      generalize hk : (t - e).toNat = k
      generalize hR : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R
      obtain ⟨hval, -, -⟩ := toReal_roundWithAccuracy_exact spec s M e hM t ht hte k hk R hR
      rw [hval, Sign.applyReal_sub]
      apply Representable.applyReal
      have hk' : (k : Int) = t - e := by rw [← hk]; lia
      have hkp : k ≤ spec.mantissaBits := by
        have := (Nat.log2_lt (Nat.ne_of_gt hM)).2 hMlt
        lia
      have h2t : (R : ℝ) * 2 ^ t = ((R * 2 ^ k : Nat) : Int) * 2 ^ e := by
        push_cast
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 2; lia
      rw [h2t, show ((M : Nat) : ℝ) = ((M : Int) : ℝ) by simp]
      apply representable_sub spec _ _ e he
      have ⟨hR1, hR2⟩ := ExtendedMantissa.roundedMantissa_shiftRight_exact M k
      rw [hR] at hR1 hR2
      have hP2 : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self (Nat.two_pow_pos k) (by decide)
      have hb : |((M : Int) : ℝ) - ((R * 2 ^ k : Nat) : Int)| < 2 ^ k := by
        rw [abs_lt]; push_cast
        have h1 : ((R * 2 ^ k : Nat) : ℝ) ≤ ((M + 2 ^ k / 2 : Nat) : ℝ) := by exact_mod_cast hR1
        have h2 : ((M : Nat) : ℝ) ≤ ((R * 2 ^ k + 2 ^ k / 2 : Nat) : ℝ) := by exact_mod_cast hR2
        have h3 : ((2 ^ k / 2 : Nat) : ℝ) < ((2 ^ k : Nat) : ℝ) := by exact_mod_cast hP2
        push_cast at h1 h2 h3
        constructor <;> linarith
      rw [← sub_mul, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e),
        zpow_add₀ (by norm_num), mul_comm, zpow_natCast]
      calc (2 : ℝ) ^ e * |((M : Int) : ℝ) - ((R * 2 ^ k : Nat) : Int)| < 2 ^ e * 2 ^ k :=
            mul_lt_mul_of_pos_left hb (zpow_pos (by norm_num) _)
        _ ≤ 2 ^ e * 2 ^ spec.mantissaBits :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkp) (by positivity)
    | _ => simp [toReal] at hab; linarith
  | _ => simp [toReal] at hab; linarith

/-- Negation negates the value. -/
theorem toReal_neg (a : UnpackedFloat) : a.neg.toReal = -a.toReal := by
  cases a <;> simp [neg, toReal, Sign.applyReal_neg]

/-- Negation keeps finiteness. -/
theorem isFinite_neg (a : UnpackedFloat) : a.neg.isFinite = a.isFinite := by
  cases a <;> rfl

/-- The absolute value of the value. -/
theorem toReal_abs (a : UnpackedFloat) : a.abs.toReal = |a.toReal| := by
  cases a with
  | finite s m e hm =>
    simp only [abs, toReal, Sign.abs_applyReal]
    rw [abs_of_nonneg (by positivity)]; rfl
  | _ => simp [abs, toReal]

/-- The absolute value keeps finiteness. -/
theorem isFinite_abs (a : UnpackedFloat) : a.abs.isFinite = a.isFinite := by
  cases a <;> rfl

end Float.Model.UnpackedFloat
