/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Model.Shift

/-!
# Rounding an exact mantissa

`roundWithAccuracy spec s M e .exact` rounds `M * 2 ^ e` to the format `spec`. With `t` the target
exponent of `M * 2 ^ e` and `R` the mantissa rounded at `t`, the result has the value `R * 2 ^ t`
and is in canonical form, provided `e ≤ t` (the rounding only drops bits). `round` first shifts the
mantissa left so that `e ≤ t` always holds.
-/

public section


namespace Float.Model

/-- A format has at least two mantissa bits, counting the implicit one. -/
theorem Format.two_le_mantissaBits (spec : Format) : 2 ≤ spec.mantissaBits := by
  have := spec.hm; simp only [Format.mantissaBits]; lia

/-- The target exponent is never below the minimum exponent. -/
theorem Format.minExponent_le_targetExponent (spec : Format) (T : Int) :
    spec.minExponent ≤ spec.targetExponent T := Int.le_max_right ..

namespace UnpackedFloat
open ExtendedMantissa

/-- Rounding `M * 2 ^ e` with `e ≤ t`, where `t` is the target exponent: with `R` the mantissa
rounded after `k = t - e` shifts, the result is the zero of sign `s` when `R = 0`, and otherwise a
canonical finite float of sign `s` whose value `F * 2 ^ E` is `R * 2 ^ t`. -/
theorem roundWithAccuracy_exact (spec : Format) (s : Sign) (M : Nat) (e : Int) (hM : 0 < M)
    (t : Int) (ht : spec.targetExponent (totalExponent M e) = t) (he : e ≤ t)
    (k : Nat) (hk : (t - e).toNat = k)
    (R : Nat) (hR : (ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R) :
    match roundWithAccuracy spec s M e .exact with
    | .zero s' => s' = s ∧ R = 0
    | .finite s' F E _ => s' = s ∧ t ≤ E ∧ F * 2 ^ (E - t).toNat = R ∧
        E = spec.targetExponent (totalExponent F E)
    | _ => False := by
  have hp := spec.two_le_mantissaBits
  have ht' : t = max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := ht.symm
  have hL1 := Nat.lt_log2_self (n := M)
  have hL2 := Nat.log2_self_le (Nat.ne_of_gt hM)
  have hk' : (k : Int) = t - e := by rw [← hk]; exact Int.toNat_of_nonneg (by lia)
  have ⟨hR1, hR2⟩ := div_le_roundedMantissa_shiftRight_exact M k
  rw [hR] at hR1 hR2
  have hRp : R ≤ 2 ^ spec.mantissaBits := by
    have : M / 2 ^ k < 2 ^ spec.mantissaBits := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hL1 (Nat.pow_le_pow_right (by decide) (by lia))
    lia
  have hRn : (M.log2 : Int) + 1 + e - spec.mantissaBits ≥ spec.minExponent →
      2 ^ (spec.mantissaBits - 1) ≤ R := by
    intro hn
    have : 2 ^ (spec.mantissaBits - 1) ≤ M / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hL2
    lia
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, mantissa_shiftRight]
  have he' : e + (k : Int) = t := by lia
  simp only [ofMantissaAndAccuracy] at hR
  simp only [ht, hk, he', ofMantissaAndAccuracy, hR]
  have hmin := spec.minExponent_le_targetExponent (totalExponent M e)
  rw [ht] at hmin
  by_cases hRe : R = 2 ^ spec.mantissaBits
  · -- the rounded mantissa overflowed to `2 ^ p`: one more exact shift
    have hk2 : (spec.targetExponent (totalExponent R t) - t).toNat = 1 := by
      simp only [Format.targetExponent, totalExponent, hRe, Nat.log2_two_pow]; lia
    have hF : R / 2 ^ 1 = 2 ^ (spec.mantissaBits - 1) := by
      have : 2 ^ spec.mantissaBits = 2 ^ (spec.mantissaBits - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; lia
      rw [hRe, Nat.pow_one, this, Nat.mul_div_cancel _ (by decide)]
    have hF0 : 2 ^ (spec.mantissaBits - 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    simp only [hk2, hF, hF0, ↓reduceDIte]
    refine ⟨trivial, by lia, ?_, ?_⟩
    · have : ((t + ((1 : Nat) : Int)) - t).toNat = 1 := by lia
      rw [this, hRe, Nat.pow_one, ← Nat.pow_succ]; congr 1; lia
    · simp only [Format.targetExponent, totalExponent, Nat.log2_two_pow]; lia
  · have hk2 : (spec.targetExponent (totalExponent R t) - t).toNat = 0 := by
      simp only [Format.targetExponent, totalExponent]
      by_cases h0 : R = 0
      · simp only [h0, Nat.log2_zero]; grind
      · have := (Nat.log2_lt h0).2 (Nat.lt_of_le_of_ne hRp hRe); grind
    simp only [hk2, Nat.pow_zero, Nat.div_one]
    by_cases h0 : R = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      refine ⟨trivial, by lia, by simp, ?_⟩
      simp only [Format.targetExponent, totalExponent]
      by_cases hn : (M.log2 : Int) + 1 + e - spec.mantissaBits ≥ spec.minExponent
      · have h1 := hRn hn
        have h2 : R.log2 = spec.mantissaBits - 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by
            have : spec.mantissaBits - 1 + 1 = spec.mantissaBits := by lia
            rw [Nat.succ_eq_add_one, this]; lia))) ((Nat.le_log2 h0).2 h1)
        rw [h2]; grind
      · have := (Nat.log2_lt h0).2 (Nat.lt_of_le_of_ne hRp hRe); grind

/-- The left shift in `round` keeps the total exponent, so the target exponent is unchanged. -/
theorem totalExponent_shiftLeft (M d : Nat) (e : Int) (hM : 0 < M) :
    totalExponent (M <<< d) (e - d) = totalExponent M e := by
  simp only [totalExponent, Nat.shiftLeft_eq]
  have : (M * 2 ^ d).log2 = M.log2 + d := by
    have h0 : M * 2 ^ d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hM (Nat.two_pow_pos d))
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.log2_lt h0]
      calc M * 2 ^ d < 2 ^ (M.log2 + 1) * 2 ^ d :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos d)
        _ = 2 ^ (M.log2 + d).succ := by rw [← Nat.pow_add]; congr 1; lia
    · rw [Nat.le_log2 h0, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hM))
  rw [this]; lia

/-- `round` is `roundWithAccuracy` after a left shift that brings the exponent down to the target
exponent, when it is above it. -/
theorem round_eq (spec : Format) (s : Sign) (M : Nat) (e : Int) :
    round spec s M e = roundWithAccuracy spec s (M <<< (e - spec.targetExponent
      (totalExponent M e)).toNat) (e - (e - spec.targetExponent (totalExponent M e)).toNat)
      .exact := rfl

/-- `4 * M + c` with `c < 4` has two more bits than a positive `M`. -/
theorem log2_four_mul_add (M c : Nat) (hM : 0 < M) (hc : c < 4) :
    (4 * M + c).log2 = M.log2 + 2 := by
  have h0 : 4 * M + c ≠ 0 := by lia
  have hL1 := Nat.lt_log2_self (n := M)
  have hL2 := Nat.log2_self_le (Nat.ne_of_gt hM)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt h0, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    rw [Nat.pow_succ] at hL1; lia
  · rw [Nat.le_log2 h0, Nat.pow_succ, Nat.pow_succ]; lia

/-- Two extra exact bits leave the target exponent unchanged, as long as rounding only drops
bits. -/
theorem targetExponent_four_mul_add (spec : Format) (M c : Nat) (e : Int) (hc : c < 4)
    (hN : 0 < 4 * M + c) (he : e ≤ spec.targetExponent (totalExponent M e)) :
    spec.targetExponent (totalExponent (4 * M + c) (e - 2)) =
      spec.targetExponent (totalExponent M e) := by
  have hp := spec.two_le_mantissaBits
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hc' : c.log2 ≤ 1 := by
      apply Nat.le_of_lt_succ; rw [Nat.log2_lt (by lia)]; lia
    simp only [Format.targetExponent, totalExponent, Nat.mul_zero, Nat.zero_add,
      Nat.log2_zero] at he ⊢
    lia
  · simp only [Format.targetExponent, totalExponent, log2_four_mul_add M c hM hc]
    lia

/-- Rounding `M` with accuracy `acc` is rounding the exact mantissa `4 * M + acc.offset` two bits
further down, as long as rounding only drops bits. -/
theorem roundWithAccuracy_eq_exact (spec : Format) (s : Sign) (M : Nat) (e : Int) (acc : Accuracy)
    (hN : 0 < 4 * M + acc.offset) (he : e ≤ spec.targetExponent (totalExponent M e)) :
    roundWithAccuracy spec s M e acc =
      roundWithAccuracy spec s (4 * M + acc.offset) (e - 2) .exact := by
  have ht := targetExponent_four_mul_add spec M acc.offset e acc.offset_lt hN he
  have hs : shiftToTargetExponent spec M e acc =
      shiftToTargetExponent spec (4 * M + acc.offset) (e - 2) .exact := by
    simp only [shiftToTargetExponent, shiftToExponent, ht]
    generalize spec.targetExponent (totalExponent M e) = t at he
    have hk : (t - (e - 2)).toNat = (t - e).toNat + 2 := by lia
    rw [hk, ExtendedMantissa.shiftRight_add_two,
      ← ExtendedMantissa.ofMantissaAndAccuracy_eq_shiftRight_two]
    congr 1; lia
  simp only [roundWithAccuracy]; rw [hs]

end UnpackedFloat
end Float.Model
