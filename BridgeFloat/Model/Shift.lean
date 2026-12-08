/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shifting extended mantissas

Core's `Float.Model` rounds by shifting an `ExtendedMantissa` right one bit at a time, keeping a
round bit and a sticky bit. Starting from an exact mantissa `M`, after `k` shifts the mantissa is
`M / 2 ^ k`, the round bit is bit `k - 1` of `M`, and the sticky bit says whether a lower bit is
set. The rounded mantissa `R` is then within half a unit of `M / 2 ^ k`:
`R * 2 ^ k ≤ M + 2 ^ k / 2` and `M ≤ R * 2 ^ k + 2 ^ k / 2`.
-/

public section

namespace Float.Model.UnpackedFloat.ExtendedMantissa

/-- Shifting by zero bits does nothing. -/
theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

/-- Shifting by `n + 1` bits shifts by `n` bits, then by one more. -/
theorem shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = shiftRightOne (em >>> n) := rfl

/-- After `n` shifts the mantissa is the old one divided by `2 ^ n`. -/
theorem mantissa_shiftRight (em : ExtendedMantissa) (n : Nat) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp [shiftRight_zero]
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [shiftRightOne, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- After `n + 1` shifts the round bit is bit `n` of the old mantissa. -/
theorem roundBit_shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    (em >>> (n + 1)).roundBit = (em.mantissa / 2 ^ n % 2 != 0) := by
  rw [shiftRight_succ]; simp only [shiftRightOne, mantissa_shiftRight]

/-- Starting from an exact mantissa `M`, after `n + 1` shifts the sticky bit says whether
`M % 2 ^ n ≠ 0`. -/
theorem stickyBit_shiftRight_succ_exact (M n : Nat) :
    (ofMantissaAndAccuracy M .exact >>> (n + 1)).stickyBit = (M % 2 ^ n != 0) := by
  induction n with
  | zero =>
    simp [shiftRight_succ, shiftRight_zero, shiftRightOne, ofMantissaAndAccuracy, Nat.mod_one]
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [shiftRightOne, ih, roundBit_shiftRight_succ]
    have := Nat.mod_pow_succ (b := 2) (x := M) (k := n)
    simp only [ofMantissaAndAccuracy] at *
    cases h : M / 2 ^ n % 2 == 0 <;> simp_all <;> grind

/-- Starting from an exact mantissa `M`, after `k` shifts the rounded mantissa `R` is within half
a unit of `M / 2 ^ k`. -/
theorem roundedMantissa_shiftRight_exact (M k : Nat) :
    ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa * 2 ^ k ≤ M + 2 ^ k / 2 ∧
    M ≤ ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa * 2 ^ k + 2 ^ k / 2 := by
  cases k with
  | zero =>
    simp [shiftRight_zero, roundedMantissa, accuracy, ofMantissaAndAccuracy,
      Accuracy.roundToNearestEven]
  | succ k =>
    have hm := mantissa_shiftRight (ofMantissaAndAccuracy M .exact) (k + 1)
    have hr := roundBit_shiftRight_succ (ofMantissaAndAccuracy M .exact) k
    have hs := stickyBit_shiftRight_succ_exact M k
    generalize ofMantissaAndAccuracy M .exact >>> (k + 1) = em at hm hr hs ⊢
    obtain ⟨q, b, s⟩ := em
    simp only [ofMantissaAndAccuracy] at hm hr hs
    have h1 := Nat.mod_pow_succ (b := 2) (x := M) (k := k)
    have h2 := Nat.div_add_mod M (2 ^ (k + 1))
    have h3 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have h4 : M / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have h5 : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [h3]
    subst hm
    have h6 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    cases b <;> cases s <;>
      simp only [roundedMantissa, accuracy, Accuracy.roundToNearestEven] at * <;>
      (rw [h6] at h2 ⊢; rw [h6] at h3
       have h7 := Nat.mod_two_eq_zero_or_one (M / (2 ^ k * 2))
       generalize M / (2 ^ k * 2) = q at *
       generalize M / 2 ^ k % 2 = b at *
       generalize M % 2 ^ k = s at *
       generalize 2 ^ k = P at *
       rcases h7 with h7 | h7 <;> rw [h7] at * <;> grind)

/-- Rounding after `k` shifts gives `M / 2 ^ k` or one more. -/
theorem div_le_roundedMantissa_shiftRight_exact (M k : Nat) :
    M / 2 ^ k ≤ ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa ∧
    ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa ≤ M / 2 ^ k + 1 := by
  have ⟨h1, h2⟩ := roundedMantissa_shiftRight_exact M k
  generalize ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa = R at *
  have hP := Nat.two_pow_pos k
  have h3 := Nat.div_add_mod M (2 ^ k)
  have h4 := Nat.mod_lt M hP
  have h5 : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hP (by decide)
  generalize M / 2 ^ k = q at *
  generalize M % 2 ^ k = r at *
  generalize 2 ^ k = P at *
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    grind
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    grind

/-- Shifting by `n + 1` bits shifts by one bit, then by `n` more. -/
theorem shiftRight_succ' (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = shiftRightOne em >>> n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shiftRight_succ, ih]; rfl

/-- Shifting by `n + 2` bits shifts by two bits, then by `n` more. -/
theorem shiftRight_add_two (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 2) = (em >>> 2) >>> n := by
  rw [shiftRight_succ', shiftRight_succ']; rfl

/-- The offset that encodes an accuracy in two extra exact bits: an approximation `M` with
accuracy `acc` has the same residual bits as the exact mantissa `4 * M + acc.offset` shifted right
by two. -/
@[expose] def _root_.Float.Model.UnpackedFloat.Accuracy.offset : Accuracy → Nat
  | .exact => 0
  | .inexact .lt => 1
  | .inexact .eq => 2
  | .inexact .gt => 3

/-- The offset is less than `4`. -/
theorem _root_.Float.Model.UnpackedFloat.Accuracy.offset_lt (acc : Accuracy) : acc.offset < 4 := by
  rcases acc with _ | (_ | _ | _) <;> simp [Accuracy.offset]

/-- An inexact accuracy is two more exact bits: `M` with accuracy `acc` is the exact mantissa
`4 * M + acc.offset` shifted right by two. -/
theorem ofMantissaAndAccuracy_eq_shiftRight_two (M : Nat) (acc : Accuracy) :
    ofMantissaAndAccuracy M acc = ofMantissaAndAccuracy (4 * M + acc.offset) .exact >>> 2 := by
  rcases acc with _ | (_ | _ | _) <;>
    simp only [ofMantissaAndAccuracy, Accuracy.offset, shiftRight_succ, shiftRight_zero,
      shiftRightOne, mk.injEq] <;> refine ⟨by lia, ?_, ?_⟩ <;> grind

/-- After `k` shifts of `M` with accuracy `acc`, the rounded mantissa is that of the exact
mantissa `4 * M + acc.offset` after `k + 2` shifts. -/
theorem roundedMantissa_shiftRight_eq (M : Nat) (acc : Accuracy) (k : Nat) :
    (ofMantissaAndAccuracy M acc >>> k).roundedMantissa =
      (ofMantissaAndAccuracy (4 * M + acc.offset) .exact >>> (k + 2)).roundedMantissa := by
  rw [shiftRight_add_two, ← ofMantissaAndAccuracy_eq_shiftRight_two]

end Float.Model.UnpackedFloat.ExtendedMantissa
