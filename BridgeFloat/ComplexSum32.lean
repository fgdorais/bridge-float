/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexSum.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexFloat32
public import BridgeFloat.Sum32
public import BridgeFloat.Real.ComplexNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums and dot products of `ComplexFloat32`s

Error bounds, part by part, for recursive summation `((s + z₁) + z₂) + ⋯` and for the dot
product `((s + z₁ w₁) + z₂ w₂) + ⋯` of `ComplexFloat32`s, as `List.foldl`. With `u = 2 ^ (-24)`
and `n` terms, if the result is finite:

* each part of the sum is within `((1 + u) ^ n - 1) (|s| + ∑ |zᵢ|)` of the exact part, with the
  absolute values of that part;
* if every product `zᵢ wᵢ` satisfies the hypotheses of `ComplexFloat32.abs_mul_sub_le` (each real
  product is zero or at least `2 ^ (-102)` in absolute value), the real part of the dot product is
  within `((1 + u) ^ (n + 3) - 1) (|s.re| + ∑ (|aᵢ cᵢ| + |bᵢ dᵢ|))` of the exact one, and the
  imaginary part within `((1 + u) ^ (n + 3) - 1) (|s.im| + ∑ (|aᵢ dᵢ| + |bᵢ cᵢ|))`, where
  `zᵢ = aᵢ + bᵢ i` and `wᵢ = cᵢ + dᵢ i`.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- The real part of a sum is the sum of the real parts. -/
theorem re_foldl_add (s : ComplexFloat32) (zs : List ComplexFloat32) :
    (zs.foldl (· + ·) s).re = (zs.map re).foldl (· + ·) s.re := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => exact ih (s + z)

/-- The imaginary part of a sum is the sum of the imaginary parts. -/
theorem im_foldl_add (s : ComplexFloat32) (zs : List ComplexFloat32) :
    (zs.foldl (· + ·) s).im = (zs.map im).foldl (· + ·) s.im := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => exact ih (s + z)

/-- Recursive summation: if `zs.foldl (· + ·) s` is finite, each part is within
`((1 + u) ^ n - 1) (|s| + ∑ |zᵢ|)` of the exact part (with the absolute values of that part),
where `n` is the number of terms and `u = 2 ^ (-24)`. -/
theorem abs_foldl_add_sub_le (s : ComplexFloat32) (zs : List ComplexFloat32)
    (h : (zs.foldl (· + ·) s).isFinite) :
    |(zs.foldl (· + ·) s).toComplex.re - (s.toComplex + (zs.map toComplex).sum).re| ≤
        ((1 + 2 ^ (-24 : Int)) ^ zs.length - 1) *
          (|s.re.toReal| + (zs.map fun z => |z.re.toReal|).sum) ∧
      |(zs.foldl (· + ·) s).toComplex.im - (s.toComplex + (zs.map toComplex).sum).im| ≤
        ((1 + 2 ^ (-24 : Int)) ^ zs.length - 1) *
          (|s.im.toReal| + (zs.map fun z => |z.im.toReal|).sum) := by
  have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have hf := (isFinite_iff _).1 h
  rw [re_foldl_add] at hf
  rw [im_foldl_add] at hf
  have k₁ := Float32.abs_toReal_foldl_add_sub_le _ _ hf.1
  have k₂ := Float32.abs_toReal_foldl_add_sub_le _ _ hf.2
  simp only [List.map_map, Function.comp_def, List.length_map] at k₁ k₂
  simp only [toComplex_re, toComplex_im, Complex.add_re, Complex.add_im, hre, him, List.map_map,
    Function.comp_def, re_foldl_add, im_foldl_add]
  exact ⟨k₁, k₂⟩

/-- One term of the complex dot product: under the hypotheses of `abs_mul_sub_le`, each part of
`z * w` is within `((1 + u) ^ 3 - 1)` times the sum of the absolute values of its two exact real
products. -/
theorem abs_mul_sub_le_weight (z w : ComplexFloat32) (h : (z * w).isFinite)
    (h₁ : z.re.toReal * w.re.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.re.toReal * w.re.toReal|)
    (h₂ : z.im.toReal * w.im.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.im.toReal * w.im.toReal|)
    (h₃ : z.re.toReal * w.im.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.re.toReal * w.im.toReal|)
    (h₄ : z.im.toReal * w.re.toReal = 0 ∨ 2 ^ (-102 : Int) ≤ |z.im.toReal * w.re.toReal|) :
    |(z * w).toComplex.re - (z.toComplex * w.toComplex).re| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) *
          (|z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal|) ∧
      |(z * w).toComplex.im - (z.toComplex * w.toComplex).im| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) *
          (|z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal|) := by
  obtain ⟨k₁, k₂⟩ := abs_mul_sub_le z w h h₁ h₂ h₃ h₄
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hu1 : (2 : ℝ) ^ (-24 : Int) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hre : |(z.toComplex * w.toComplex).re| ≤
      |z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal| := by
    simp only [Complex.mul_re, toComplex_re, toComplex_im]; exact abs_sub _ _
  have him : |(z.toComplex * w.toComplex).im| ≤
      |z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal| := by
    simp only [Complex.mul_im, toComplex_re, toComplex_im]; exact abs_add_le _ _
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  have hc : 2 * u + u ^ 2 + 2 * u ^ 2 * (1 + u) ≤ (1 + u) ^ 3 - 1 := by nlinarith
  have hv : 0 ≤ 2 * u + u ^ 2 := by positivity
  constructor
  · generalize |z.re.toReal * w.re.toReal| + |z.im.toReal * w.im.toReal| = W at *
    have hW : 0 ≤ W := (abs_nonneg _).trans hre
    have := mul_le_mul_of_nonneg_left hre hv
    have := mul_le_mul_of_nonneg_right hc hW
    nlinarith
  · generalize |z.re.toReal * w.im.toReal| + |z.im.toReal * w.re.toReal| = W at *
    have hW : 0 ≤ W := (abs_nonneg _).trans him
    have := mul_le_mul_of_nonneg_left him hv
    have := mul_le_mul_of_nonneg_right hc hW
    nlinarith

/-- The dot product of `ComplexFloat32`s: if `ps.foldl (fun t p => t + p.1 * p.2) s` is finite and
every product satisfies the hypotheses of `abs_mul_sub_le`, its real part is within
`((1 + u) ^ (n + 3) - 1) (|s.re| + ∑ (|aᵢ cᵢ| + |bᵢ dᵢ|))` of the exact one and its imaginary part
within `((1 + u) ^ (n + 3) - 1) (|s.im| + ∑ (|aᵢ dᵢ| + |bᵢ cᵢ|))`, where `pᵢ = (aᵢ + bᵢ i,
cᵢ + dᵢ i)`, `n` is the number of terms and `u = 2 ^ (-24)`. -/
theorem abs_foldl_add_mul_sub_le (s : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t p => t + p.1 * p.2) s).isFinite)
    (hp : ∀ p ∈ ps,
      (p.1.re.toReal * p.2.re.toReal = 0 ∨
        2 ^ (-102 : Int) ≤ |p.1.re.toReal * p.2.re.toReal|) ∧
      (p.1.im.toReal * p.2.im.toReal = 0 ∨
        2 ^ (-102 : Int) ≤ |p.1.im.toReal * p.2.im.toReal|) ∧
      (p.1.re.toReal * p.2.im.toReal = 0 ∨
        2 ^ (-102 : Int) ≤ |p.1.re.toReal * p.2.im.toReal|) ∧
      (p.1.im.toReal * p.2.re.toReal = 0 ∨
        2 ^ (-102 : Int) ≤ |p.1.im.toReal * p.2.re.toReal|)) :
    |(ps.foldl (fun t p => t + p.1 * p.2) s).toComplex.re -
        (s.toComplex + (ps.map fun p => p.1.toComplex * p.2.toComplex).sum).re| ≤
        ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) * (|s.re.toReal| +
          (ps.map fun p =>
            |p.1.re.toReal * p.2.re.toReal| + |p.1.im.toReal * p.2.im.toReal|).sum) ∧
      |(ps.foldl (fun t p => t + p.1 * p.2) s).toComplex.im -
        (s.toComplex + (ps.map fun p => p.1.toComplex * p.2.toComplex).sum).im| ≤
        ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 3) - 1) * (|s.im.toReal| +
          (ps.map fun p =>
            |p.1.re.toReal * p.2.im.toReal| + |p.1.im.toReal * p.2.re.toReal|).sum) := by
  have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have e : ps.foldl (fun t p => t + p.1 * p.2) s =
      (ps.map fun p => p.1 * p.2).foldl (· + ·) s := by rw [List.foldl_map]
  rw [e] at h ⊢
  -- every product is finite
  have hf := (isFinite_iff _).1 h
  rw [re_foldl_add, im_foldl_add] at hf
  have fin : ∀ p ∈ ps, (p.1 * p.2).isFinite := fun p hp' => by
    have m : p.1 * p.2 ∈ ps.map fun p => p.1 * p.2 := List.mem_map.2 ⟨p, hp', rfl⟩
    exact (isFinite_iff _).2
      ⟨(Float32.isFinite_of_isFinite_foldl_add hf.1).2 _ (List.mem_map.2 ⟨_, m, rfl⟩),
        (Float32.isFinite_of_isFinite_foldl_add hf.2).2 _ (List.mem_map.2 ⟨_, m, rfl⟩)⟩
  have terms : ∀ p ∈ ps,
      |(p.1 * p.2).toComplex.re - (p.1.toComplex * p.2.toComplex).re| ≤
          ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) *
            (|p.1.re.toReal * p.2.re.toReal| + |p.1.im.toReal * p.2.im.toReal|) ∧
        |(p.1 * p.2).toComplex.im - (p.1.toComplex * p.2.toComplex).im| ≤
          ((1 + 2 ^ (-24 : Int)) ^ 3 - 1) *
            (|p.1.re.toReal * p.2.im.toReal| + |p.1.im.toReal * p.2.re.toReal|) :=
    fun p hp' =>
      have q := hp p hp'
      abs_mul_sub_le_weight p.1 p.2 (fin p hp') q.1 q.2.1 q.2.2.1 q.2.2.2
  obtain ⟨hS₁, hS₂⟩ := abs_foldl_add_sub_le s _ h
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ ps.length := one_le_pow₀ (by linarith)
  have hc : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 3 := one_le_pow₀ (by linarith)
  rw [pow_add]
  simp only [Complex.add_re, Complex.add_im, hre, him, List.map_map, Function.comp_def,
    List.length_map, toComplex_re, toComplex_im] at hS₁ hS₂ ⊢
  constructor
  · obtain ⟨hD, hB⟩ := abs_sum_map_sub_le_weight ps (fun p => (p.1 * p.2).re.toReal)
      (fun p => (p.1.toComplex * p.2.toComplex).re)
      (fun p => |p.1.re.toReal * p.2.re.toReal| + |p.1.im.toReal * p.2.im.toReal|)
      (fun p hp' => by
        simp only [Complex.mul_re, toComplex_re, toComplex_im]; exact abs_sub _ _)
      (fun p hp' => by
        have := (terms p hp').1; rwa [toComplex_re] at this)
    rw [add_sub_cancel] at hB
    exact abs_sum_chain hG hc hS₁ hD hB
  · obtain ⟨hD, hB⟩ := abs_sum_map_sub_le_weight ps (fun p => (p.1 * p.2).im.toReal)
      (fun p => (p.1.toComplex * p.2.toComplex).im)
      (fun p => |p.1.re.toReal * p.2.im.toReal| + |p.1.im.toReal * p.2.re.toReal|)
      (fun p hp' => by
        simp only [Complex.mul_im, toComplex_re, toComplex_im]; exact abs_add_le _ _)
      (fun p hp' => by
        have := (terms p hp').2; rwa [toComplex_im] at this)
    rw [add_sub_cancel] at hB
    exact abs_sum_chain hG hc hS₂ hD hB

/-- The difference `z - ∑ xᵢ yᵢ` has norm at most `‖z‖ + ∑ ‖xᵢ‖ ‖yᵢ‖`, where
`‖z‖ = |z.re| + |z.im|`. -/
theorem abs_sub_sum_le (z : ℂ) (ps : List (ComplexFloat32 × ComplexFloat32)) :
    |(z - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).re| +
      |(z - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).im| ≤
      |z.re| + |z.im| + (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum := by
  induction ps generalizing z with
  | nil => simp
  | cons q l ih =>
    have k := abs_re_add_abs_im_mul_le q.1.toComplex q.2.toComplex
    simp only [toComplex_re, toComplex_im] at k
    have := ih (z - q.1.toComplex * q.2.toComplex)
    have t := abs_re_add_abs_im_add_le z (-(q.1.toComplex * q.2.toComplex))
    simp only [Complex.neg_re, Complex.neg_im, abs_neg] at t
    simp only [List.map_cons, List.sum_cons]
    rw [show z - (q.1.toComplex * q.2.toComplex +
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      p.1.toComplex * p.2.toComplex).sum) = z - q.1.toComplex * q.2.toComplex -
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum by ring]
    rw [← sub_eq_add_neg] at t
    linarith

/-- The sum of the absolute values of the parts of a sum of complex products is at most the sum
of `‖aᵢ‖ ‖bᵢ‖`, where `‖z‖ = |z.re| + |z.im|`. -/
theorem abs_re_add_abs_im_sum_le (ps : List (ComplexFloat32 × ComplexFloat32)) :
    |(ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum.re| +
      |(ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum.im| ≤
      (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum := by
  have := abs_sub_sum_le 0 ps
  simpa only [zero_sub, Complex.neg_re, Complex.neg_im, abs_neg, Complex.zero_re,
    Complex.zero_im, abs_zero, add_zero, zero_add] using this

end ComplexFloat32
