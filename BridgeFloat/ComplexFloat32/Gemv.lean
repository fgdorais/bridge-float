/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Generated from BridgeFloat/ComplexFloat64/Gemv.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexFloat32.MulTextbook
public import BridgeFloat.ComplexFloat32.Sum
public import BridgeFloat.Real.BLAS.ComplexGemv
public import BridgeFloat.Real.BLAS.Gemv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex gemv

Error bounds for one element of complex `gemv` without transpose, as the reference BLAS computes
it when the result is finite: `((s + (α x₁) a₁) + (α x₂) a₂) + ⋯`, with the textbook product
`ComplexFloat32.mulTextbook`. With `u = 2 ^ (-24)`, `η = 2 ^ (-150)`, `n` terms and
`‖z‖₁ = |z.re| + |z.im|`, if the result is finite, each part is within
`((1 + u) ^ (n + 6) - 1) (|s| + ‖α‖₁ ∑ ‖xᵢ‖₁ ‖aᵢ‖₁) + 2 (1 + u) ^ (n + 5) η ∑ ‖aᵢ‖₁ +
2 (1 + u) ^ (n + 1) n η`
of the exact part, where `|s|` is the absolute value of that part of `s`.
-/

public section

namespace ComplexFloat32

open BridgeFloat

/-- One term of complex `gemv`: if `mulTextbook (mulTextbook α x) a` is finite, each part is
within `((1 + u) ^ 6 - 1) ‖α‖₁ ‖x‖₁ ‖a‖₁ + 2 (1 + u) ^ 5 η ‖a‖₁ + 2 (1 + u) η` of the exact part of
`α x a`, where `‖z‖₁ = |z.re| + |z.im|`, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_mulTextbook_mulTextbook_sub_le (α x a : ComplexFloat32)
    (h : (mulTextbook (mulTextbook α x) a).isFinite) :
    |(mulTextbook (mulTextbook α x) a).re.toReal -
        (α.toComplex * x.toComplex * a.toComplex).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 6 - 1) * (‖α‖₁ * (‖x‖₁ * ‖a‖₁)) +
        2 * (1 + 2 ^ (-24 : Int)) ^ 5 * 2 ^ (-150 : Int) * ‖a‖₁ +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) ∧
    |(mulTextbook (mulTextbook α x) a).im.toReal -
        (α.toComplex * x.toComplex * a.toComplex).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ 6 - 1) * (‖α‖₁ * (‖x‖₁ * ‖a‖₁)) +
        2 * (1 + 2 ^ (-24 : Int)) ^ 5 * 2 ^ (-150 : Int) * ‖a‖₁ +
        2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
  obtain ⟨ht, -, hc₁, hc₂⟩ := abs_mulTextbook_sub_le _ _ h
  obtain ⟨-, -, ht₁, ht₂⟩ := abs_mulTextbook_sub_le _ _ ht
  simp only [toComplex_re, toComplex_im, Complex.mul_re, Complex.mul_im] at hc₁ hc₂ ht₁ ht₂ ⊢
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hη : (0 : ℝ) ≤ 2 ^ (-150 : Int) := by positivity
  generalize (mulTextbook (mulTextbook α x) a).re.toReal = c₁ at *
  generalize (mulTextbook (mulTextbook α x) a).im.toReal = c₂ at *
  generalize (mulTextbook α x).re.toReal = t₁ at *
  generalize (mulTextbook α x).im.toReal = t₂ at *
  generalize α.re.toReal = ar at *
  generalize α.im.toReal = ai at *
  generalize x.re.toReal = xr at *
  generalize x.im.toReal = xi at *
  generalize a.re.toReal = br at *
  generalize a.im.toReal = bi at *
  generalize (2 : ℝ) ^ (-24 : Int) = u at *
  generalize (2 : ℝ) ^ (-150 : Int) = η at *
  have hv : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
  have hE : 0 ≤ 2 * (1 + u) * η := by positivity
  have hA : |ar * xr - ai * xi| + |ar * xi + ai * xr| ≤ (|ar| + |ai|) * (|xr| + |xi|) := by
    have := abs_sub ar xr; have := abs_sub (ar * xr) (ai * xi)
    have := abs_add_le (ar * xi) (ai * xr)
    simp only [abs_mul] at *
    nlinarith
  have hB₁ : |ar * xr| + |ai * xi| ≤ (|ar| + |ai|) * (|xr| + |xi|) := by
    simp only [abs_mul]; nlinarith [abs_nonneg ar, abs_nonneg ai, abs_nonneg xr, abs_nonneg xi]
  have hB₂ : |ar * xi| + |ai * xr| ≤ (|ar| + |ai|) * (|xr| + |xi|) := by
    simp only [abs_mul]; nlinarith [abs_nonneg ar, abs_nonneg ai, abs_nonneg xr, abs_nonneg xi]
  have h₁ : |t₁ - (ar * xr - ai * xi)| ≤
      ((1 + u) ^ 2 - 1) * ((|ar| + |ai|) * (|xr| + |xi|)) + 2 * (1 + u) * η :=
    ht₁.trans (by have := mul_le_mul_of_nonneg_left hB₁ hv; linarith)
  have h₂ : |t₂ - (ar * xi + ai * xr)| ≤
      ((1 + u) ^ 2 - 1) * ((|ar| + |ai|) * (|xr| + |xi|)) + 2 * (1 + u) * η :=
    ht₂.trans (by have := mul_le_mul_of_nonneg_left hB₂ hv; linarith)
  -- constants
  have c₆ : 2 * ((1 + u) ^ 2 - 1) + 2 * ((1 + u) ^ 2 - 1) ^ 2 ≤ (1 + u) ^ 6 - 1 := by
    have : 0 ≤ ((1 + u) ^ 2 - 1) ^ 2 * (1 + u) ^ 2 := by positivity
    nlinarith
  have c₅ : (1 + 2 * ((1 + u) ^ 2 - 1)) * (2 * (1 + u) * η) ≤ 2 * (1 + u) ^ 5 * η := by
    have : 0 ≤ ((1 + u) ^ 2 - 1) ^ 2 * (2 * (1 + u) * η) := by positivity
    nlinarith
  have hA₀ : 0 ≤ (|ar| + |ai|) * (|xr| + |xi|) := by positivity
  have hb : 0 ≤ |br| + |bi| := by positivity
  have fin : ∀ {b₁ b₂ c : ℝ}, |b₁| + |b₂| = |br| + |bi| →
      |c - (t₁ * b₁ + t₂ * b₂)| ≤ ((1 + u) ^ 2 - 1) * (|t₁ * b₁| + |t₂ * b₂|) + 2 * (1 + u) * η →
      |c - ((ar * xr - ai * xi) * b₁ + (ar * xi + ai * xr) * b₂)| ≤
        ((1 + u) ^ 6 - 1) * ((|ar| + |ai|) * ((|xr| + |xi|) * (|br| + |bi|))) +
          2 * (1 + u) ^ 5 * η * (|br| + |bi|) + 2 * (1 + u) * η := fun hbb hc => by
    have := abs_mul_mul_part_step hv hE hA h₁ h₂ hc
    rw [hbb] at this
    have := mul_le_mul_of_nonneg_right c₆ (mul_nonneg hA₀ hb)
    have := mul_le_mul_of_nonneg_right c₅ hb
    nlinarith
  constructor
  · have := @fin br (-bi) c₁ (by rw [abs_neg])
      (by rw [abs_mul t₂ (-bi), abs_neg, ← abs_mul,
        show t₁ * br + t₂ * -bi = t₁ * br - t₂ * bi by ring]; exact hc₁)
    rwa [show (ar * xr - ai * xi) * br + (ar * xi + ai * xr) * -bi =
      (ar * xr - ai * xi) * br - (ar * xi + ai * xr) * bi by ring] at this
  · exact @fin bi br c₂ (add_comm _ _) hc₂

/-- One element of complex `gemv` without transpose: if
`ps.foldl (fun t p => t + mulTextbook (mulTextbook α p.1) p.2) s` is finite, each part is within
`((1 + u) ^ (n + 6) - 1) (|s| + ‖α‖₁ ∑ ‖xᵢ‖₁ ‖aᵢ‖₁) + 2 (1 + u) ^ (n + 5) η ∑ ‖aᵢ‖₁ +
2 (1 + u) ^ (n + 1) n η`
of the same part of `s + α ∑ xᵢ aᵢ`, where `pᵢ = (xᵢ, aᵢ)`, `|s|` is the absolute value of that
part of `s`, `‖z‖₁ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_gemv_sub_le (α s : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t p => t + mulTextbook (mulTextbook α p.1) p.2) s).isFinite) :
    |(ps.foldl (fun t p => t + mulTextbook (mulTextbook α p.1) p.2) s).toComplex.re -
        (s.toComplex + (ps.map fun p => α.toComplex * p.1.toComplex * p.2.toComplex).sum).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 6) - 1) * (|s.re.toReal| +
          ‖α‖₁ * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) * 2 ^ (-150 : Int) *
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.2‖₁).sum +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) ∧
    |(ps.foldl (fun t p => t + mulTextbook (mulTextbook α p.1) p.2) s).toComplex.im -
        (s.toComplex + (ps.map fun p => α.toComplex * p.1.toComplex * p.2.toComplex).sum).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 6) - 1) * (|s.im.toReal| +
          ‖α‖₁ * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) * 2 ^ (-150 : Int) *
          (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.2‖₁).sum +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) := by
  have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have e : ps.foldl (fun t p => t + mulTextbook (mulTextbook α p.1) p.2) s =
      (ps.map fun p => mulTextbook (mulTextbook α p.1) p.2).foldl (· + ·) s := by
    rw [List.foldl_map]
  rw [e] at h ⊢
  have hf := (isFinite_iff _).1 h
  rw [re_foldl_add, im_foldl_add, List.map_map, List.map_map] at hf
  have fin : ∀ p ∈ ps, (mulTextbook (mulTextbook α p.1) p.2).isFinite := fun p hp => by
    have m₁ : (mulTextbook (mulTextbook α p.1) p.2).re ∈
        ps.map (re ∘ fun p => mulTextbook (mulTextbook α p.1) p.2) := List.mem_map.2 ⟨p, hp, rfl⟩
    have m₂ : (mulTextbook (mulTextbook α p.1) p.2).im ∈
        ps.map (im ∘ fun p => mulTextbook (mulTextbook α p.1) p.2) := List.mem_map.2 ⟨p, hp, rfl⟩
    exact (isFinite_iff _).2 ⟨(Float32.isFinite_of_isFinite_foldl_add hf.1).2 _ m₁,
      (Float32.isFinite_of_isFinite_foldl_add hf.2).2 _ m₂⟩
  have hW : ∀ p ∈ ps, ‖α.toComplex * p.1.toComplex * p.2.toComplex‖₁ ≤ ‖α‖₁ * (‖p.1‖₁ * ‖p.2‖₁) :=
    fun p _ => by
      have k₁ := abs_re_add_abs_im_mul_le (α.toComplex * p.1.toComplex) p.2.toComplex
      have k₂ := abs_re_add_abs_im_mul_le α.toComplex p.1.toComplex
      simp only [toComplex_re, toComplex_im] at k₁ k₂ ⊢
      have := mul_le_mul_of_nonneg_right k₂
        (add_nonneg (abs_nonneg p.2.re.toReal) (abs_nonneg p.2.im.toReal))
      nlinarith
  have hk : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 6 - 1 := by
    have : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 6 :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
                      linarith)
    linarith
  have kr := Float32.abs_toReal_foldl_add_map_sub_le s.re ps
    (fun p => (mulTextbook (mulTextbook α p.1) p.2).re)
    (fun p => (α.toComplex * p.1.toComplex * p.2.toComplex).re)
    (fun p => ‖α‖₁ * (‖p.1‖₁ * ‖p.2‖₁))
    (fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.2‖₁) hk
    hf.1
    (fun p hp => by have := hW p hp; have := abs_nonneg (α.toComplex * p.1.toComplex *
      p.2.toComplex).im; linarith)
    (fun p hp => (abs_mulTextbook_mulTextbook_sub_le α p.1 p.2 (fin p hp)).1)
  have ki := Float32.abs_toReal_foldl_add_map_sub_le s.im ps
    (fun p => (mulTextbook (mulTextbook α p.1) p.2).im)
    (fun p => (α.toComplex * p.1.toComplex * p.2.toComplex).im)
    (fun p => ‖α‖₁ * (‖p.1‖₁ * ‖p.2‖₁))
    (fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.2‖₁) hk
    hf.2
    (fun p hp => by have := hW p hp; have := abs_nonneg (α.toComplex * p.1.toComplex *
      p.2.toComplex).re; linarith)
    (fun p hp => (abs_mulTextbook_mulTextbook_sub_le α p.1 p.2 (fin p hp)).2)
  rw [List.sum_map_mul_left] at kr ki
  simp only [toComplex_re, toComplex_im, Complex.add_re, Complex.add_im, hre, him,
    re_foldl_add, im_foldl_add, List.map_map, Function.comp_def] at kr ki ⊢
  constructor
  · refine kr.trans (le_of_eq ?_)
    ring
  · refine ki.trans (le_of_eq ?_)
    ring

/-- A dot product with the textbook product: if
`ps.foldl (fun t p => t + mulTextbook p.1 p.2) ⟨0, 0⟩` is finite, each part is within
`((1 + u) ^ (n + 2) - 1) ∑ ‖aᵢ‖₁ ‖xᵢ‖₁ + 2 (1 + u) ^ (n + 1) n η` of the same part of `∑ aᵢ xᵢ`,
where `pᵢ = (aᵢ, xᵢ)`, `‖z‖₁ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. -/
theorem abs_dotTextbook_sub_le (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t + mulTextbook p.1 p.2)
      (⟨0, 0⟩ : ComplexFloat32)).isFinite) :
    |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t + mulTextbook p.1 p.2)
      (⟨0, 0⟩ : ComplexFloat32)).toComplex.re -
        (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum.re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
        (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) ∧
    |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t + mulTextbook p.1 p.2)
      (⟨0, 0⟩ : ComplexFloat32)).toComplex.im -
        (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum.im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
        (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) := by
  have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have e : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t + mulTextbook p.1 p.2)
      (⟨0, 0⟩ : ComplexFloat32) =
      (ps.map fun p => mulTextbook p.1 p.2).foldl (· + ·) ⟨0, 0⟩ := by
    rw [List.foldl_map]
  rw [e] at h ⊢
  have hf := (isFinite_iff _).1 h
  rw [re_foldl_add, im_foldl_add, List.map_map, List.map_map] at hf
  have fin : ∀ p ∈ ps, (mulTextbook p.1 p.2).isFinite := fun p hp => by
    have m₁ : (mulTextbook p.1 p.2).re ∈ ps.map (re ∘ fun p => mulTextbook p.1 p.2) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    have m₂ : (mulTextbook p.1 p.2).im ∈ ps.map (im ∘ fun p => mulTextbook p.1 p.2) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    exact (isFinite_iff _).2 ⟨(Float32.isFinite_of_isFinite_foldl_add hf.1).2 _ m₁,
      (Float32.isFinite_of_isFinite_foldl_add hf.2).2 _ m₂⟩
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hv : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 - 1 := by nlinarith
  have hW : ∀ p ∈ ps, ‖p.1.toComplex * p.2.toComplex‖₁ ≤ ‖p.1‖₁ * ‖p.2‖₁ := fun p _ => by
    have := abs_re_add_abs_im_mul_le p.1.toComplex p.2.toComplex
    simpa only [toComplex_re, toComplex_im] using this
  have hP : ∀ {a b c d : ℝ}, |a * b| + |c * d| ≤ (|a| + |c|) * (|b| + |d|) := fun {a b c d} => by
    simp only [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hP' : ∀ {a b c d : ℝ}, |a * d| + |c * b| ≤ (|a| + |c|) * (|b| + |d|) := fun {a b c d} => by
    simp only [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have kr := Float32.abs_toReal_foldl_add_map_sub_le (0 : Float32) ps
    (fun p => (mulTextbook p.1 p.2).re) (fun p => (p.1.toComplex * p.2.toComplex).re)
    (fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁)
    (fun p => 0) (k₂ := 0) (k₃ := 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) hv hf.1
    (fun p hp => by have := hW p hp; have := abs_nonneg (p.1.toComplex * p.2.toComplex).im
                    linarith)
    (fun p hp => by
      have := (abs_mulTextbook_sub_le p.1 p.2 (fin p hp)).2.2.1
      have := mul_le_mul_of_nonneg_left (hP (a := p.1.re.toReal) (b := p.2.re.toReal)
        (c := p.1.im.toReal) (d := p.2.im.toReal)) hv
      linarith)
  have ki := Float32.abs_toReal_foldl_add_map_sub_le (0 : Float32) ps
    (fun p => (mulTextbook p.1 p.2).im) (fun p => (p.1.toComplex * p.2.toComplex).im)
    (fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁)
    (fun p => 0) (k₂ := 0) (k₃ := 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) hv hf.2
    (fun p hp => by have := hW p hp; have := abs_nonneg (p.1.toComplex * p.2.toComplex).re
                    linarith)
    (fun p hp => by
      have := (abs_mulTextbook_sub_le p.1 p.2 (fin p hp)).2.2.2
      have := mul_le_mul_of_nonneg_left (hP' (a := p.1.re.toReal) (b := p.2.re.toReal)
        (c := p.1.im.toReal) (d := p.2.im.toReal)) hv
      linarith)
  rw [Float32.toReal_zero, abs_zero, zero_add, zero_add] at kr ki
  simp only [toComplex_re, toComplex_im, hre, him, re_foldl_add, im_foldl_add, List.map_map,
    Function.comp_def] at kr ki ⊢
  constructor
  · refine kr.trans (le_of_eq ?_)
    ring
  · refine ki.trans (le_of_eq ?_)
    ring

/-- One element of complex `gemv` with transpose: if
`b + mulTextbook α (ps.foldl (fun t p => t + mulTextbook p.1 p.2) ⟨0, 0⟩)` is finite, each part is
within `((1 + u) ^ (n + 5) - 1) (|b| + ‖α‖₁ ∑ ‖aᵢ‖₁ ‖xᵢ‖₁) + 2 (1 + u) ^ (n + 4) ‖α‖₁ n η +
2 (1 + u) ^ 2 η`
of the same part of `b + α ∑ aᵢ xᵢ`, where `pᵢ = (aᵢ, xᵢ)`, `|b|` is the absolute value of that
part of `b`, `‖z‖₁ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and
`η = 2 ^ (-150)`. With `aᵢ` replaced by its conjugate, this is `gemv` with conjugate transpose.
-/
theorem abs_gemvT_sub_le (b α : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (b + mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
      t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).isFinite) :
    |(b + mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).toComplex.re -
        (b.toComplex + α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) - 1) * (|b.re.toReal| +
          ‖α‖₁ * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) * ‖α‖₁ * ps.length * 2 ^ (-150 : Int) +
        2 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) ∧
    |(b + mulTextbook α (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32))).toComplex.im -
        (b.toComplex + α.toComplex * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 5) - 1) * (|b.im.toReal| +
          ‖α‖₁ * (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 4) * ‖α‖₁ * ps.length * 2 ^ (-150 : Int) +
        2 * (1 + 2 ^ (-24 : Int)) ^ 2 * 2 ^ (-150 : Int) := by
  have hT : ‖(ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum‖₁ ≤
      (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum := by
    clear h
    induction ps with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im]
      have := abs_re_add_abs_im_mul_le q.1.toComplex q.2.toComplex
      simp only [toComplex_re, toComplex_im] at this
      have := abs_add_le (q.1.toComplex * q.2.toComplex).re
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum.re
      have := abs_add_le (q.1.toComplex * q.2.toComplex).im
        (l.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum.im
      linarith
  generalize hD : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
    t + mulTextbook p.1 p.2) (⟨0, 0⟩ : ComplexFloat32) = D at h ⊢
  have hf := (isFinite_iff _).1 h
  obtain ⟨-, hw₁, hf₁⟩ := Float32.abs_toReal_add_sub_le b.re (mulTextbook α D).re hf.1
  obtain ⟨-, hw₂, hf₂⟩ := Float32.abs_toReal_add_sub_le b.im (mulTextbook α D).im hf.2
  obtain ⟨-, hDf, hp₁, hp₂⟩ := abs_mulTextbook_sub_le α D ((isFinite_iff _).2 ⟨hw₁, hw₂⟩)
  obtain ⟨d₁, d₂⟩ := abs_dotTextbook_sub_le ps (hD ▸ hDf)
  rw [hD] at d₁ d₂
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hg : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) := one_le_pow₀ (by linarith)
  have er : (b + mulTextbook α D).re = b.re + (mulTextbook α D).re := rfl
  have ei : (b + mulTextbook α D).im = b.im + (mulTextbook α D).im := rfl
  simp only [toComplex_re, toComplex_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, er, ei] at hp₁ hp₂ d₁ d₂ hT ⊢
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => p.1.toComplex * p.2.toComplex).sum
    = T at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) => ‖p.1‖₁ * ‖p.2‖₁).sum = S at *
  generalize (b.re + (mulTextbook α D).re).toReal = f₁ at *
  generalize (b.im + (mulTextbook α D).im).toReal = f₂ at *
  generalize (mulTextbook α D).re.toReal = w₁ at *
  generalize (mulTextbook α D).im.toReal = w₂ at *
  generalize D.re.toReal = D₁ at *
  generalize D.im.toReal = D₂ at *
  generalize α.re.toReal = ar at *
  generalize α.im.toReal = ai at *
  generalize (ps.length : ℝ) = n at *
  constructor
  · have hw : |w₁ - (D₁ * ar + D₂ * -ai)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ar| + |D₂ * -ai|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      have e₁ : D₁ * ar + D₂ * -ai = ar * D₁ - ai * D₂ := by ring
      have e₂ : |D₁ * ar| + |D₂ * -ai| = |ar * D₁| + |ai * D₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, mul_comm |D₁|, mul_comm |D₂|]
      rw [e₁, e₂]
      exact hp₁
    have key := abs_add_mul_dot_part_step hu hg hT d₁ d₂ hw hf₁
    rw [abs_neg] at key
    rw [show b.re.toReal + (ar * T.re - ai * T.im) =
      b.re.toReal + (T.re * ar + T.im * -ai) by ring]
    refine key.trans (le_of_eq ?_)
    ring
  · have hw : |w₂ - (D₁ * ai + D₂ * ar)| ≤
        ((1 + 2 ^ (-24 : Int)) ^ 2 - 1) * (|D₁ * ai| + |D₂ * ar|) +
          2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int) := by
      rw [show D₁ * ai + D₂ * ar = ar * D₂ + ai * D₁ by ring, mul_comm D₁, mul_comm D₂,
        add_comm |ai * D₁|]
      exact hp₂
    have key := abs_add_mul_dot_part_step hu hg hT d₁ d₂ hw hf₂
    rw [show b.im.toReal + (ar * T.im + ai * T.re) =
      b.im.toReal + (T.re * ai + T.im * ar) by ring]
    refine key.trans (le_of_eq ?_)
    ring

end ComplexFloat32
