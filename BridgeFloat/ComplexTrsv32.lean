/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- This file is generated from BridgeFloat/ComplexTrsv.lean by scripts/generate.py. Do not edit.
module

public import BridgeFloat.ComplexGemv32
public import BridgeFloat.Trsv32
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex trsv

Error bounds for one element of complex `trsv`, as the reference BLAS computes it:
`yᵢ = (bᵢ - a₁ y₁ - a₂ y₂ - ⋯) / aᵢᵢ`, with the textbook product `ComplexFloat32.mulTextbook` (what
the reference BLAS computes when the result is finite), the subtractions from the left, and no
division when the diagonal is unit. The products are given as a list of pairs, so the same lemmas
cover both triangles, with or without (conjugate) transpose. With `u = 2 ^ (-24)`,
`η = 2 ^ (-150)`, `‖z‖ = |z.re| + |z.im|` and `n` terms:

* unit diagonal: each part of `b - x₁ y₁ - ⋯` is within
  `((1 + u) ^ (n + 2) - 1) (|b| + ∑ ‖xⱼ‖ ‖yⱼ‖) + 2 (1 + u) ^ (n + 1) n η` of the exact part;
* otherwise the row residual `‖b - ∑ xⱼ yⱼ - a y‖` is bounded in terms of the backward error
  `‖a y - z‖ ≤ ε ‖z‖ + δ` of the division `y = z / a`, which is a hypothesis: the reference BLAS
  divides as gfortran does, and that division is not modelled here.
-/

public section

namespace Float32

open BridgeFloat

/-- A recursive difference of computed terms: if `(cs.map c).foldl (· - ·) s` is finite and each
`c p` is `g p` with error at most `k₁ W p + k₂ N p + k₃`, where `|g p| ≤ W p`, the difference is
within `((1 + u) ^ n (1 + k₁) - 1) (|s| + ∑ W) + (1 + u) ^ n k₂ ∑ N + (1 + u) ^ n n k₃` of
`s - ∑ g`, where `n` is the number of terms and `u = 2 ^ (-24)`. -/
theorem abs_toReal_foldl_sub_map_sub_le {β : Type*} (s : Float32) (ps : List β) (c : β → Float32)
    (g W N : β → ℝ) {k₁ k₂ k₃ : ℝ} (hk : 0 ≤ k₁) (h : ((ps.map c).foldl (· - ·) s).isFinite)
    (hg : ∀ p ∈ ps, |g p| ≤ W p)
    (he : ∀ p ∈ ps, |(c p).toReal - g p| ≤ k₁ * W p + k₂ * N p + k₃) :
    |((ps.map c).foldl (· - ·) s).toReal - (s.toReal - (ps.map g).sum)| ≤
      ((1 + 2 ^ (-24 : Int)) ^ ps.length * (1 + k₁) - 1) * (|s.toReal| + (ps.map W).sum) +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * k₂ * (ps.map N).sum +
        (1 + 2 ^ (-24 : Int)) ^ ps.length * ps.length * k₃ := by
  have hS := abs_toReal_foldl_sub_sub_le s _ h
  simp only [List.map_map, Function.comp_def, List.length_map] at hS
  obtain ⟨hD, hB⟩ := abs_sum_map_sub_le_add ps (fun p => (c p).toReal) g
    (fun p => k₁ * W p + k₂ * N p + k₃) (u := 0) (fun p hp => by simpa using he p hp)
  have hE : (ps.map fun p => k₁ * W p + k₂ * N p + k₃).sum =
      k₁ * (ps.map W).sum + k₂ * (ps.map N).sum + ps.length * k₃ := by
    clear h hS hD hB he hg
    induction ps with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  have hW := sum_map_le_sum_map ps (fun p => |g p|) W hg
  rw [hE] at hD hB
  simp only [zero_mul, zero_add] at hD hB
  have hG : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ ps.length :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
                    linarith)
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) ^ ps.length = G at *
  generalize ((ps.map c).foldl (· - ·) s).toReal = F at *
  generalize (ps.map fun p => (c p).toReal).sum = Q at *
  generalize (ps.map g).sum = P at *
  generalize (ps.map fun p => |(c p).toReal|).sum = B at *
  generalize (ps.map W).sum = SW at *
  generalize (ps.map N).sum = SN at *
  generalize (ps.length : ℝ) = n at *
  have k₁' : |F - (s.toReal - P)| ≤ |F - (s.toReal - Q)| + |Q - P| := by
    have := abs_add_le (F - (s.toReal - Q)) (P - Q)
    rwa [show F - (s.toReal - Q) + (P - Q) = F - (s.toReal - P) by ring, abs_sub_comm P] at this
  have k₂' : (G - 1) * (|s.toReal| + B) ≤
      (G - 1) * (|s.toReal| + (SW + (k₁ * SW + k₂ * SN + n * k₃))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃' : 0 ≤ G * k₁ * |s.toReal| := by
    have : 0 ≤ G := by linarith
    positivity
  have e : (G * (1 + k₁) - 1) * (|s.toReal| + SW) + G * k₂ * SN + G * n * k₃ =
      (G - 1) * (|s.toReal| + (SW + (k₁ * SW + k₂ * SN + n * k₃))) +
        (k₁ * SW + k₂ * SN + n * k₃) + G * k₁ * |s.toReal| := by ring
  rw [e]; linarith

end Float32

namespace ComplexFloat32

open BridgeFloat

/-- The real part of a difference is the difference of the real parts. -/
theorem re_foldl_sub (s : ComplexFloat32) (zs : List ComplexFloat32) :
    (zs.foldl (· - ·) s).re = (zs.map re).foldl (· - ·) s.re := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => exact ih (s - z)

/-- The imaginary part of a difference is the difference of the imaginary parts. -/
theorem im_foldl_sub (s : ComplexFloat32) (zs : List ComplexFloat32) :
    (zs.foldl (· - ·) s).im = (zs.map im).foldl (· - ·) s.im := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => exact ih (s - z)

/-- One element of complex `trsv` with a unit diagonal: if
`ps.foldl (fun t p => t - mulTextbook p.1 p.2) s` is finite, each part is within
`((1 + u) ^ (n + 2) - 1) (|s| + ∑ ‖xᵢ‖ ‖yᵢ‖) + 2 (1 + u) ^ (n + 1) n η` of the same part of
`s - ∑ xᵢ yᵢ`, where `pᵢ = (xᵢ, yᵢ)`, `|s|` is the absolute value of that part of `s`,
`‖z‖ = |z.re| + |z.im|`, `n` is the number of terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_foldl_sub_mulTextbook_sub_le (s : ComplexFloat32)
    (ps : List (ComplexFloat32 × ComplexFloat32))
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      s).isFinite) :
    |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      s).toComplex.re -
        (s.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).re| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) * (|s.re.toReal| + (ps.map fun p =>
          (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) ∧
    |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      s).toComplex.im -
        (s.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
          p.1.toComplex * p.2.toComplex).sum).im| ≤
      ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) * (|s.im.toReal| + (ps.map fun p =>
          (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        2 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int) := by
  have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum := fun l => by
    induction l with
    | nil => rfl
    | cons z l ih => simp [ih]
  have e : ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2) s =
      (ps.map fun p => mulTextbook p.1 p.2).foldl (· - ·) s := by
    rw [List.foldl_map]
  rw [e] at h ⊢
  have hf := (isFinite_iff _).1 h
  rw [re_foldl_sub, im_foldl_sub, List.map_map, List.map_map] at hf
  have fin : ∀ p ∈ ps, (mulTextbook p.1 p.2).isFinite := fun p hp => by
    have m₁ : (mulTextbook p.1 p.2).re ∈ ps.map (re ∘ fun p => mulTextbook p.1 p.2) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    have m₂ : (mulTextbook p.1 p.2).im ∈ ps.map (im ∘ fun p => mulTextbook p.1 p.2) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    exact (isFinite_iff _).2 ⟨(Float32.isFinite_of_isFinite_foldl_sub hf.1).2 _ m₁,
      (Float32.isFinite_of_isFinite_foldl_sub hf.2).2 _ m₂⟩
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
  have hv : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ 2 - 1 := by nlinarith
  have hW : ∀ p ∈ ps, |(p.1.toComplex * p.2.toComplex).re| +
      |(p.1.toComplex * p.2.toComplex).im| ≤
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|) := fun p _ => by
    have := abs_re_add_abs_im_mul_le p.1.toComplex p.2.toComplex
    simpa only [toComplex_re, toComplex_im] using this
  have hP : ∀ {a b c d : ℝ}, |a * b| + |c * d| ≤ (|a| + |c|) * (|b| + |d|) := fun {a b c d} => by
    simp only [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hP' : ∀ {a b c d : ℝ}, |a * d| + |c * b| ≤ (|a| + |c|) * (|b| + |d|) := fun {a b c d} => by
    simp only [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have kr := Float32.abs_toReal_foldl_sub_map_sub_le s.re ps
    (fun p => (mulTextbook p.1 p.2).re) (fun p => (p.1.toComplex * p.2.toComplex).re)
    (fun p => (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|))
    (fun p => 0) (k₂ := 0) (k₃ := 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) hv hf.1
    (fun p hp => by have := hW p hp; have := abs_nonneg (p.1.toComplex * p.2.toComplex).im
                    linarith)
    (fun p hp => by
      have := (abs_mulTextbook_sub_le p.1 p.2 (fin p hp)).2.2.1
      have := mul_le_mul_of_nonneg_left (hP (a := p.1.re.toReal) (b := p.2.re.toReal)
        (c := p.1.im.toReal) (d := p.2.im.toReal)) hv
      linarith)
  have ki := Float32.abs_toReal_foldl_sub_map_sub_le s.im ps
    (fun p => (mulTextbook p.1 p.2).im) (fun p => (p.1.toComplex * p.2.toComplex).im)
    (fun p => (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|))
    (fun p => 0) (k₂ := 0) (k₃ := 2 * (1 + 2 ^ (-24 : Int)) * 2 ^ (-150 : Int)) hv hf.2
    (fun p hp => by have := hW p hp; have := abs_nonneg (p.1.toComplex * p.2.toComplex).re
                    linarith)
    (fun p hp => by
      have := (abs_mulTextbook_sub_le p.1 p.2 (fin p hp)).2.2.2
      have := mul_le_mul_of_nonneg_left (hP' (a := p.1.re.toReal) (b := p.2.re.toReal)
        (c := p.1.im.toReal) (d := p.2.im.toReal)) hv
      linarith)
  simp only [toComplex_re, toComplex_im, Complex.sub_re, Complex.sub_im, hre, him,
    re_foldl_sub, im_foldl_sub, List.map_map, Function.comp_def] at kr ki ⊢
  constructor
  · refine kr.trans (le_of_eq ?_)
    ring
  · refine ki.trans (le_of_eq ?_)
    ring

/-- One element of complex `trsv` with a non-unit diagonal, as a row residual: let
`z = ps.foldl (fun t p => t - mulTextbook p.1 p.2) b` be finite, and let `y` be a computed quotient
`z / a` with backward error `‖a y - z‖ ≤ ε ‖z‖ + δ`. Then
`‖b - ∑ xᵢ yᵢ - a y‖ ≤ (1 + ε) (2 ((1 + u) ^ (n + 2) - 1) C + 4 (1 + u) ^ (n + 1) n η) + ε C + δ`,
where `C = ‖b‖ + ∑ ‖xᵢ‖ ‖yᵢ‖`, `pᵢ = (xᵢ, yᵢ)`, `‖z‖ = |z.re| + |z.im|`, `n` is the number of
terms, `u = 2 ^ (-24)` and `η = 2 ^ (-150)`. -/
theorem abs_trsv_residual_le (b a y : ComplexFloat32) (ps : List (ComplexFloat32 × ComplexFloat32))
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (h : (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) => t - mulTextbook p.1 p.2)
      b).isFinite)
    (hy : |(a.toComplex * y.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b).toComplex).re| +
      |(a.toComplex * y.toComplex - (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
        t - mulTextbook p.1 p.2) b).toComplex).im| ≤
      ε * (|(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) b).toComplex.re| +
        |(ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
          t - mulTextbook p.1 p.2) b).toComplex.im|) + δ) :
    |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex * y.toComplex).re| +
      |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum - a.toComplex * y.toComplex).im| ≤
      (1 + ε) * (2 * ((1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1) *
          (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
          4 * (1 + 2 ^ (-24 : Int)) ^ (ps.length + 1) * ps.length * 2 ^ (-150 : Int)) +
        ε * (|b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
            (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum) +
        δ := by
  obtain ⟨kr, ki⟩ := abs_foldl_sub_mulTextbook_sub_le b ps h
  have hX : |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).re| +
      |(b.toComplex - (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum).im| ≤
      |b.re.toReal| + |b.im.toReal| + (ps.map fun p =>
        (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum := by
    clear h hy kr ki
    induction ps generalizing b with
    | nil => simp [toComplex_re, toComplex_im]
    | cons q l ih =>
      have k := abs_re_add_abs_im_mul_le q.1.toComplex q.2.toComplex
      have := ih b
      simp only [List.map_cons, List.sum_cons, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im] at this ⊢
      simp only [toComplex_re, toComplex_im] at k this ⊢
      generalize b.re.toReal = br at *
      generalize b.im.toReal = bi at *
      generalize (q.1.toComplex * q.2.toComplex).re = mr at *
      generalize (q.1.toComplex * q.2.toComplex).im = mi at *
      generalize (l.map fun (p : ComplexFloat32 × ComplexFloat32) =>
        p.1.toComplex * p.2.toComplex).sum = L at *
      have k₁ := abs_add_le (br - L.re) (-mr)
      have k₂ := abs_add_le (bi - L.im) (-mi)
      rw [abs_neg, show br - L.re + -mr = br - (mr + L.re) by ring] at k₁
      rw [abs_neg, show bi - L.im + -mi = bi - (mi + L.im) by ring] at k₂
      linarith
  have hS : 0 ≤ (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
      (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum :=
    List.sum_nonneg fun _ hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hγ : (0 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) - 1 := by
    have : (1 : ℝ) ≤ (1 + 2 ^ (-24 : Int)) ^ (ps.length + 2) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ 2 ^ (-24 : Int) := by positivity
                      linarith)
    linarith
  simp only [Complex.sub_re, Complex.sub_im] at hX hy kr ki ⊢
  generalize (ps.foldl (fun t (p : ComplexFloat32 × ComplexFloat32) =>
    t - mulTextbook p.1 p.2) b).toComplex = z at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    p.1.toComplex * p.2.toComplex).sum = P at *
  generalize (ps.map fun (p : ComplexFloat32 × ComplexFloat32) =>
    (|p.1.re.toReal| + |p.1.im.toReal|) * (|p.2.re.toReal| + |p.2.im.toReal|)).sum = S at *
  generalize (1 + (2 : ℝ) ^ (-24 : Int)) ^ (ps.length + 2) - 1 = γ at *
  rw [show 4 * (1 + (2 : ℝ) ^ (-24 : Int)) ^ (ps.length + 1) * ps.length *
    (2 : ℝ) ^ (-150 : Int) = 2 * (2 * (1 + (2 : ℝ) ^ (-24 : Int)) ^ (ps.length + 1) *
      ps.length * (2 : ℝ) ^ (-150 : Int)) by ring]
  generalize 2 * (1 + (2 : ℝ) ^ (-24 : Int)) ^ (ps.length + 1) * ps.length *
    (2 : ℝ) ^ (-150 : Int) = E at *
  simp only [toComplex_re, toComplex_im] at hX kr ki ⊢
  generalize b.re.toReal = br at *
  generalize b.im.toReal = bi at *
  generalize (a.toComplex * y.toComplex).re = wr at *
  generalize (a.toComplex * y.toComplex).im = wi at *
  -- `‖b - P - z‖ ≤ 2 γ C + 2 E` and `‖z‖ ≤ C + (2 γ C + 2 E)`
  have hC : 0 ≤ |br| + |bi| + S := by positivity
  have hD : |br - P.re - z.re| + |bi - P.im - z.im| ≤ 2 * γ * (|br| + |bi| + S) + 2 * E := by
    rw [abs_sub_comm (br - P.re), abs_sub_comm (bi - P.im)]
    have : γ * (|br| + S) + γ * (|bi| + S) ≤ 2 * γ * (|br| + |bi| + S) := by
      have := abs_nonneg br; have := abs_nonneg bi; nlinarith
    linarith
  have hz : |z.re| + |z.im| ≤ |br| + |bi| + S + (2 * γ * (|br| + |bi| + S) + 2 * E) := by
    have := abs_sub_abs_le_abs_sub z.re (br - P.re)
    have := abs_sub_abs_le_abs_sub z.im (bi - P.im)
    rw [abs_sub_comm z.re, abs_sub_comm z.im] at *
    linarith
  have k₁ := abs_add_le (br - P.re - z.re) (z.re - wr)
  have k₂ := abs_add_le (bi - P.im - z.im) (z.im - wi)
  rw [show br - P.re - z.re + (z.re - wr) = br - P.re - wr by ring] at k₁
  rw [show bi - P.im - z.im + (z.im - wi) = bi - P.im - wi by ring] at k₂
  rw [abs_sub_comm z.re, abs_sub_comm z.im] at *
  have := mul_le_mul_of_nonneg_left hz hε
  nlinarith

end ComplexFloat32
