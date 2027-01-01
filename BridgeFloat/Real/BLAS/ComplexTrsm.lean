/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridgeFloat.Real.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex trsm

Real arithmetic for the error bounds of complex `trsm`, with `α` applied first or last and a unit
or non-unit diagonal.
-/

public section

namespace BridgeFloat

/-- The arithmetic of complex `trsm` with `α` applied first and a unit diagonal. -/
theorem trsm_unit_bound {D A E Ns Np M S G G₁ G₂ Gp n η : ℝ} (hD : D ≤ A + E)
    (hA : A ≤ (G - 1) * (Ns + 2 * S) + 4 * Gp * n * η) (hE : E ≤ (G₂ - 1) * M + 4 * G₁ * η)
    (hNs : Ns ≤ Np + E) (hNp : Np ≤ M) (hG : 1 ≤ G) (hG₂ : 1 ≤ G₂) (hS : 0 ≤ S)
    (hGp : Gp ≤ G * G₁) (hn : 0 ≤ n) (hη : 0 ≤ η) :
    D ≤ (G * G₂ - 1) * (M + 2 * S) + 4 * (G * G₁) * (n + 1) * η := by
  have h1 : (G - 1) * Ns ≤ (G - 1) * (M + E) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : G * E ≤ G * ((G₂ - 1) * M + 4 * G₁ * η) := mul_le_mul_of_nonneg_left hE (by linarith)
  have h3 : 0 ≤ G * (G₂ - 1) * S := by
    have : 0 ≤ G₂ - 1 := by linarith
    have : 0 ≤ G := by linarith
    positivity
  have h4 : Gp * (n * η) ≤ G * G₁ * (n * η) := mul_le_mul_of_nonneg_right hGp (by positivity)
  nlinarith

/-- The arithmetic of complex `trsm` with `α` applied first and a non-unit diagonal. -/
theorem trsm_residual_bound {D R E Cs K M G G₁ G₂ Gp n η ε δ : ℝ} (hD : D ≤ R + E)
    (hR : R ≤ (1 + ε) * (2 * (G - 1) * Cs + 4 * Gp * n * η) + ε * Cs + δ)
    (hCs : Cs ≤ K + E) (hE : E ≤ (G₂ - 1) * M + 4 * G₁ * η) (hMK : M ≤ K) (hE0 : 0 ≤ E)
    (hG : 1 ≤ G) (hG₂ : 1 ≤ G₂) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hGp : Gp ≤ G * G₁) (hn : 0 ≤ n)
    (hη : 0 ≤ η) (hG₁ : 0 ≤ G₁) :
    D ≤ (1 + ε) * (2 * (G * G₂ - 1) * K + 4 * (G * G₁) * (n + 2) * η) +
      ε * (G₂ * K + 4 * G₁ * η) + δ := by
  have hE' : E ≤ (G₂ - 1) * K + 4 * G₁ * η := by
    have := mul_le_mul_of_nonneg_left hMK (by linarith : (0 : ℝ) ≤ G₂ - 1); linarith
  -- the part inside `(1 + ε)`
  have hin : 2 * (G - 1) * Cs + 4 * Gp * n * η + E ≤
      2 * (G * G₂ - 1) * K + 4 * (G * G₁) * (n + 2) * η := by
    have h1 : 2 * (G - 1) * Cs ≤ 2 * (G - 1) * (K + E) :=
      mul_le_mul_of_nonneg_left hCs (by linarith)
    have h2 : (2 * G - 1) * E ≤ (2 * G - 1) * ((G₂ - 1) * K + 4 * G₁ * η) :=
      mul_le_mul_of_nonneg_left hE' (by linarith)
    have h4 : Gp * (n * η) ≤ G * G₁ * (n * η) := mul_le_mul_of_nonneg_right hGp (by positivity)
    have h5 : 0 ≤ (G₂ - 1) * K := mul_nonneg (by linarith) hK
    have h6 : 0 ≤ G₁ * η := mul_nonneg hG₁ hη
    have h7 : 0 ≤ G * (G₁ * η) := mul_nonneg (by linarith) h6
    nlinarith
  have h8 : (1 + ε) * (2 * (G - 1) * Cs + 4 * Gp * n * η + E) ≤
      (1 + ε) * (2 * (G * G₂ - 1) * K + 4 * (G * G₁) * (n + 2) * η) :=
    mul_le_mul_of_nonneg_left hin (by linarith)
  have h9 : ε * Cs ≤ ε * (G₂ * K + 4 * G₁ * η) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  have h10 : 0 ≤ ε * E := mul_nonneg hε hE0
  nlinarith

/-- The arithmetic of complex `trsm` with `α` applied last and a unit diagonal. -/
theorem trsmRightT_unit_bound {D Ey Na Nz W U K S Nb G G₁ G₂ Gp n η : ℝ}
    (hD : D ≤ Ey + Na * W) (hEy : Ey ≤ (G₂ - 1) * (Na * Nz) + 4 * G₁ * η) (hW : W ≤ U)
    (hNz : Nz ≤ K + U) (hU : U ≤ (G - 1) * (Nb + 2 * S) + 4 * Gp * n * η) (hK : K = Nb + S)
    (hNb : 0 ≤ Nb) (hS : 0 ≤ S) (hNa : 0 ≤ Na) (hG : 1 ≤ G) (hG₂ : 1 ≤ G₂)
    (hGp : Gp * G₂ ≤ G * G₁) (hn : 0 ≤ n) (hη : 0 ≤ η) :
    D ≤ Na * (2 * (G * G₂ - 1) * K + 4 * (G * G₁) * n * η) + 4 * G₁ * η := by
  have hU' : U ≤ 2 * (G - 1) * K + 4 * Gp * n * η := by
    have : (G - 1) * (Nb + 2 * S) ≤ 2 * (G - 1) * K := by
      rw [hK]; nlinarith
    linarith
  -- `Ey + Na W ≤ Na ((G₂ - 1) (K + U) + U) + 4 G₁ η`
  have h1 : (G₂ - 1) * (Na * Nz) ≤ (G₂ - 1) * (Na * (K + U)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNz hNa) (by linarith)
  have h2 : Na * W ≤ Na * U := mul_le_mul_of_nonneg_left hW hNa
  have h3 : Na * (G₂ * U) ≤ Na * (G₂ * (2 * (G - 1) * K + 4 * Gp * n * η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU' (by linarith)) hNa
  have h4 : Na * (G₂ * (4 * Gp * n * η)) ≤ Na * (4 * (G * G₁) * n * η) := by
    apply mul_le_mul_of_nonneg_left _ hNa
    have : Gp * G₂ * (n * η) ≤ G * G₁ * (n * η) := mul_le_mul_of_nonneg_right hGp (by positivity)
    nlinarith
  have h5 : 0 ≤ Na * K * (G₂ - 1) := by
    have : 0 ≤ K := by rw [hK]; linarith
    have : 0 ≤ G₂ - 1 := by linarith
    positivity
  nlinarith

/-- The arithmetic of complex `trsm` with `α` applied last and a non-unit diagonal. -/
theorem trsmRightT_residual_bound {D Na R Na' Nq Naq Ey K G₁ G₂ η : ℝ}
    (hD : D ≤ Na * R + Na' * Ey) (hEy : Ey ≤ (G₂ - 1) * (Na * Nq) + 4 * G₁ * η)
    (hNaq : Na' * Nq ≤ 2 * Naq) (hNaq' : Naq ≤ K + R) (hNa : 0 ≤ Na) (hNa' : 0 ≤ Na')
    (hG₂ : 1 ≤ G₂) :
    D ≤ Na * ((2 * G₂ - 1) * R + 2 * (G₂ - 1) * K) + 4 * G₁ * Na' * η := by
  have h1 : Na' * Ey ≤ Na' * ((G₂ - 1) * (Na * Nq) + 4 * G₁ * η) :=
    mul_le_mul_of_nonneg_left hEy hNa'
  have h2 : (G₂ - 1) * Na * (Na' * Nq) ≤ (G₂ - 1) * Na * (2 * (K + R)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hNa)
  nlinarith

end BridgeFloat
