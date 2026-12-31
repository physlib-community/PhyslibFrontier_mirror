/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.IsSpectralSolution
/-!

# Darboux transformation for the KdV spectral problem

## i. Overview

The first-order operator `d/dx - W` relates two Schrödinger problems whose potentials
are `W² + W' - k²` and `W² - W' - k²`. Reversing the sign of `W` exchanges them.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.IsSpectralSolution.darbouxTransform` transfers
  solutions between partner potentials.

## iii. Table of contents

- A. Partner potentials

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25)
  for the spectral problem. [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Partner potentials

-/

/-- The Darboux transform of the wavefunction `ψ` with superpotential `W`. -/
def darbouxTransform (W ψ : ℝ → ℝ) (x : ℝ) : ℝ := deriv ψ x - W x * ψ x

lemma darbouxTransform_apply (W ψ : ℝ → ℝ) (x : ℝ) :
    darbouxTransform W ψ x = deriv ψ x - W x * ψ x := rfl

variable {V U W ψ : ℝ → ℝ} {a k : ℝ}

lemma IsSpectralSolution.hasDerivAt_darbouxTransform (h : IsSpectralSolution V a ψ)
    (hW : ∀ x, HasDerivAt W (V x + k ^ 2 - W x ^ 2) x) (x : ℝ) :
    HasDerivAt (darbouxTransform W ψ)
      (-(a + k ^ 2) * ψ x - W x * darbouxTransform W ψ x) x := by
  convert (h.2 x).sub ((hW x).mul (h.1 x).hasDerivAt) using 1
  · rfl
  rw [darbouxTransform_apply]
  ring

/-- Two successive Darboux transformations with opposite superpotentials rescale
a spectral solution by the factorisation energy minus the spectral energy. -/
lemma IsSpectralSolution.darbouxTransform_neg_darbouxTransform
    (h : IsSpectralSolution V a ψ) (hW : ∀ x, HasDerivAt W (V x + k ^ 2 - W x ^ 2) x) :
    darbouxTransform (-W) (darbouxTransform W ψ) = fun x => -(a + k ^ 2) * ψ x := by
  funext x
  rw [darbouxTransform_apply, (h.hasDerivAt_darbouxTransform hW x).deriv, Pi.neg_apply]
  ring

/-- The Darboux transform preserves the spectral parameter when passing to the
partner potential. -/
lemma IsSpectralSolution.darbouxTransform (h : IsSpectralSolution V a ψ)
    (hW : ∀ x, HasDerivAt W (V x + k ^ 2 - W x ^ 2) x)
    (hU : ∀ x, U x = 2 * W x ^ 2 - 2 * k ^ 2 - V x) :
    IsSpectralSolution U a (darbouxTransform W ψ) := by
  have d := h.hasDerivAt_darbouxTransform hW
  refine ⟨fun x => (d x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (d y).deriv]
  convert ((h.1 x).hasDerivAt.const_mul (-(a + k ^ 2))).sub ((hW x).mul (d x)) using 1
  simp only [hU, darbouxTransform_apply]
  ring

/-- Away from the factorisation energy every spectral solution for the partner
potential is the Darboux transform of a solution at the same energy for the original potential. -/
lemma isSpectralSolution_iff_exists_darbouxTransform
    (hW : ∀ x, HasDerivAt W (V x + k ^ 2 - W x ^ 2) x)
    (hU : ∀ x, U x = 2 * W x ^ 2 - 2 * k ^ 2 - V x) (ha : a ≠ -(k ^ 2)) :
    IsSpectralSolution U a ψ ↔
      ∃ φ, IsSpectralSolution V a φ ∧ darbouxTransform W φ = ψ := by
  constructor
  · intro h
    have d (x : ℝ) : HasDerivAt (-W) (U x + k ^ 2 - (-W) x ^ 2) x := by
      convert (hW x).neg using 1
      rw [hU, Pi.neg_apply]
      ring
    have e (x : ℝ) : V x = 2 * (-W) x ^ 2 - 2 * k ^ 2 - U x := by
      rw [hU, Pi.neg_apply]
      ring
    have g := h.const_mul (-(a + k ^ 2))⁻¹
    refine ⟨_, g.darbouxTransform d e, ?_⟩
    have r := g.darbouxTransform_neg_darbouxTransform d
    rw [neg_neg] at r
    rw [r]
    funext x
    have hn : a + k ^ 2 ≠ 0 := by simpa using sub_ne_zero.mpr ha
    exact mul_inv_cancel_left₀ (neg_ne_zero.mpr hn) _
  · rintro ⟨φ, h, rfl⟩
    exact h.darbouxTransform hW hU

end ClassicalMechanics.KortewegDeVries
