/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SpatialLaxMatrix
/-!

# The auxiliary Schrödinger equation for KdV

## i. Overview

At fixed time the KdV field acts as a potential for a stationary Schrödinger equation.
We work with real solutions without imposing boundary conditions or normalisation.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSpectralSolution_iff_spatialLaxMatrix` connects
  scalar solutions to the spatial Lax system.

## iii. Table of contents

- A. Spectral solutions

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Spectral solutions

-/

/-- The real wavefunction `ψ` solves the auxiliary Schrödinger equation for the
instantaneous KdV profile `V` at spectral parameter `a`. -/
def IsSpectralSolution (V : ℝ → ℝ) (a : ℝ) (ψ : ℝ → ℝ) : Prop :=
  Differentiable ℝ ψ ∧ ∀ x, HasDerivAt (deriv ψ) ((V x - a) * ψ x) x

/-- A spectral solution paired with its negative derivative solves the spatial KdV
Lax system, and conversely. -/
lemma isSpectralSolution_iff_spatialLaxMatrix (u : ℝ → ℝ → ℝ) (a t : ℝ) (ψ : ℝ → ℝ) :
    IsSpectralSolution (u t) a ψ ↔ ∀ x i, HasDerivAt (fun y => ![ψ y, -deriv ψ y] i)
      ((spatialLaxMatrix u a t x).mulVec ![ψ x, -deriv ψ x] i) x := by
  simpa [IsSpectralSolution] using (spatialLaxMatrix_system_iff a u t ψ (-deriv ψ)).symm

lemma IsSpectralSolution.const_mul {V ψ : ℝ → ℝ} {a : ℝ} (h : IsSpectralSolution V a ψ)
    (c : ℝ) : IsSpectralSolution V a (fun x => c * ψ x) := by
  refine ⟨h.1.const_mul c, fun x => ?_⟩
  rw [show deriv (fun y => c * ψ y) = fun y => c * deriv ψ y from
    funext fun y => ((h.1 y).hasDerivAt.const_mul c).deriv]
  convert (h.2 x).const_mul c using 1
  ring

lemma IsSpectralSolution.add {V ψ φ : ℝ → ℝ} {a : ℝ} (h : IsSpectralSolution V a ψ)
    (g : IsSpectralSolution V a φ) : IsSpectralSolution V a (fun x => ψ x + φ x) := by
  refine ⟨h.1.add g.1, fun x => ?_⟩
  rw [show deriv (fun y => ψ y + φ y) = fun y => deriv ψ y + deriv φ y from
    funext fun y => ((h.1 y).hasDerivAt.add (g.1 y).hasDerivAt).deriv, mul_add]
  exact (h.2 x).add (g.2 x)

variable (p : ℝ)

lemma isSpectralSolution_zero_cos :
    IsSpectralSolution 0 (p ^ 2) (fun x => Real.cos (p * x)) := by
  have d (x : ℝ) := ((hasDerivAt_id' x).const_mul p).cos
  refine ⟨fun x => (d x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (d y).deriv]
  convert ((hasDerivAt_id' x).const_mul p).sin.neg.mul_const (p * 1) using 1
  simp only [Pi.zero_apply]
  ring

lemma isSpectralSolution_zero_sin :
    IsSpectralSolution 0 (p ^ 2) (fun x => Real.sin (p * x)) := by
  have d (x : ℝ) := ((hasDerivAt_id' x).const_mul p).sin
  refine ⟨fun x => (d x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (d y).deriv]
  convert ((hasDerivAt_id' x).const_mul p).cos.mul_const (p * 1) using 1
  simp only [Pi.zero_apply]
  ring

end ClassicalMechanics.KortewegDeVries
