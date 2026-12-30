/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
/-!

# Spatial KdV Lax matrix

## i. Overview

The spatial system describes a particle in a one-dimensional Schrödinger potential
given by the instantaneous wave profile.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.spatialLaxMatrix_system_iff` identifies the
  scalar spectral problem.

## iii. Table of contents

- A. Spatial KdV Lax matrix

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.3)](https://arxiv.org/pdf/1606.02946#page=24) and
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Spatial KdV Lax matrix

-/

/-- The spatial KdV Lax matrix for a wave `u` at spectral parameter `a`. -/
def spatialLaxMatrix (u : ℝ → ℝ → ℝ) (a t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; a - u t x, 0]

variable (a : ℝ)

/-- The spatial KdV Lax system is the stationary Schrödinger equation with the second
component equal to minus the spatial derivative of the first. -/
lemma spatialLaxMatrix_system_iff (u : ℝ → ℝ → ℝ) (t : ℝ) (ψ χ : ℝ → ℝ) :
    (∀ x i, HasDerivAt (fun y => ![ψ y, χ y] i)
      ((spatialLaxMatrix u a t x).mulVec ![ψ x, χ x] i) x) ↔
    Differentiable ℝ ψ ∧ χ = -deriv ψ ∧
      ∀ x, HasDerivAt (deriv ψ) ((u t x - a) * ψ x) x := by
  constructor
  · intro h
    have d (x : ℝ) : HasDerivAt ψ (-χ x) x := by
      simpa [spatialLaxMatrix] using h x 0
    have e : χ = -deriv ψ := by
      funext x
      simp [(d x).deriv]
    refine ⟨fun x => (d x).differentiableAt, e, fun x => ?_⟩
    have b : HasDerivAt χ ((a - u t x) * ψ x) x := by
      simpa [spatialLaxMatrix, mul_comm] using h x 1
    simpa [e, ← neg_mul, neg_sub] using b.neg
  · rintro ⟨hd, rfl, h⟩ x i
    fin_cases i
    · simpa [spatialLaxMatrix] using (hd x).hasDerivAt
    · have b := (h x).neg
      rw [← neg_mul, neg_sub, mul_comm] at b
      simp [spatialLaxMatrix]
      exact b

end ClassicalMechanics.KortewegDeVries
