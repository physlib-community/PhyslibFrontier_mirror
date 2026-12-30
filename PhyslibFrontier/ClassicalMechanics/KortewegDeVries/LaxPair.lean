/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.HasZeroCurvature
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.Soliton
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SpatialLaxMatrix
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.TemporalLaxMatrix
/-!

# The Korteweg–de Vries Lax pair

## i. Overview

The two matrices describe spatial and temporal evolution at a fixed real spectral
parameter. Their curvature vanishes exactly for classical KdV solutions. Even the
regularity required in the classical equation follows from that of the matrix entries.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.hasZeroCurvature_iff_isSolution` characterizes
  solutions at any one fixed spectral parameter.

## iii. Table of contents

- A. Commutator of the Lax matrices
- B. Zero curvature and the wave equation

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.3)](https://arxiv.org/pdf/1606.02946#page=24) and
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Commutator of the Lax matrices

-/

variable {u : ℝ → ℝ → ℝ} (a : ℝ)

lemma lax_commutator (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    temporalLaxMatrix u a t x * spatialLaxMatrix u a t x -
      spatialLaxMatrix u a t x * temporalLaxMatrix u a t x =
    !![deriv (deriv (u t)) x, 2 * deriv (u t) x;
      2 * (a - u t x) * deriv (u t) x, -deriv (deriv (u t)) x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatialLaxMatrix, temporalLaxMatrix] <;> ring

/-!

## B. Zero curvature and the wave equation

-/

/-- A classical KdV solution gives a flat Lax pair at every real spectral parameter. -/
lemma IsSolution.hasZeroCurvature (h : IsSolution u) :
    HasZeroCurvature (spatialLaxMatrix u a) (temporalLaxMatrix u a) := by
  constructor
  · intro x i j
    fin_cases i <;> fin_cases j
    · exact differentiable_const _
    · exact differentiable_const _
    · exact (differentiable_const a).sub (h.time x)
    · exact differentiable_const _
  · intro t i j
    fin_cases i <;> fin_cases j
    · exact (h.space₂ t).neg
    · exact (differentiable_const _).sub ((h.space t).const_mul 2)
    · exact fun x => (hasDerivAt_temporalLaxMatrix_one_zero a (h.space t x)
        (h.space₃ t x)).differentiableAt
    · exact h.space₂ t
  intro t x i j
  rw [lax_commutator]
  have f := hasDerivAt_temporalLaxMatrix_one_zero a (h.space t x) (h.space₃ t x)
  fin_cases i <;> fin_cases j
  · simp [spatialLaxMatrix, temporalLaxMatrix]
  · simp [spatialLaxMatrix, temporalLaxMatrix]
  · simp [spatialLaxMatrix, f.deriv]
    linarith [h.equation t x]
  · simp [spatialLaxMatrix, temporalLaxMatrix]

/-- Flatness of the KdV Lax pair at one spectral parameter suffices for the full
classical wave equation. -/
lemma hasZeroCurvature_iff_isSolution :
    HasZeroCurvature (spatialLaxMatrix u a) (temporalLaxMatrix u a) ↔ IsSolution u := by
  refine ⟨fun h => ?_, fun h => h.hasZeroCurvature a⟩
  have hx (t : ℝ) : Differentiable ℝ (u t) := by
    have e : u t = fun x => (-4 * a - temporalLaxMatrix u a t x 0 1) / 2 := by
      funext x
      simp [temporalLaxMatrix]
    rw [e]
    exact ((differentiable_const _).sub (h.space t 0 1)).div_const _
  have h₃ (t : ℝ) : Differentiable ℝ (deriv (deriv (u t))) := by
    have e : deriv (deriv (u t)) = fun x => temporalLaxMatrix u a t x 1 0 +
        2 * u t x ^ 2 - (4 * a ^ 2 - 2 * a * u t x) := by
      funext x
      simp [temporalLaxMatrix]
    rw [e]
    exact ((h.space t 1 0).add (((hx t).pow 2).const_mul _)).sub
      ((differentiable_const _).sub ((hx t).const_mul _))
  refine ⟨?_, hx, fun t => h.space t 1 1, h₃, ?_⟩
  · intro x
    simpa [spatialLaxMatrix] using (differentiable_const a).sub (h.time x 1 0)
  · intro t x
    have e := h.equation t x 1 0
    rw [lax_commutator, (hasDerivAt_temporalLaxMatrix_one_zero a (hx t x) (h₃ t x)).deriv] at e
    simp [spatialLaxMatrix] at e
    linarith

/-- The travelling KdV soliton generates a flat connection at every real spectral parameter. -/
lemma hasZeroCurvature_soliton (k x₀ : ℝ) :
    HasZeroCurvature (spatialLaxMatrix (soliton k x₀) a)
      (temporalLaxMatrix (soliton k x₀) a) :=
  (isSolution_soliton k x₀).hasZeroCurvature a

end ClassicalMechanics.KortewegDeVries
