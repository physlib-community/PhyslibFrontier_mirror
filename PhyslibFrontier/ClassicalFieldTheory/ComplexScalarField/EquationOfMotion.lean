/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ComplexScalarField.Basic
/-!

# The equation of motion of a complex scalar field

## i. Overview

The Euler–Lagrange equation of the complex scalar field `φ` with the Lagrangian density
`∂_μ φ* ∂^μ φ - V(|φ|²)`, varying `φ*`, is `∂_μ ∂^μ φ + V'(|φ|²) φ = 0`. With the d'Alembertian
`□ = ∂_μ ∂^μ` it reads `□φ + V'(|φ|²) φ = 0`. Here this equation is taken as the definition of
the equation of motion. It is shown to be equivalent to the Euler–Lagrange equations of the
Lagrangian density, for a differentiable potential and a twice continuously differentiable field,
in `PhyslibFrontier/ClassicalFieldTheory/ComplexScalarField/EulerLagrange.lean`.

The equation of motion is invariant under global phase rotations and under charge conjugation.

## ii. Key results

- `ComplexScalarField.EquationOfMotion` : the equation of motion of a complex scalar field.
- `ComplexScalarField.EquationOfMotion.phaseRotation` : a phase rotation of a solution is a
  solution.
- `ComplexScalarField.EquationOfMotion.chargeConjugate` : the charge conjugate of a solution is a
  solution.

## iii. Table of contents

- A. The equation of motion
- B. Symmetries of the equation of motion

## iv. References

* D. Tong, Quantum Field Theory lecture notes, section 1.3.4 (Internal Symmetries: the equation of
  motion of the complex scalar field, equation (1.63)).
  <https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html>. [ref: tong_qft]

-/

@[expose] public section

open ComplexConjugate SpaceTime

namespace ComplexScalarField

variable {d : ℕ}

/-!

## A. The equation of motion

-/

/-- The Euler–Lagrange equation `□φ + V'(|φ|²) φ = 0` of a complex scalar field, where `□` is the
d'Alembertian and `V'` is the derivative of the potential. -/
def EquationOfMotion (S : ComplexScalarField) (φ : SpaceTime d → ℂ) : Prop :=
  ∀ x, dAlembertian φ x + _root_.deriv S.potential (‖φ x‖ ^ 2) • φ x = 0

/-!

## B. Symmetries of the equation of motion

-/

/-- A global phase rotation of a solution of the equation of motion of a complex scalar field is a
solution. -/
lemma EquationOfMotion.phaseRotation {S : ComplexScalarField} {φ : SpaceTime d → ℂ}
    (h : S.EquationOfMotion φ) (hφ : ContDiff ℝ 2 φ) (α : ℝ) :
    S.EquationOfMotion (ComplexScalarField.phaseRotation α φ) := by
  intro x
  have h1 : dAlembertian (ComplexScalarField.phaseRotation α φ) x =
      Complex.exp (α * Complex.I) * dAlembertian φ x :=
    congrFun (dAlembertian_const_smul (Complex.exp (α * Complex.I)) hφ) x
  rw [h1, norm_phaseRotation]
  have := h x
  simp only [Complex.real_smul, ComplexScalarField.phaseRotation] at this ⊢
  linear_combination Complex.exp (α * Complex.I) * this

/-- The charge conjugate of a solution of the equation of motion of a complex scalar field is a
solution. -/
lemma EquationOfMotion.chargeConjugate {S : ComplexScalarField} {φ : SpaceTime d → ℂ}
    (h : S.EquationOfMotion φ) (hφ : ContDiff ℝ 2 φ) :
    S.EquationOfMotion (ComplexScalarField.chargeConjugate φ) := by
  intro x
  have h1 : dAlembertian (ComplexScalarField.chargeConjugate φ) x = conj (dAlembertian φ x) :=
    congrFun (dAlembertian_clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hφ) x
  have := congrArg conj (h x)
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, map_zero] at this
  simp only [ComplexScalarField.chargeConjugate, Complex.real_smul, Complex.norm_conj] at h1 ⊢
  rw [h1]
  exact this

end ComplexScalarField
