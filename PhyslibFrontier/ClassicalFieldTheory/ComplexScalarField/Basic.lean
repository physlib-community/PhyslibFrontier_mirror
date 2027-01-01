/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# The complex scalar field and its symmetries

## i. Overview

A complex scalar field `φ` on spacetime has the Lagrangian density
`ℒ = ∂_μ φ* ∂^μ φ - V(|φ|²)`, where `V` is a potential that depends only on `|φ|²`. The metric is
Physlib's mostly minus one. The derivative `∂_μ` is the derivative along the coordinate `μ`, and
`∂^μ` is `minkowskiMatrix μ μ` times `∂_μ`.

The Lagrangian density is invariant under the global phase rotation `φ → e^{iα} φ`. This is the
U(1) symmetry of the field. It is also invariant under charge conjugation `φ → φ*`.

The equation of motion is in `PhyslibFrontier/ClassicalFieldTheory/ComplexScalarField/
EquationOfMotion.lean`. The Noether current of the phase rotations and its conservation are in
`PhyslibFrontier/ClassicalFieldTheory/ComplexScalarField/Current.lean`.

## ii. Key results

- `ComplexScalarField` : the complex scalar field with a potential `V(|φ|²)`.
- `ComplexScalarField.lagrangianDensity` : its Lagrangian density.
- `ComplexScalarField.canonicalMomentum` : the canonical momentum conjugate to `∂_μ φ`.
- `ComplexScalarField.phaseRotation` : the global phase rotation of a field.
- `ComplexScalarField.lagrangianDensity_phaseRotation` : the Lagrangian density is invariant under
  global phase rotations.
- `ComplexScalarField.chargeConjugate` : the complex conjugate of a field.
- `ComplexScalarField.lagrangianDensity_chargeConjugate` : the Lagrangian density is invariant
  under charge conjugation.

## iii. Table of contents

- A. The field and its Lagrangian density
- B. The phase symmetry
- C. Charge conjugation

## iv. References

* D. Tong, Quantum Field Theory lecture notes, section 1.3.4 (Internal Symmetries: the complex
  scalar field and its U(1) phase symmetry).
  <https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html>. [ref: tong_qft]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, section 2.2
  (Noether's theorem for fields). [ref: peskin_schroeder_qft]

-/

@[expose] public section

open ComplexConjugate SpaceTime

/-!

## A. The field and its Lagrangian density

-/

/-- A complex scalar field whose potential `V(|φ|²)` depends only on the squared modulus of the
field. The field `φ` is a function on spacetime, given separately. -/
structure ComplexScalarField where
  /-- The potential `V` as a function of `|φ|²`. -/
  potential : ℝ → ℝ

namespace ComplexScalarField

variable {d : ℕ}

/-- The Lagrangian density `∂_μ φ* ∂^μ φ - V(|φ|²)` of a complex scalar field. Here
`∂_μ φ* ∂^μ φ` is the sum over `μ` of `minkowskiMatrix μ μ` times `|∂_μ φ|²`. -/
noncomputable def lagrangianDensity (S : ComplexScalarField) (φ : SpaceTime d → ℂ)
    (x : SpaceTime d) : ℝ :=
  ∑ μ, minkowskiMatrix μ μ * ‖∂_ μ φ x‖ ^ 2 - S.potential (‖φ x‖ ^ 2)

/-- The canonical momentum `∂ℒ/∂(∂_μ φ) = ∂^μ φ*` of a complex scalar field `φ` with the Lagrangian
density `∂_μ φ* ∂^μ φ - V(|φ|²)`, conjugate to the derivative `∂_μ φ`. -/
noncomputable def canonicalMomentum (φ : SpaceTime d → ℂ) (μ : Fin 1 ⊕ Fin d)
    (x : SpaceTime d) : ℂ :=
  minkowskiMatrix μ μ * conj (∂_ μ φ x)

/-!

## B. The phase symmetry

-/

/-- The global phase rotation `φ → e^{iα} φ` of a complex scalar field by the angle `α`. -/
noncomputable def phaseRotation (α : ℝ) (φ : SpaceTime d → ℂ) : SpaceTime d → ℂ :=
  fun x => Complex.exp (α * Complex.I) * φ x

/-- A phase rotation by the angle zero leaves the field unchanged. -/
@[simp]
lemma phaseRotation_zero (φ : SpaceTime d → ℂ) : phaseRotation 0 φ = φ := by
  funext x
  simp [phaseRotation]

/-- Rotating the phase by two angles in turn is the rotation by their sum. -/
lemma phaseRotation_add (α β : ℝ) (φ : SpaceTime d → ℂ) :
    phaseRotation α (phaseRotation β φ) = phaseRotation (α + β) φ := by
  funext x
  simp [phaseRotation, ← mul_assoc, ← Complex.exp_add, add_mul]

/-- The derivative of a differentiable complex scalar field after a phase rotation is the phase
factor times the derivative of the field. -/
lemma deriv_phaseRotation (α : ℝ) {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ)
    (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (phaseRotation α φ) = fun x => Complex.exp (α * Complex.I) * ∂_ μ φ x :=
  deriv_const_smul μ (Complex.exp (α * Complex.I)) hφ

/-- The modulus of a complex scalar field is unchanged by a phase rotation. -/
lemma norm_phaseRotation (α : ℝ) (φ : SpaceTime d → ℂ) (x : SpaceTime d) :
    ‖phaseRotation α φ x‖ = ‖φ x‖ := by
  simp [phaseRotation, Complex.norm_exp_ofReal_mul_I]

/-- The Lagrangian density of a complex scalar field is invariant under global phase rotations. -/
lemma lagrangianDensity_phaseRotation (S : ComplexScalarField) (α : ℝ) {φ : SpaceTime d → ℂ}
    (hφ : Differentiable ℝ φ) :
    lagrangianDensity S (phaseRotation α φ) = lagrangianDensity S φ := by
  funext x
  simp only [lagrangianDensity, deriv_phaseRotation α hφ, norm_mul, norm_phaseRotation,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-!

## C. Charge conjugation

-/

/-- The charge conjugate `φ*` of a complex scalar field, its complex conjugate. -/
noncomputable def chargeConjugate (φ : SpaceTime d → ℂ) : SpaceTime d → ℂ :=
  fun x => conj (φ x)

/-- Charge conjugating twice gives back the field. -/
@[simp]
lemma chargeConjugate_chargeConjugate (φ : SpaceTime d → ℂ) :
    chargeConjugate (chargeConjugate φ) = φ := by
  funext x
  simp [chargeConjugate]

/-- The derivative of the charge conjugate of a differentiable complex scalar field is the complex
conjugate of its derivative. -/
lemma deriv_chargeConjugate {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (chargeConjugate φ) = fun x => conj (∂_ μ φ x) :=
  SpaceTime.deriv_conj hφ μ

/-- The Lagrangian density of a complex scalar field is the same for its charge conjugate. -/
lemma lagrangianDensity_chargeConjugate (S : ComplexScalarField) {φ : SpaceTime d → ℂ}
    (hφ : Differentiable ℝ φ) :
    lagrangianDensity S (chargeConjugate φ) = lagrangianDensity S φ := by
  funext x
  simp [lagrangianDensity, deriv_chargeConjugate hφ, chargeConjugate]

end ComplexScalarField
