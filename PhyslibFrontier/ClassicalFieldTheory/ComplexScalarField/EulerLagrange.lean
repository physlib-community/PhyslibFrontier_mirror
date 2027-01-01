/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ComplexScalarField.EquationOfMotion
/-!

# The Euler–Lagrange equations of a complex scalar field

## i. Overview

The Lagrangian density `∂_μ φ* ∂^μ φ - V(|φ|²)` of a complex scalar field is a function of the
value `φ` of the field and of the values `∂_μ φ` of its derivatives. The Euler–Lagrange equations
say that `∂_μ (∂ℒ/∂(∂_μ φ)) = ∂ℒ/∂φ`. The partial derivatives are computed in
`PhyslibFrontier/ClassicalFieldTheory/ComplexScalarField/Basic.lean`. Here the field is complex.
The partial derivatives are taken in every complex direction `δ`, covering both the real and the
imaginary part of `φ`.

For a differentiable potential, a twice continuously differentiable field satisfies these equations
exactly when `□φ + V'(|φ|²) φ = 0`, which is `ComplexScalarField.EquationOfMotion`.

## ii. Key results

- `ComplexScalarField.SatisfiesEulerLagrange` : the Euler–Lagrange equations of the Lagrangian
  density.
- `ComplexScalarField.satisfiesEulerLagrange_iff_equationOfMotion` : the Euler–Lagrange equations
  are the equation of motion `□φ + V'(|φ|²) φ = 0`.

## iii. Table of contents

- A. The Euler–Lagrange equations

## iv. References

* D. Tong, Quantum Field Theory lecture notes, sections 1.1 (the Euler–Lagrange equations,
  equation (1.3)) and 1.3.4 (Internal Symmetries: the complex scalar field).
  <https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html>. [ref: tong_qft]

-/

@[expose] public section

open SpaceTime
open scoped RealInnerProductSpace

namespace ComplexScalarField

variable {d : ℕ}

/-!

## A. The Euler–Lagrange equations

-/

/-- The Euler–Lagrange equations `∂_μ (∂ℒ/∂(∂_μ φ)) = ∂ℒ/∂φ` of the Lagrangian density of a
complex scalar field, in every complex direction `δ`. -/
def SatisfiesEulerLagrange (S : ComplexScalarField) (φ : SpaceTime d → ℂ) : Prop :=
  ∀ x δ, ∑ μ, ∂_ μ (fun y => fderiv ℝ (lagrangianDensityOfValues S (φ y)) (fun ν => ∂_ ν φ y)
      (Pi.single μ δ)) x =
    fderiv ℝ (fun v => lagrangianDensityOfValues S v (fun ν => ∂_ ν φ x)) (φ x) δ

/-- The divergence of the partial derivative of the Lagrangian density of a complex scalar field
with respect to the derivatives of the field, taken in the complex direction `δ`, is twice the real
inner product of the d'Alembertian of the field and `δ`. -/
lemma sum_deriv_fderiv_lagrangianDensityOfValues_momentum (S : ComplexScalarField)
    {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ) (x : SpaceTime d) (δ : ℂ) :
    ∑ μ, ∂_ μ (fun y => fderiv ℝ (lagrangianDensityOfValues S (φ y)) (fun ν => ∂_ ν φ y)
        (Pi.single μ δ)) x =
      2 * ⟪dAlembertian φ x, δ⟫ := by
  have hterm (μ : Fin 1 ⊕ Fin d) :
      ∂_ μ (fun y => fderiv ℝ (lagrangianDensityOfValues S (φ y)) (fun ν => ∂_ ν φ y)
          (Pi.single μ δ)) x =
        2 * (minkowskiMatrix μ μ * ⟪∂_ μ (∂_ μ φ) x, δ⟫) := by
    have hd : Differentiable ℝ (∂_ μ φ) := differentiable_deriv μ φ hφ
    have hfun : (fun y => fderiv ℝ (lagrangianDensityOfValues S (φ y)) (fun ν => ∂_ ν φ y)
          (Pi.single μ δ)) =
        (2 * minkowskiMatrix μ μ) • ((innerSL ℝ).flip δ ∘ ∂_ μ φ) := by
      funext y
      simp only [fderiv_lagrangianDensityOfValues_momentum, Pi.smul_apply, Function.comp_apply,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hfun, deriv_const_smul μ _ (((innerSL ℝ).flip δ).differentiable.comp hd),
      deriv_clm_comp μ _ hd]
    simp only [Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, smul_eq_mul, mul_assoc]
  simp only [hterm, dAlembertian_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]

/-- A complex scalar field satisfies the Euler–Lagrange equations of its Lagrangian density exactly
when it satisfies the equation of motion. -/
lemma satisfiesEulerLagrange_iff_equationOfMotion {S : ComplexScalarField}
    (hV : Differentiable ℝ S.potential) {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ) :
    S.SatisfiesEulerLagrange φ ↔ S.EquationOfMotion φ := by
  refine forall_congr' fun x => ?_
  have h (δ : ℂ) :
      (∑ μ, ∂_ μ (fun y => fderiv ℝ (lagrangianDensityOfValues S (φ y)) (fun ν => ∂_ ν φ y)
          (Pi.single μ δ)) x =
        fderiv ℝ (fun v => lagrangianDensityOfValues S v (fun ν => ∂_ ν φ x)) (φ x) δ) ↔
      ⟪dAlembertian φ x + _root_.deriv S.potential (‖φ x‖ ^ 2) • φ x, δ⟫ = 0 := by
    rw [sum_deriv_fderiv_lagrangianDensityOfValues_momentum S hφ,
      fderiv_lagrangianDensityOfValues_field S (hV _), inner_add_left, real_inner_smul_left]
    constructor <;> intro h <;> linarith
  simp only [h]
  exact ⟨fun h => inner_self_eq_zero.mp (h _), fun h δ => by rw [h, inner_zero_left]⟩

end ComplexScalarField
