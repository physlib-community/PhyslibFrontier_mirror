/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
/-!

# Derivatives of fields on spacetime

## i. Overview

The derivative `∂_ μ` of a finite superposition of differentiable fields, such as plane waves, is
the sum of their derivatives. Physlib's `SpaceTime.iteratedDeriv_sum` needs smooth terms.

A plane wave times a constant spinor is a complex scalar field times a constant vector. Its
derivative is the derivative of the scalar field times the vector.

## ii. Key results

- `SpaceTime.deriv_finset_sum` : the derivative of a finite sum of fields is the sum of their
  derivatives.
- `SpaceTime.deriv_smul_const` : the derivative of a scalar field times a constant vector.

## iii. Table of contents

- A. Derivatives of finite sums
- B. Derivatives of a scalar field times a constant

## iv. References

* Wikipedia, Dirac equation, section Plane wave solutions, for the plane waves times constant
  spinors, and their superpositions, whose derivatives these lemmas compute.
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]

-/

@[expose] public section

namespace SpaceTime

/-!

## A. Derivatives of finite sums

-/

/-- The derivative along the coordinate `μ` of a finite sum of differentiable fields is the sum of
their derivatives. -/
lemma deriv_finset_sum {d : ℕ} {ι M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (s : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    ∂_ μ (∑ i ∈ s, f i) = ∑ i ∈ s, ∂_ μ (f i) := by
  funext x
  rw [deriv_eq, fderiv_sum fun i hi => hf i hi x, Finset.sum_apply]
  simp only [sum_apply, deriv_eq]

/-!

## B. Derivatives of a scalar field times a constant

-/

/-- The derivative along the coordinate `μ` of a differentiable complex scalar field times a
constant vector `v` is the derivative of the scalar field times `v`. A plane wave times a constant
spinor is a field of this form. -/
lemma deriv_smul_const {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℂ} (hf : Differentiable ℝ f) (v : M) :
    ∂_ μ (fun x => f x • v) = fun x => ∂_ μ f x • v := by
  funext x
  rw [deriv_eq, fderiv_smul_const (hf x), ContinuousLinearMap.smulRight_apply, deriv_eq]

end SpaceTime
