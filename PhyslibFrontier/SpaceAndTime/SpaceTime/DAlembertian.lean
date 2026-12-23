/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.Derivatives
/-!

# The d'Alembertian on spacetime

## i. Overview

The d'Alembertian, or wave operator, is the differential operator of relativistic wave equations.
Physlib's Minkowski metric is mostly minus. So the d'Alembertian is the sum over the coordinates
`μ` of `minkowskiMatrix μ μ` times the second derivative along `μ`. The time coordinate is the
speed of light times the time. So the d'Alembertian is the second time derivative divided by the
square of the speed of light, minus the Laplacian.

A free scalar field of definite mass obeys the Klein–Gordon equation. Take the mass times
the speed of light, divided by the reduced Planck constant. The equation says that the
d'Alembertian of the field is minus the square of this number times the field.

In this module we define the d'Alembertian of a field with values in any real normed vector
space. We
prove that it is linear on twice continuously differentiable fields. So superpositions of
solutions of the Klein–Gordon equation with the same mass are again solutions.

## ii. Key results

- `SpaceTime.dAlembertian` : the d'Alembertian of a field on spacetime.
- `SpaceTime.dAlembertian_const_smul` : the d'Alembertian commutes with constant factors.
- `SpaceTime.dAlembertian_finset_sum` : the d'Alembertian of a finite sum of fields is the sum of
  their d'Alembertians.

## iii. Table of contents

- A. The d'Alembertian
- B. Linearity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the Klein–Gordon equation for the Fourier transform of a wave function
  on a mass shell. Their metric is mostly plus, so their wave operator `□` is minus the
  d'Alembertian here.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 2.2, the Klein–Gordon
  equation with the mostly minus metric. [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace SpaceTime

variable {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-!

## A. The d'Alembertian

-/

/-- The d'Alembertian, or wave operator, of a field on spacetime. It is the sum over the
coordinates `μ` of `minkowskiMatrix μ μ` times the second derivative along `μ`. This is the
second time derivative divided by the square of the speed of light, minus the Laplacian. -/
noncomputable def dAlembertian (f : SpaceTime d → M) : SpaceTime d → M :=
  ∑ μ, minkowskiMatrix μ μ • ∂_ μ (∂_ μ f)

/-- The d'Alembertian of a field at an event, as the sum over the coordinates `μ` of
`minkowskiMatrix μ μ` times the second derivative along `μ`. -/
lemma dAlembertian_apply (f : SpaceTime d → M) (x : SpaceTime d) :
    dAlembertian f x = ∑ μ, minkowskiMatrix μ μ • ∂_ μ (∂_ μ f) x := by
  simp only [dAlembertian, Finset.sum_apply, Pi.smul_apply]

/-!

## B. Linearity

-/

/-- The d'Alembertian of a twice continuously differentiable field times a constant is the
constant times its d'Alembertian. -/
lemma dAlembertian_const_smul {R : Type} [Semiring R] [Module R M] [SMulCommClass ℝ R M]
    [ContinuousConstSMul R M] (a : R) {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f) :
    dAlembertian (a • f) = a • dAlembertian f := by
  simp only [dAlembertian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_const_smul μ a (hf.differentiable (by norm_num)),
    deriv_const_smul μ a (differentiable_deriv μ f hf), smul_comm]

/-- The d'Alembertian of a finite sum of twice continuously differentiable fields is the sum of
their d'Alembertians. -/
lemma dAlembertian_finset_sum {ι : Type} (s : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) :
    dAlembertian (∑ i ∈ s, f i) = ∑ i ∈ s, dAlembertian (f i) := by
  simp only [dAlembertian]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_finset_sum μ s fun i hi => (hf i hi).differentiable (by norm_num),
    deriv_finset_sum μ s fun i hi => differentiable_deriv μ (f i) (hf i hi), Finset.smul_sum]

end SpaceTime
