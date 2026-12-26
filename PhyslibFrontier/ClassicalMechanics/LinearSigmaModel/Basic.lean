/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
/-!

# The O(N) linear sigma model

## i. Overview

The linear sigma model describes `N` real scalar fields, whose values form a vector `φ` with `N`
components. Its potential is `V(φ) = λ (‖φ‖² - v²)²`. The coupling `λ > 0` sets the strength of the
interaction, and `v > 0` is the vacuum expectation value. For `N = 2` the graph of the potential has
the shape of a Mexican hat.

Gell-Mann and Lévy introduced the sigma model in 1960. It is named after a field of their model,
the σ meson.

The potential depends only on the length of `φ`, so it is invariant under the rotations and
reflections of `φ`, which form the group O(N). Its minima are the configurations of length `v`. They
form a sphere, and O(N) moves them into each other. The configuration `φ = 0`, which O(N) leaves
unchanged, is not a minimum. The symmetry is therefore spontaneously broken by the choice of a
minimum. The masses of the fields around a minimum are found in `LinearSigmaModel/MassMatrix.lean`.

## ii. Key results

- `ClassicalMechanics.LinearSigmaModel` : the coupling and the vacuum expectation value.
- `ClassicalMechanics.LinearSigmaModel.potential` : the potential `λ (‖φ‖² - v²)²`.
- `ClassicalMechanics.LinearSigmaModel.potential_linearIsometryEquiv_apply` : the potential is
  invariant under O(N).
- `ClassicalMechanics.LinearSigmaModel.isMinOn_potential_iff` : the minima of the potential are
  the configurations of length `v`.
- `ClassicalMechanics.LinearSigmaModel.gradient_potential` : the gradient of the potential is
  `4 λ (‖φ‖² - v²) φ`.

## iii. Table of contents

- A. The linear sigma model
- B. The potential and its O(N) symmetry
- C. The minima of the potential
- D. The gradient of the potential

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1 (the
  linear sigma model, its O(N) symmetry and its minima). Their potential
  `-½ μ² ‖φ‖² + ¼ λ' ‖φ‖⁴` is the one used here up to a constant, with `λ' = 4 λ` and
  `μ² = 4 λ v²`. [ref: peskin_schroeder_qft]
* M. Gell-Mann and M. Lévy, The axial vector current in beta decay, Nuovo Cim. 16 (1960),
  705–726, section 5, according to the Wikipedia article below (the sigma model).
  <https://doi.org/10.1007/BF02859738>. [ref: gell_mann_levy_1960]
* Wikipedia contributors, Sigma model, section Overview (the sigma model was introduced in
  section 5 of the paper of Gell-Mann and Lévy, and is named after the σ meson of their model).
  <https://en.wikipedia.org/wiki/Sigma_model#Overview>. [ref: wikipedia_sigma_model]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace

/-!

## A. The linear sigma model

-/

/-- The parameters of the O(N) linear sigma model, a model of `N` real scalar fields with the
potential `λ (‖φ‖² - v²)²`. -/
structure LinearSigmaModel (N : ℕ) where
  /-- The coupling `λ`, the strength of the interaction. -/
  coupling : ℝ
  /-- The vacuum expectation value `v`, the length of the field at a minimum of the potential. -/
  vacuumExpectationValue : ℝ
  coupling_pos : 0 < coupling
  vacuumExpectationValue_pos : 0 < vacuumExpectationValue

namespace LinearSigmaModel

variable {N : ℕ} (S : LinearSigmaModel N)

/-!

## B. The potential and its O(N) symmetry

-/

/-- The potential `λ (‖φ‖² - v²)²` of the linear sigma model, with `λ` the coupling and `v` the
vacuum expectation value. -/
noncomputable def potential (φ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  S.coupling * (‖φ‖ ^ 2 - S.vacuumExpectationValue ^ 2) ^ 2

lemma potential_apply (φ : EuclideanSpace ℝ (Fin N)) :
    S.potential φ = S.coupling * (‖φ‖ ^ 2 - S.vacuumExpectationValue ^ 2) ^ 2 := rfl

/-- The potential of the linear sigma model is smooth. -/
lemma contDiff_potential {n : WithTop ℕ∞} : ContDiff ℝ n S.potential :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)

/-- The potential of the linear sigma model is invariant under every rotation or reflection `U` of
the fields, that is under the group O(N). -/
@[simp]
lemma potential_linearIsometryEquiv_apply
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N)) : S.potential (U φ) = S.potential φ := by
  simp [potential_apply]

/-!

## C. The minima of the potential

-/

/-- The potential of the linear sigma model is nonnegative. -/
lemma potential_nonneg (φ : EuclideanSpace ℝ (Fin N)) : 0 ≤ S.potential φ :=
  mul_nonneg S.coupling_pos.le (sq_nonneg _)

/-- The potential of the linear sigma model vanishes exactly at the configurations whose length is
the vacuum expectation value. -/
lemma potential_eq_zero_iff {φ : EuclideanSpace ℝ (Fin N)} :
    S.potential φ = 0 ↔ ‖φ‖ = S.vacuumExpectationValue := by
  rw [potential_apply, mul_eq_zero_iff_left S.coupling_pos.ne', sq_eq_zero_iff, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg φ) S.vacuumExpectationValue_pos.le]

/-- With at least one field, the minima of the potential of the linear sigma model are exactly the
configurations whose length is the vacuum expectation value. -/
lemma isMinOn_potential_iff [NeZero N] {φ : EuclideanSpace ℝ (Fin N)} :
    IsMinOn S.potential Set.univ φ ↔ ‖φ‖ = S.vacuumExpectationValue := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h => ?_, fun h χ => (S.potential_eq_zero_iff.mpr h).trans_le (S.potential_nonneg χ)⟩
  have hv : S.potential (EuclideanSpace.single 0 S.vacuumExpectationValue) = 0 := by
    simp [potential_eq_zero_iff, abs_of_pos S.vacuumExpectationValue_pos]
  exact S.potential_eq_zero_iff.mp (((h _).trans_eq hv).antisymm (S.potential_nonneg φ))

/-!

## D. The gradient of the potential

-/

/-- The gradient of the potential of the linear sigma model is `4 λ (‖φ‖² - v²) φ`, with `λ` the
coupling and `v` the vacuum expectation value. -/
lemma gradient_potential (φ : EuclideanSpace ℝ (Fin N)) :
    gradient S.potential φ =
      (4 * S.coupling * (‖φ‖ ^ 2 - S.vacuumExpectationValue ^ 2)) • φ := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  have h := HasFDerivAt.const_mul (HasFDerivAt.pow (HasFDerivAt.sub_const
    (S.vacuumExpectationValue ^ 2) (hasStrictFDerivAt_norm_sq φ).hasFDerivAt) 2) S.coupling
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ψ => ?_)
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply,
    coe_innerSL_apply, smul_eq_mul, map_smul, toDual_apply_apply]
  ring

end LinearSigmaModel

end ClassicalMechanics
