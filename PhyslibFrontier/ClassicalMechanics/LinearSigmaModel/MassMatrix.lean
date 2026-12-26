/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhyslibFrontier.ClassicalMechanics.LinearSigmaModel.Basic
public import PhyslibFrontier.ClassicalMechanics.MassMatrix.Basic
/-!

# The masses of the O(N) linear sigma model

## i. Overview

The potential of the linear sigma model is `V(φ) = λ (‖φ‖² - v²)²`, for `N` real scalar fields that
form a vector `φ`. Let `φ₀` be a minimum of the potential, so that `‖φ₀‖ = v`. The mass matrix `M`
at `φ₀` acts on a small displacement `ψ` by `M ψ = 8 λ ⟪φ₀, ψ⟫ φ₀`.

A displacement along `φ₀` changes the length of the field. It is a mode of mass squared `8 λ v²`.
A displacement orthogonal to `φ₀` moves the field along the sphere of minima. It is a massless mode.
The model therefore has one massive mode and `N - 1` massless modes. Together they are all `N`
modes of the fields.

The massless modes are an example of Goldstone's theorem, due to Goldstone (1961). The rotations
of the fields move `φ₀` along the sphere of minima, at no cost in energy. The lemma
`ClassicalMechanics.IsInfinitesimalSymmetry.goldstone_theorem` proves the theorem for any potential
with an infinitesimal symmetry.

## ii. Key results

- `ClassicalMechanics.LinearSigmaModel.massMatrix_potential_apply` : the mass matrix at any
  configuration.
- `ClassicalMechanics.LinearSigmaModel.massMatrix_potential_apply_of_norm_eq` : the mass matrix at
  a minimum, `M ψ = 8 λ ⟪φ₀, ψ⟫ φ₀`.
- `ClassicalMechanics.LinearSigmaModel.finrank_eigenspace_massMatrix_potential_zero` : there are
  `N - 1` massless modes.
- `ClassicalMechanics.LinearSigmaModel.finrank_eigenspace_massMatrix_potential_massive` : there
  is one mode of mass squared `8 λ v²`.

## iii. Table of contents

- A. The mass matrix of the linear sigma model
- B. The massless modes
- C. The massive mode

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1 (the
  one massive field and `N - 1` massless fields of the linear sigma model, and Goldstone's theorem
  for a classical potential). Their mass squared `2 μ²` is `8 λ v²` here, since their `μ²` is
  `4 λ v²`. [ref: peskin_schroeder_qft]
* J. Goldstone, Field Theories with Superconductor Solutions, Nuovo Cimento 19 (1961), 154–164,
  abstract (solutions with less symmetry than the Lagrangian, which contain massless bosons).
  <https://doi.org/10.1007/BF02812722>. [ref: goldstone_1961]

-/

@[expose] public section

namespace ClassicalMechanics

namespace LinearSigmaModel

open InnerProductSpace Module

variable {N : ℕ} (S : LinearSigmaModel N) {φ₀ : EuclideanSpace ℝ (Fin N)}

/-!

## A. The mass matrix of the linear sigma model

-/

/-- The mass matrix of the linear sigma model at any configuration `φ` sends a displacement `ψ` to
`8 λ ⟪φ, ψ⟫ φ + 4 λ (‖φ‖² - v²) ψ`, with `λ` the coupling and `v` the vacuum expectation value. -/
lemma massMatrix_potential_apply (φ ψ : EuclideanSpace ℝ (Fin N)) :
    massMatrix S.potential φ ψ = (8 * S.coupling * ⟪φ, ψ⟫_ℝ) • φ +
      (4 * S.coupling * (‖φ‖ ^ 2 - S.vacuumExpectationValue ^ 2)) • ψ := by
  have h := HasFDerivAt.fun_smul (HasFDerivAt.const_mul (HasFDerivAt.sub_const
    (S.vacuumExpectationValue ^ 2) (hasStrictFDerivAt_norm_sq φ).hasFDerivAt) (4 * S.coupling))
    (hasFDerivAt_id φ)
  simp only [id_eq, ← S.gradient_potential] at h
  rw [massMatrix_eq_of_hasFDerivAt h]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  module

/-- At a minimum `φ₀` of the potential of the linear sigma model, the mass matrix sends a
displacement `ψ` to `8 λ ⟪φ₀, ψ⟫ φ₀`, with `λ` the coupling. -/
lemma massMatrix_potential_apply_of_norm_eq (hφ₀ : ‖φ₀‖ = S.vacuumExpectationValue)
    (ψ : EuclideanSpace ℝ (Fin N)) :
    massMatrix S.potential φ₀ ψ = (8 * S.coupling * ⟪φ₀, ψ⟫_ℝ) • φ₀ := by
  simp [massMatrix_potential_apply, hφ₀]

/-!

## B. The massless modes

-/

/-- At a minimum `φ₀` of the potential of the linear sigma model, the massless modes are the
displacements orthogonal to `φ₀`. -/
lemma eigenspace_massMatrix_potential_zero (hφ₀ : ‖φ₀‖ = S.vacuumExpectationValue) :
    End.eigenspace (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N))) 0 =
      (ℝ ∙ φ₀)ᗮ := by
  have h₀ : φ₀ ≠ 0 := norm_pos_iff.mp (hφ₀ ▸ S.vacuumExpectationValue_pos)
  ext ψ
  simp [S.massMatrix_potential_apply_of_norm_eq hφ₀, S.coupling_pos.ne', h₀,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The linear sigma model of `N` fields has `N - 1` independent massless modes, the Goldstone
bosons, at a minimum of its potential. -/
lemma finrank_eigenspace_massMatrix_potential_zero (hφ₀ : ‖φ₀‖ = S.vacuumExpectationValue) :
    finrank ℝ (End.eigenspace
      (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N))) 0) = N - 1 := by
  have h₀ : φ₀ ≠ 0 := norm_pos_iff.mp (hφ₀ ▸ S.vacuumExpectationValue_pos)
  have h := (ℝ ∙ φ₀).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton h₀, finrank_euclideanSpace_fin] at h
  rw [S.eigenspace_massMatrix_potential_zero hφ₀]
  omega

/-!

## C. The massive mode

-/

/-- At a minimum `φ₀` of the potential of the linear sigma model, the modes of mass squared
`8 λ v²` are the displacements along `φ₀`, with `λ` the coupling and `v` the vacuum expectation
value. -/
lemma eigenspace_massMatrix_potential_massive (hφ₀ : ‖φ₀‖ = S.vacuumExpectationValue) :
    End.eigenspace (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N)))
      (8 * S.coupling * S.vacuumExpectationValue ^ 2) = ℝ ∙ φ₀ := by
  have hm : 8 * S.coupling * S.vacuumExpectationValue ^ 2 ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) S.coupling_pos) (pow_pos S.vacuumExpectationValue_pos 2)).ne'
  ext ψ
  rw [End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
    S.massMatrix_potential_apply_of_norm_eq hφ₀, Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨(8 * S.coupling * S.vacuumExpectationValue ^ 2)⁻¹ *
    (8 * S.coupling * ⟪φ₀, ψ⟫_ℝ), ?_⟩, ?_⟩
  · rw [mul_smul, h, inv_smul_smul₀ hm]
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hφ₀, smul_smul]
    congr 1
    ring

/-- The linear sigma model has one independent mode of mass squared `8 λ v²` at a minimum of its
potential, with `λ` the coupling and `v` the vacuum expectation value. -/
lemma finrank_eigenspace_massMatrix_potential_massive
    (hφ₀ : ‖φ₀‖ = S.vacuumExpectationValue) :
    finrank ℝ (End.eigenspace (massMatrix S.potential φ₀ : End ℝ (EuclideanSpace ℝ (Fin N)))
      (8 * S.coupling * S.vacuumExpectationValue ^ 2)) = 1 := by
  rw [S.eigenspace_massMatrix_potential_massive hφ₀]
  exact finrank_span_singleton (norm_pos_iff.mp (hφ₀ ▸ S.vacuumExpectationValue_pos))

end LinearSigmaModel

end ClassicalMechanics
