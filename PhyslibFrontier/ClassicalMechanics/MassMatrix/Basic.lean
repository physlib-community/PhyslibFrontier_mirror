/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
/-!

# The mass matrix of a potential

## i. Overview

Let `V` be a potential on a real inner product space `E` of configurations `φ`, and let `φ₀` be a
configuration. Near `φ₀`, the force `-∇V` changes linearly with a small displacement `ψ`. To
first order, `-∇V(φ₀ + ψ) ≈ -∇V(φ₀) - M ψ`. The linear map `M` is the mass matrix of `V` at `φ₀`.
Its matrix elements are the second derivatives of the potential, `⟪M ψ, χ⟫ = ∂²V(φ₀)(ψ, χ)`, so
in an orthonormal basis `M` is the Hessian matrix `∂²V/∂φᵢ∂φⱼ`.

At an equilibrium `φ₀`, the mass matrix governs the small oscillations. For a particle of unit mass
in the potential `V`, its eigenvalues are the squared frequencies of the normal modes. For a scalar
field `φ(x)` with values in `E` and Lagrangian `½‖∂φ‖² - V(φ)`, they are the squared masses of the
particles. A zero eigenvalue is a massless mode.

For a potential that is twice continuously differentiable at `φ₀`, the mass matrix is symmetric,
so its eigenvalues are real.

## ii. Key results

- `ClassicalMechanics.massMatrix` : the mass matrix `M` of a potential at a configuration.
- `ClassicalMechanics.inner_massMatrix_apply` : `⟪M ψ, χ⟫ = ∂²V(φ₀)(ψ, χ)`.
- `ClassicalMechanics.massMatrix_isSymmetric` : the mass matrix is symmetric.
- `ClassicalMechanics.massMatrix_apply_eq_zero_iff` : `M ψ = 0` exactly when every second
  derivative `∂²V(φ₀)(ψ, χ)` vanishes.
- `ClassicalMechanics.card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker` : the number of zero
  eigenvalues of the mass matrix is the number of independent massless modes.

## iii. Table of contents

- A. The mass matrix
- B. Matrix elements and symmetry

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1 (the
  mass matrix `∂²V/∂φᵢ∂φⱼ` at the minimum of the potential). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-!

## A. The mass matrix

-/

/-- The mass matrix of the potential `V` at the configuration `φ₀`. It is the derivative of the
gradient `∇V` at `φ₀`, so displacing the configuration from `φ₀` by a small `ψ` changes the force
`-∇V` by `-massMatrix V φ₀ ψ`. -/
noncomputable def massMatrix (V : E → ℝ) (φ₀ : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient V) φ₀

variable {V : E → ℝ} {φ₀ : E}

/-- The mass matrix is the linear map `M` that gives the first-order change of the gradient of the
potential near `φ₀`. -/
lemma massMatrix_eq_of_hasFDerivAt {M : E →L[ℝ] E} (h : HasFDerivAt (gradient V) M φ₀) :
    massMatrix V φ₀ = M :=
  h.fderiv

/-!

## B. Matrix elements and symmetry

-/

/-- The matrix elements of the mass matrix are the second derivatives of the potential,
`⟪massMatrix V φ₀ ψ, χ⟫ = ∂²V(φ₀)(ψ, χ)`. -/
lemma inner_massMatrix_apply (hV : ContDiffAt ℝ 2 V φ₀) (ψ χ : E) :
    ⟪massMatrix V φ₀ ψ, χ⟫_ℝ = fderiv ℝ (fderiv ℝ V) φ₀ ψ χ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) φ₀ :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let L : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := fun c f => by simp
      cont := (toDual ℝ E).symm.continuous }
  have h : HasFDerivAt (gradient V) (L.comp (fderiv ℝ (fderiv ℝ V) φ₀)) φ₀ :=
    L.hasFDerivAt.comp φ₀ hd.hasFDerivAt
  rw [massMatrix_eq_of_hasFDerivAt h]
  simp [L, toDual_symm_apply]

/-- The mass matrix of a potential that is twice continuously differentiable is symmetric,
`⟪massMatrix V φ₀ ψ, χ⟫ = ⟪ψ, massMatrix V φ₀ χ⟫`. -/
lemma massMatrix_isSymmetric (hV : ContDiffAt ℝ 2 V φ₀) :
    (massMatrix V φ₀ : E →ₗ[ℝ] E).IsSymmetric := fun ψ χ => by
  rw [ContinuousLinearMap.coe_coe, inner_massMatrix_apply hV,
    real_inner_comm, inner_massMatrix_apply hV]
  exact hV.isSymmSndFDerivAt (by simp) ψ χ

/-- The displacement `ψ` is a massless mode, `massMatrix V φ₀ ψ = 0`, exactly when every second
derivative `∂²V(φ₀)(ψ, χ)` of the potential vanishes. -/
lemma massMatrix_apply_eq_zero_iff (hV : ContDiffAt ℝ 2 V φ₀) (ψ : E) :
    massMatrix V φ₀ ψ = 0 ↔ ∀ χ, fderiv ℝ (fderiv ℝ V) φ₀ ψ χ = 0 := by
  simp_rw [← inner_massMatrix_apply hV]
  exact ⟨fun h χ => by simp [h], fun h => inner_self_eq_zero.mp (h _)⟩

/-- The number of zero eigenvalues of the mass matrix, counted with multiplicity, is the number of
independent massless modes. -/
lemma card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker [FiniteDimensional ℝ E]
    (hV : ContDiffAt ℝ 2 V φ₀) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    Finset.card {i | (massMatrix_isSymmetric hV).eigenvalues hn i = 0} =
      Module.finrank ℝ (LinearMap.ker (massMatrix V φ₀ : E →ₗ[ℝ] E)) := by
  rw [← Module.End.eigenspace_zero]
  exact (massMatrix_isSymmetric hV).card_filter_eigenvalues_eq hn 0

end ClassicalMechanics
