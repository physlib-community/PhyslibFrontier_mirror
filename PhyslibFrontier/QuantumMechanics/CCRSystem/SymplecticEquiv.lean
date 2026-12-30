/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.PolynomialCCRAlgebra
/-!

# Symplectic coordinate changes in the polynomial CCR algebra

## i. Overview

A linear change of phase-space coordinates preserving the commutator form acts on
polynomials by replacing each field by the corresponding field in the new coordinates.
This preserves the order of factors and the adjoint. The form may be degenerate.

## ii. Key results

- `PolynomialCCRAlgebra.symplecticEquiv` : the induced star algebra isomorphism.
- `PolynomialCCRAlgebra.lift_comp_symplecticEquiv` : compatibility with realizations.

## iii. Table of contents

- A. Change of coordinates

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3, equation (22),
  https://arxiv.org/pdf/math-ph/0511030#page=12. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.PolynomialCCRAlgebra

/-!

## A. Change of coordinates

-/

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
variable (φ : V ≃ₗ[ℝ] V') (hφ : ∀ x y, ω' (φ x) (φ y) = ω x y)

/-- The star isomorphism of polynomial CCR algebras induced by a linear equivalence
preserving the commutator form. -/
def symplecticEquiv : PolynomialCCRAlgebra ω ≃⋆ₐ[ℂ] PolynomialCCRAlgebra ω' := by
  have hi : ∀ x y, ω (φ.symm x) (φ.symm y) = ω' x y := by simp [← hφ]
  exact StarAlgEquiv.ofStarAlgHom
    (lift ((ccrSystem ω').comp φ.toLinearMap hφ))
    (lift ((ccrSystem ω).comp φ.symm.toLinearMap hi))
    (hom_ext fun x => by simp [CCRSystem.comp_apply])
    (hom_ext fun x => by simp [CCRSystem.comp_apply])

@[simp]
lemma symplecticEquiv_ccrSystem (x : V) :
    symplecticEquiv φ hφ (ccrSystem ω x) = ccrSystem ω' (φ x) :=
  lift_ccrSystem ((ccrSystem ω').comp φ.toLinearMap hφ) x

@[simp]
lemma symplecticEquiv_symm_ccrSystem (x : V') :
    (symplecticEquiv φ hφ).symm (ccrSystem ω' x) = ccrSystem ω (φ.symm x) := by
  apply (symplecticEquiv φ hφ).injective
  simp

lemma symplecticEquiv_symm_apply_apply
    (hi : ∀ x y, ω (φ.symm x) (φ.symm y) = ω' x y) (p : PolynomialCCRAlgebra ω) :
    symplecticEquiv φ.symm hi (symplecticEquiv φ hφ p) = p := by
  have he : (symplecticEquiv φ.symm hi).toStarAlgHom.comp (symplecticEquiv φ hφ).toStarAlgHom =
      StarAlgHom.id ℂ (PolynomialCCRAlgebra ω) := hom_ext fun x => by simp
  exact DFunLike.congr_fun he p

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

/-- Changing coordinates before evaluating a field polynomial is equivalent to relabeling
its fields in the realization. -/
lemma lift_comp_symplecticEquiv (A : CCRSystem ω' 𝒜) :
    (lift A).comp (symplecticEquiv φ hφ).toStarAlgHom = lift (A.comp φ.toLinearMap hφ) := by
  apply hom_ext
  intro x
  simp [CCRSystem.comp_apply]

end QuantumMechanics.PolynomialCCRAlgebra
