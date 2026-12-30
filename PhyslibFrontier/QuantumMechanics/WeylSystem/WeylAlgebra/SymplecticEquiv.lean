/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.Lift
/-!

# Symplectic changes of coordinates

## i. Overview

A symplectic coordinate change preserves the phase in the Weyl relations. It therefore
acts on all observables in the Weyl algebra, not just the generators.

## ii. Key results

- `symplecticEquiv` : the induced isomorphism of Weyl algebras.

## iii. Table of contents

- A. Symplectic changes of coordinates

## iv. References

* C. Bär, N. Ginoux and F. Pfäffle, Wave Equations on Lorentzian Manifolds and Quantization,
  Corollary 4.2.11, https://arxiv.org/pdf/0806.1036#page=128. [ref: baer_ginoux_pfaeffle_2007]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.WeylAlgebra

variable? {V : Type*} [WeylSystem.PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : LinearMap.BilinForm ℝ V}

/-!

## A. Symplectic changes of coordinates

-/

variable {𝒜 : Type*} [CStarAlgebra 𝒜]
variable (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
variable? {V' : Type*} [WeylSystem.PhaseSpace V'] =>
  {V' : Type*} [AddCommGroup V'] [Module ℝ V']
variable {ω' : LinearMap.BilinForm ℝ V'}
variable (hω' : ω'.IsAlt) (hnd' : ω'.Nondegenerate) (φ : V ≃ₗ[ℝ] V')
variable (hφ : ∀ x y, ω' (φ x) (φ y) = ω x y)

/-- The isomorphism of Weyl algebras induced by a symplectic change of coordinates. -/
def symplecticEquiv : WeylAlgebra hω ≃⋆ₐ[ℂ] WeylAlgebra hω' := by
  have hi : ∀ x y, ω (φ.symm x) (φ.symm y) = ω' x y := by
    intro x y
    simp [← hφ]
  exact StarAlgEquiv.ofStarAlgHom
    (lift hω hnd ((weylSystem hω').comp φ.toLinearMap hφ))
    (lift hω' hnd' ((weylSystem hω).comp φ.symm.toLinearMap hi))
    (hom_ext fun x => by simp [WeylSystem.comp_apply])
    (hom_ext fun x => by simp [WeylSystem.comp_apply])

@[simp]
lemma symplecticEquiv_weylSystem (x : V) :
    symplecticEquiv hω hnd hω' hnd' φ hφ (weylSystem hω x) = weylSystem hω' (φ x) :=
  lift_weylSystem hω hnd ((weylSystem hω').comp φ.toLinearMap hφ) x

@[simp]
lemma symplecticEquiv_symm_weylSystem (x : V') :
    (symplecticEquiv hω hnd hω' hnd' φ hφ).symm (weylSystem hω' x) =
      weylSystem hω (φ.symm x) := by
  apply (symplecticEquiv hω hnd hω' hnd' φ hφ).injective
  simp

/-- Changing symplectic coordinates before representing the Weyl algebra amounts to
relabeling the represented Weyl operators. -/
lemma lift_comp_symplecticEquiv (W' : WeylSystem ω' 𝒜) :
    (lift hω' hnd' W').comp (symplecticEquiv hω hnd hω' hnd' φ hφ).toStarAlgHom =
      lift hω hnd (W'.comp φ.toLinearMap hφ) := by
  apply hom_ext
  intro x
  simp [WeylSystem.comp_apply]

end QuantumMechanics.WeylAlgebra
