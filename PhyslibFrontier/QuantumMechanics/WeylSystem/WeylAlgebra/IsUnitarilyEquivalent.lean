/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsUnitarilyEquivalent
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.Lift
/-!

# Unitary equivalence of Weyl algebra representations

## i. Overview

A unitary that intertwines the represented Weyl operators also intertwines the
representations of the whole Weyl algebra.

## ii. Key results

- `forall_apply_eq_iff_weylSystem` : the criterion for unitary equivalence.

## iii. Table of contents

- A. Unitary equivalence of Weyl algebra representations

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2, https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.WeylAlgebra

variable? {V : Type*} [WeylSystem.PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : LinearMap.BilinForm ℝ V}

/-!

## A. Unitary equivalence of Weyl algebra representations

-/

variable {hω : ω.IsAlt}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- A unitary intertwines two representations of the Weyl algebra exactly when it intertwines
all their Weyl operators. -/
lemma forall_apply_eq_iff_weylSystem (π : WeylAlgebra hω →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : WeylAlgebra hω →⋆ₐ[ℂ] (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H') :
    (∀ a ψ, U (π a ψ) = ρ a (U ψ)) ↔
      ∀ x ψ, U (π (weylSystem hω x) ψ) = ρ (weylSystem hω x) (U ψ) := by
  refine ⟨fun h x => h _, fun h a ψ => ?_⟩
  have he : U.conjStarAlgEquiv.toStarAlgHom.comp π = ρ := by
    apply hom_ext
    intro x
    ext v
    simp [h]
  rw [← he]
  simp

end QuantumMechanics.WeylAlgebra
