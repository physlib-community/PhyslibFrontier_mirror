/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsIrreducible
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.Lift
/-!

# Irreducibility of Weyl algebra representations

## i. Overview

To test irreducibility, it suffices to check which closed subspaces are invariant
under the represented Weyl operators.

## ii. Key results

- `isIrreducible_map_iff` : the criterion for irreducibility.

## iii. Table of contents

- A. Irreducibility of Weyl algebra representations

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

## A. Irreducibility of Weyl algebra representations

-/

variable {hω : ω.IsAlt}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped CStarAlgebra

/-- A closed subspace is invariant under the represented Weyl algebra exactly when it is
invariant under the represented Weyl operators. -/
lemma forall_apply_mem_iff_weylSystem (π : WeylAlgebra hω →⋆ₐ[ℂ] (H →L[ℂ] H))
    (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    (∀ a, ∀ ψ ∈ K, π a ψ ∈ K) ↔ ∀ x, ∀ ψ ∈ K, π (weylSystem hω x) ψ ∈ K := by
  refine ⟨fun h x => h _, fun h a ψ hψ => ?_⟩
  refine (isCCRAlgebra_weylSystem hω).denseRange_linearCombination.induction_on a
    (p := fun b => π b ψ ∈ K) (hK.preimage ((map_continuous π).clm_apply continuous_const)) ?_
  intro c
  rw [WeylSystem.map_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_apply]
  exact K.sum_mem fun x _ => K.smul_mem _ (h x ψ hψ)

/-- Irreducibility of the represented Weyl system is equivalent to the absence of nontrivial
closed invariant subspaces for the algebra on a nonzero Hilbert space. -/
lemma isIrreducible_map_iff [Nontrivial H] (π : WeylAlgebra hω →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ((weylSystem hω).map π).IsIrreducible ↔ ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ a, ∀ ψ ∈ K, π a ψ ∈ K) → K = ⊥ ∨ K = ⊤ := by
  constructor
  · exact fun h K hK hi => h.eq_bot_or_eq_top K hK ((forall_apply_mem_iff_weylSystem π K hK).mp hi)
  · exact fun h => ⟨inferInstance,
      fun K hK hi => h K hK ((forall_apply_mem_iff_weylSystem π K hK).mpr hi)⟩

end QuantumMechanics.WeylAlgebra
