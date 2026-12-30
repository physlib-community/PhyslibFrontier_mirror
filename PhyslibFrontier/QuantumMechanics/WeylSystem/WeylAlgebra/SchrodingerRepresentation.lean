/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.IsIrreducible
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.IsUnitarilyEquivalent
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.SymplecticEquiv
/-!

# The Schrödinger representation of the Weyl algebra

## i. Overview

The Schrödinger Weyl operators determine a representation of the entire Weyl algebra on
square-integrable wave functions. Closed invariant subspaces are the same for the algebra
and for its generators. Likewise, a unitary intertwining the generators intertwines every
observable in the algebra, including norm limits of finite sums of Weyl operators.

## ii. Key results

- `WeylAlgebra.schrodingerRepresentation` : the representation as a unital *-homomorphism.
- `WeylAlgebra.stone_von_neumann` : unitary equivalence on the whole algebra.

## iii. Table of contents

- A. The Schrödinger representation
- B. The Stone–von Neumann theorem

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2, https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8,
  https://doi.org/10.1007/978-1-4614-7116-5. [ref: hall2013quantum]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.WeylAlgebra

variable? {V : Type*} [WeylSystem.PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : LinearMap.BilinForm ℝ V}
variable {hω : ω.IsAlt}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. The Schrödinger representation

-/

/-- The Schrödinger representation of the Weyl algebra on square-integrable wave functions. -/
def schrodingerRepresentation (n : ℕ) : WeylAlgebra (Space.symplecticForm_isAlt n) →⋆ₐ[ℂ]
    (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n) :=
  lift _ (Space.symplecticForm_nondegenerate n) (WeylSystem.schrodingerRepresentation n)

@[simp]
lemma schrodingerRepresentation_weylSystem {n : ℕ} (x : Space n × Space n) :
    schrodingerRepresentation n (weylSystem _ x) = weylOperator x :=
  lift_weylSystem _ (Space.symplecticForm_nondegenerate n) _ x

/-- The Schrödinger representation preserves the norm of every Weyl algebra element. -/
lemma isometry_schrodingerRepresentation (n : ℕ) : Isometry (schrodingerRepresentation n) := by
  have := (WeylSystem.schrodingerRepresentation_isIrreducible n).nontrivial
  exact isometry_lift _ (Space.symplecticForm_nondegenerate n) _

/-- The Schrödinger representation of the Weyl algebra has no nontrivial closed invariant
subspaces. -/
lemma eq_bot_or_eq_top_of_schrodingerRepresentation_apply_mem {n : ℕ}
    (K : Submodule ℂ (SpaceDHilbertSpace n)) (hK : IsClosed (K : Set (SpaceDHilbertSpace n)))
    (hi : ∀ a, ∀ ψ ∈ K, schrodingerRepresentation n a ψ ∈ K) : K = ⊥ ∨ K = ⊤ := by
  apply (WeylSystem.schrodingerRepresentation_isIrreducible n).eq_bot_or_eq_top K hK
  intro x
  rw [WeylSystem.schrodingerRepresentation_apply, ← schrodingerRepresentation_weylSystem]
  exact hi _

/-!

## B. The Stone–von Neumann theorem

-/

/-- Every regular irreducible representation of the Weyl algebra of a finite-dimensional
symplectic space is unitarily equivalent to the Schrödinger representation in suitable
symplectic coordinates. -/
lemma stone_von_neumann [FiniteDimensional ℝ V] (hnd : ω.Nondegenerate)
    (π : WeylAlgebra hω →⋆ₐ[ℂ] (H →L[ℂ] H)) (hreg : ((weylSystem hω).map π).IsRegular)
    (hirr : ((weylSystem hω).map π).IsIrreducible) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n) (U : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n)
      (hφ : ∀ x y, Space.symplecticForm n (φ x) (φ y) = ω x y),
      ∀ a ψ, U (π a ψ) = schrodingerRepresentation n
        (symplecticEquiv hω hnd _ (Space.symplecticForm_nondegenerate n) φ hφ a) (U ψ) := by
  obtain ⟨n, φ, U, hφ, hU⟩ := WeylSystem.stone_von_neumann hω hnd hreg hirr
  let e := symplecticEquiv hω hnd (Space.symplecticForm_isAlt n)
    (Space.symplecticForm_nondegenerate n) φ hφ
  refine ⟨n, φ, U, hφ, (forall_apply_eq_iff_weylSystem π ((schrodingerRepresentation n).comp
    e.toStarAlgHom) U).mpr ?_⟩
  intro x ψ
  simpa [e] using hU x ψ

end QuantumMechanics.WeylAlgebra
