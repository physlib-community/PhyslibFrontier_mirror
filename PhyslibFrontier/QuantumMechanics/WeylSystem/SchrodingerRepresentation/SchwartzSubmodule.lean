/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Distribution.SchwartzSpace
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.Fourier

/-!
# The Schwartz domain of the Schrödinger representation

## i. Overview

A state in the Schrödinger representation has a smooth orbit under phase-space displacements
exactly when its wavefunction is Schwartz. Thus the CCR representation obtained by differentiating
the Weyl operators on smooth vectors agrees with the usual Schrödinger representation, including
its domain. The Stone–von Neumann equivalence identifies this domain in any regular irreducible
representation of the finite-dimensional Weyl relations.

## ii. Key results

- `smoothVectors_schrodingerRepresentation` : the smooth vectors are the Schwartz submodule.
- `ofWeylSystem_schrodingerRepresentation` : the two Schrödinger CCR representations agree.
- `stone_von_neumann_schwartzSubmodule` : simultaneous transport of the domain and all field
  polynomials to the Schwartz realization.

## iii. Table of contents

- A. The smooth domain
- B. The canonical commutation relations
- C. Unitary equivalence on the Schwartz domain

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  <https://doi.org/10.1007/978-1-4614-7116-5_14>. [ref: hall2013quantum]

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

/-!

## A. The smooth domain

-/

/-- Every smooth vector of the Schrödinger representation has a Schwartz wavefunction. -/
lemma exists_schwartzEquiv_eq_of_mem_smoothVectors {n : ℕ} {ψ : SpaceDHilbertSpace n}
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) :
    ∃ f : 𝓢(Space n, ℂ), (schwartzEquiv volume f : SpaceDHilbertSpace n) = ψ := by
  obtain ⟨f, he, hf, _⟩ := exists_contDiff_of_mem_smoothVectors_schrodingerRepresentation hψ
  obtain ⟨g, hg⟩ := SchwartzMap.exists_eq_of_bounded_iteratedFDeriv_one_add_norm_sq_pow_smul hf
    (fun m k => by
      simpa only [Complex.real_smul] using
        exists_norm_iteratedFDeriv_one_add_norm_sq_pow_mul_le_of_mem_smoothVectors
          hψ hf.continuous he m k)
  refine ⟨g, ext_iff.mpr ?_⟩
  rw [← hg] at he
  exact (schwartzEquiv_coe_ae g).trans he.symm

/-- The smooth vectors for Schrödinger Weyl displacements are exactly the Schwartz states. -/
lemma smoothVectors_schrodingerRepresentation (n : ℕ) :
    (schrodingerRepresentation n).smoothVectors = SchwartzSubmodule n := by
  refine le_antisymm ?_ (schwartzSubmodule_le_smoothVectors_schrodingerRepresentation n)
  intro ψ hψ
  obtain ⟨f, rfl⟩ := exists_schwartzEquiv_eq_of_mem_smoothVectors hψ
  exact (schwartzEquiv volume f).2

/-!

## B. The canonical commutation relations

-/

open CCRRepresentation

/-- Differentiating the Schrödinger Weyl operators on smooth vectors gives precisely the
Schrödinger CCR representation on the Schwartz domain. -/
lemma ofWeylSystem_schrodingerRepresentation (n : ℕ) :
    ofWeylSystem (schrodingerRepresentation n) (Space.symplecticForm_isAlt n)
      (schrodingerRepresentation_isRegular n) = CCRRepresentation.schrodingerRepresentation n := by
  refine CCRRepresentation.ext (smoothVectors_schrodingerRepresentation n) ?_
  intro x ψ hA hB
  let A := ofWeylSystem (schrodingerRepresentation n) (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n)
  exact (A.fieldOperator x).mem_graph_snd_inj ((A.fieldOperator x).mem_graph ⟨ψ, hA⟩)
    (LinearPMap.le_graph_of_le
      (fieldOperator_schrodingerRepresentation_le_fieldOperator_ofWeylSystem x)
      (((CCRRepresentation.schrodingerRepresentation n).fieldOperator x).mem_graph ⟨ψ, hB⟩)) rfl

/-- Every common invariant CCR domain for the Schrödinger generators consists of Schwartz
states. -/
lemma domain_le_schwartzSubmodule {n : ℕ}
    {A : CCRRepresentation (Space.symplecticForm n) (SpaceDHilbertSpace n)}
    (hA : ∀ x, A.fieldOperator x ≤ (schrodingerRepresentation n).generator x) :
    A.domain ≤ SchwartzSubmodule n := by
  rw [← smoothVectors_schrodingerRepresentation]
  exact domain_le_smoothVectors _ (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n) hA

/-!

## C. Unitary equivalence on the Schwartz domain

-/

variable? {V : Type*} [NormedPhaseSpace V] =>
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)}

open PolynomialCCRAlgebra

/-- A single Stone–von Neumann unitary carries the smooth vectors onto the Schwartz domain
and intertwines all polynomial observables there. -/
lemma stone_von_neumann_schwartzSubmodule (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hreg : W.IsRegular) (hirr : W.IsIrreducible) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n) (U : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n)
      (hφ : ∀ x y, Space.symplecticForm n (φ x) (φ y) = ω x y),
      W.Intertwining (schrodingerRepresentation n) φ U ∧
      (∀ ψ, ψ ∈ W.smoothVectors ↔ U ψ ∈ SchwartzSubmodule n) ∧
      ∀ p ψ χ, (ψ, χ) ∈ ((ofWeylSystem W hω hreg).polynomialOperator p).graph ↔
        (U ψ, U χ) ∈ ((CCRRepresentation.schrodingerRepresentation n).polynomialOperator
          (symplecticEquiv φ hφ p)).graph := by
  obtain ⟨n, φ, U, hφ, hU, hp⟩ := stone_von_neumann_polynomialOperator hω hnd hreg hirr
  rw [ofWeylSystem_schrodingerRepresentation] at hp
  refine ⟨n, φ, U, hφ, hU, ?_, hp⟩
  rw [← smoothVectors_schrodingerRepresentation]
  exact mem_smoothVectors_iff_of_intertwining hU

end WeylSystem

end QuantumMechanics
