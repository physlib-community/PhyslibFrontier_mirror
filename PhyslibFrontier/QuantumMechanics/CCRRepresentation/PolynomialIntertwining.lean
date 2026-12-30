/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.OfWeylSystem
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.PolynomialRepresentation
public import PhyslibFrontier.QuantumMechanics.CCRSystem.SymplecticEquiv
/-!

# Unitary transport of polynomial CCR operators

## i. Overview

The fields act on a common invariant domain. A unitary carrying their graphs into the
corresponding graphs in a second representation does the same for every polynomial.
Inclusion matters when comparing different choices of invariant domain, such as Schwartz
functions and smooth vectors. For equivalent Weyl systems the smooth domains correspond
exactly, so the polynomial operators agree there in both directions.

## ii. Key results

- `CCRRepresentation.polynomialRepresentation_apply_of_intertwining` : transport on states.
- `CCRRepresentation.mem_graph_polynomialOperator_iff_of_intertwining` : transport on
  smooth vectors.

## iii. Table of contents

- A. Transport on a common invariant domain
- B. Transport on smooth vectors

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  <https://doi.org/10.1007/978-1-4614-7116-5_14>. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics.CCRRepresentation

open PolynomialCCRAlgebra WeylSystem

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
variable {U : H ≃ₗᵢ[ℂ] H'}

/-!

## A. Transport on a common invariant domain

-/

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
variable {φ : V ≃ₗ[ℝ] V'} (hφ : ∀ x y, ω' (φ x) (φ y) = ω x y)
variable {A : CCRRepresentation ω H} {B : CCRRepresentation ω' H'}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- A unitary intertwining the fields on corresponding states also intertwines every
ordered polynomial in the fields on those states. -/
lemma polynomialRepresentation_apply_of_intertwining
    (h : ∀ x (u : A.domain) (v : B.domain), U u = v → U (A x u : H) = B (φ x) v)
    (p : PolynomialCCRAlgebra ω) (u : A.domain) (v : B.domain) (hu : U u = v) :
    U (A.polynomialRepresentation p u : H) =
      B.polynomialRepresentation (symplecticEquiv φ hφ p) v := by
  induction p using PolynomialCCRAlgebra.induction generalizing u v with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, hu]
  | ccrSystem x => simpa using h x u v hu
  | add p q hp hq => simp [hp u v hu, hq u v hu]
  | mul p q hp hq => simpa using hp _ _ (hq u v hu)

omit [CompleteSpace H] [CompleteSpace H'] in
/-- A unitary carrying each field graph into its counterpart carries every polynomial
operator graph into its counterpart. -/
lemma mem_graph_polynomialOperator_of_intertwining
    (h : ∀ x ψ χ, (ψ, χ) ∈ (A.fieldOperator x).graph →
      (U ψ, U χ) ∈ (B.fieldOperator (φ x)).graph)
    (p : PolynomialCCRAlgebra ω) {ψ χ : H} (hg : (ψ, χ) ∈ (A.polynomialOperator p).graph) :
    (U ψ, U χ) ∈ (B.polynomialOperator (symplecticEquiv φ hφ p)).graph := by
  obtain ⟨u, hu, hv⟩ := (LinearPMap.mem_graph_iff _).1 hg
  dsimp at hu hv
  subst ψ χ
  obtain ⟨v, he, _⟩ := (LinearPMap.mem_graph_iff _).1
    (h 0 _ _ ((A.fieldOperator 0).mem_graph u))
  refine (LinearPMap.mem_graph_iff _).2 ⟨v, he, ?_⟩
  symm
  refine polynomialRepresentation_apply_of_intertwining hφ ?_ p u v he.symm
  intro x a b hab
  exact (B.fieldOperator (φ x)).mem_graph_snd_inj
    (h x _ _ ((A.fieldOperator x).mem_graph a)) ((B.fieldOperator (φ x)).mem_graph b) hab

end

/-!

## B. Transport on smooth vectors

-/

variable? {V : Type*} [NormedPhaseSpace V] =>
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {W : WeylSystem ω (H →L[ℂ] H)}
variable? {V' : Type*} [NormedPhaseSpace V'] =>
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
variable [FiniteDimensional ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
variable {W' : WeylSystem ω' (H' →L[ℂ] H')}
  {φ : V ≃ₗ[ℝ] V'} {U : H ≃ₗᵢ[ℂ] H'}
  (h : W.Intertwining W' φ U)

include h in
/-- Unitarily equivalent regular Weyl systems have equivalent polynomial CCR operators
on their smooth vectors. -/
lemma mem_graph_polynomialOperator_iff_of_intertwining
    (hφ : ∀ x y, ω' (φ x) (φ y) = ω x y)
    (hω : ω.IsAlt) (hW : W.IsRegular) (hω' : ω'.IsAlt) (hW' : W'.IsRegular)
    (p : PolynomialCCRAlgebra ω) (ψ χ : H) :
    (ψ, χ) ∈ ((ofWeylSystem W hω hW).polynomialOperator p).graph ↔
      (U ψ, U χ) ∈ ((ofWeylSystem W' hω' hW').polynomialOperator
        (symplecticEquiv φ hφ p)).graph := by
  have hf := mem_graph_fieldOperator_iff_of_intertwining h hω hW hω' hW'
  refine ⟨mem_graph_polynomialOperator_of_intertwining hφ (fun x u v => (hf x u v).mp) p,
    fun hg => ?_⟩
  have hi : ∀ x y, ω (φ.symm x) (φ.symm y) = ω' x y := by simp [← hφ]
  have hb := mem_graph_fieldOperator_iff_of_intertwining (intertwining_symm h) hω' hW' hω hW
  simpa only [symplecticEquiv_symm_apply_apply φ hφ hi,
      LinearIsometryEquiv.symm_apply_apply] using
    mem_graph_polynomialOperator_of_intertwining hi (fun x u v => (hb x u v).mp) _ hg

end QuantumMechanics.CCRRepresentation
