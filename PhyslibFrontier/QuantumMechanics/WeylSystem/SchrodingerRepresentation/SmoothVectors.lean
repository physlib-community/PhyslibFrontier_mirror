/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.PolynomialIntertwining
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.SchrodingerRepresentation
/-!

# Smooth vectors of the Schrödinger representation

## i. Overview

In the Schrödinger representation of the Weyl relations the Hilbert space is `L²(ℝⁿ)`. The Weyl
operators are `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`. A state `ψ` is a smooth vector if
`W_S(x) ψ` is a smooth function of the phase-space vector `x = (q, p)`.

Every Schwartz function is a smooth vector. The generator of `t ↦ W_S(t x)` acts on the Schwartz
functions as the field operator `A_S(x) = q·Q + p·P`, and `A_S(x)` maps them into themselves. So
`W_S(x) f` can be differentiated any number of times for a Schwartz function `f`.

## ii. Key results

- `WeylSystem.schwartzSubmodule_le_smoothVectors_schrodingerRepresentation` : the Schwartz functions
  are smooth vectors of the Schrödinger representation.
- `WeylSystem.contDiff_schrodingerRepresentation_apply_schwartzEquiv` : `W_S(x) f` is smooth in the
  phase-space vector `x` for every Schwartz function `f`.
- `WeylSystem.stone_von_neumann_polynomialOperator` : equivalence for all field polynomials.
- `WeylSystem.stone_von_neumann_generator` : simultaneous equivalence of the Weyl operators
  and their generators to those in the Schrödinger picture.

## iii. Table of contents

- A. The Schwartz functions are smooth vectors
- B. The Schrödinger picture
- C. Polynomial observables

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

## A. The Schwartz functions are smooth vectors

-/

/-- The Schwartz functions are smooth vectors of the Schrödinger representation of the Weyl
relations. -/
lemma schwartzSubmodule_le_smoothVectors_schrodingerRepresentation (n : ℕ) :
    SchwartzSubmodule n ≤ (schrodingerRepresentation n).smoothVectors :=
  CCRRepresentation.domain_le_smoothVectors _ (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n) (A := CCRRepresentation.schrodingerRepresentation n)
    schrodingerRepresentationFieldOperator_le_generator

/-- For every Schwartz function `f`, the state `W_S(x) f` is a smooth function of the phase-space
vector `x`. -/
lemma contDiff_schrodingerRepresentation_apply_schwartzEquiv {n : ℕ} (f : 𝓢(Space n, ℂ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun x => schrodingerRepresentation n x (schwartzEquiv volume f : SpaceDHilbertSpace n) :=
  ((schrodingerRepresentation n).mem_smoothVectors_iff).1
    (schwartzSubmodule_le_smoothVectors_schrodingerRepresentation n (schwartzEquiv volume f).2)

/-!

## B. The Schrödinger picture

-/

open CCRRepresentation

variable? {V : Type*} [NormedPhaseSpace V] =>
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)}

/-- In a regular irreducible Weyl system on a finite-dimensional symplectic phase space,
the generators are simultaneously unitarily equivalent to the Schrödinger generators
in suitable symplectic coordinates. -/
lemma stone_von_neumann_generator (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hreg : W.IsRegular) (hirr : W.IsIrreducible) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n) (U : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n),
      (∀ x y, Space.symplecticForm n (φ x) (φ y) = ω x y) ∧
      W.Intertwining (schrodingerRepresentation n) φ U ∧
      (∀ ψ, ψ ∈ W.smoothVectors ↔ U ψ ∈ (schrodingerRepresentation n).smoothVectors) ∧
      ∀ x ψ χ, (ψ, χ) ∈ (W.generator x).graph ↔
        (U ψ, U χ) ∈ ((schrodingerRepresentation n).generator (φ x)).graph := by
  obtain ⟨n, e, T, he, hT⟩ := stone_von_neumann hω hnd hreg hirr
  have h : W.Intertwining (schrodingerRepresentation n) e T := hT
  exact ⟨n, e, T, he, hT, mem_smoothVectors_iff_of_intertwining h,
    mem_graph_generator_iff_of_intertwining h⟩

variable {n : ℕ} {e : V ≃ₗ[ℝ] Space n × Space n} {T : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n}
  (hT : W.Intertwining (schrodingerRepresentation n) e T)

include hT in
/-- Schwartz wave functions give smooth vectors in every Weyl representation unitarily
equivalent to the Schrödinger representation. -/
lemma symm_apply_schwartzEquiv_mem_smoothVectors (f : 𝓢(Space n, ℂ)) :
    T.symm (schwartzEquiv volume f) ∈ W.smoothVectors := by
  rw [mem_smoothVectors_iff_of_intertwining hT, T.apply_symm_apply]
  exact schwartzSubmodule_le_smoothVectors_schrodingerRepresentation n (schwartzEquiv volume f).2

include hT in
/-- In the Schrödinger picture the CCR field of a regular Weyl system acts on Schwartz wave
functions as the corresponding linear combination of positions and momenta. -/
lemma ofWeylSystem_apply_symm_apply_schwartzEquiv (hω : ω.IsAlt) (hreg : W.IsRegular)
    (x : V) (f : 𝓢(Space n, ℂ)) :
    T (ofWeylSystem W hω hreg x
      ⟨T.symm (schwartzEquiv volume f), symm_apply_schwartzEquiv_mem_smoothVectors hT f⟩ : H) =
      (schwartzEquiv volume (schrodingerRepresentationFieldCLM (e x) f) :
        SpaceDHilbertSpace n) := by
  have hg := mem_graph_generator_of_intertwining hT x
    (W.mem_graph_generator_of_mem_smoothVectors x
      (symm_apply_schwartzEquiv_mem_smoothVectors hT f))
  rw [T.apply_symm_apply] at hg
  let A := CCRRepresentation.schrodingerRepresentation n
  have ha : ((schwartzEquiv volume f : SpaceDHilbertSpace n),
      (A (e x) (schwartzEquiv volume f) : SpaceDHilbertSpace n)) ∈
      (A.fieldOperator (e x)).graph :=
    (LinearPMap.mem_graph_iff _).2 ⟨schwartzEquiv volume f, rfl, rfl⟩
  have hle := (fieldOperator_schrodingerRepresentation_le_fieldOperator_ofWeylSystem (e x)).trans
    (fieldOperator_ofWeylSystem_le_generator _ _ _ _)
  rw [← schrodingerRepresentation_apply_schwartzEquiv]
  exact ((schrodingerRepresentation n).generator (e x)).mem_graph_snd_inj hg
    (LinearPMap.le_graph_of_le hle ha) rfl

/-!

## C. Polynomial observables

-/

open PolynomialCCRAlgebra

/-- In suitable symplectic coordinates a single unitary identifies all polynomial CCR
operators of a regular irreducible Weyl system on a finite-dimensional symplectic phase space
with their Schrödinger counterparts on smooth vectors. -/
lemma stone_von_neumann_polynomialOperator (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hreg : W.IsRegular) (hirr : W.IsIrreducible) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n) (U : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n)
      (hφ : ∀ x y, Space.symplecticForm n (φ x) (φ y) = ω x y),
      W.Intertwining (schrodingerRepresentation n) φ U ∧
      ∀ p ψ χ, (ψ, χ) ∈ ((ofWeylSystem W hω hreg).polynomialOperator p).graph ↔
        (U ψ, U χ) ∈ ((ofWeylSystem (schrodingerRepresentation n)
          (Space.symplecticForm_isAlt n) (schrodingerRepresentation_isRegular n)).polynomialOperator
            (symplecticEquiv φ hφ p)).graph := by
  obtain ⟨m, φ, U, hφ, hU⟩ := stone_von_neumann hω hnd hreg hirr
  exact ⟨m, φ, U, hφ, hU, mem_graph_polynomialOperator_iff_of_intertwining
    (W := W) (W' := schrodingerRepresentation m) (φ := φ) (U := U) hU hφ hω hreg _ _⟩

include hT in
/-- The inverse of a unitary intertwining a regular Weyl system with the Schrödinger
representation transports the action of every field polynomial on Schwartz states to the
corresponding action on smooth vectors. -/
lemma mem_graph_polynomialOperator_of_schrodingerRepresentation
    (he : ∀ x y, Space.symplecticForm n (e x) (e y) = ω x y)
    (hω : ω.IsAlt) (hreg : W.IsRegular) (p : PolynomialCCRAlgebra ω)
    {ψ χ : SpaceDHilbertSpace n}
    (hg : (ψ, χ) ∈ ((CCRRepresentation.schrodingerRepresentation n).polynomialOperator
      (symplecticEquiv e he p)).graph) :
    (T.symm ψ, T.symm χ) ∈ ((ofWeylSystem W hω hreg).polynomialOperator p).graph := by
  have hi : ∀ x y, ω (e.symm x) (e.symm y) = Space.symplecticForm n x y := by simp [← he]
  have hf := mem_graph_fieldOperator_iff_of_intertwining (intertwining_symm hT)
    (Space.symplecticForm_isAlt n) (schrodingerRepresentation_isRegular n) hω hreg
  rw [← symplecticEquiv_symm_apply_apply e he hi p]
  refine mem_graph_polynomialOperator_of_intertwining hi ?_ _ hg
  intro x u v huv
  exact (hf x u v).mp (LinearPMap.le_graph_of_le
    (fieldOperator_schrodingerRepresentation_le_fieldOperator_ofWeylSystem x) huv)

end WeylSystem

end QuantumMechanics
