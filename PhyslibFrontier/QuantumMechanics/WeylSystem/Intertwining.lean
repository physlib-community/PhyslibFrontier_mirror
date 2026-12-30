/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.SmoothVectors
/-!

# Intertwining Weyl systems and smooth vectors

## i. Overview

A unitary change of representation of the Weyl relations also transforms the unbounded
field operators. We compare their graphs so that the statement includes equality of domains.
We allow a linear change of phase-space coordinates, as in the Stone–von Neumann theorem.

There are two domains of interest. Each generator has its own maximal domain. The smooth
vectors form a common invariant domain for all the fields and hence for their products.

## ii. Key results

- `WeylSystem.mem_graph_generator_iff_of_intertwining` : transport of the full generators.
- `WeylSystem.mem_smoothVectors_iff_of_intertwining` : transport of the smooth domain.

## iii. Table of contents

- A. Generators
- B. Smooth vectors

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  <https://doi.org/10.1007/978-1-4614-7116-5_14>. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics.WeylSystem

/-- The normed real space of phase-space labels for differentiating Weyl orbits. -/
@[variable_alias]
structure NormedPhaseSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

variable? {V : Type*} [NormedPhaseSpace V] =>
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable? {V' : Type*} [NormedPhaseSpace V'] =>
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
variable {ω : LinearMap.BilinForm ℝ V} {ω' : LinearMap.BilinForm ℝ V'}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
variable {W : WeylSystem ω (H →L[ℂ] H)} {W' : WeylSystem ω' (H' →L[ℂ] H')}
  {φ : V ≃ₗ[ℝ] V'} {U : H ≃ₗᵢ[ℂ] H'}

/-- A unitary `U` intertwines two Weyl systems if it carries each Weyl operator to the one
labelled by the corresponding vector under the linear coordinate change `φ`. -/
def Intertwining (W : WeylSystem ω (H →L[ℂ] H)) (W' : WeylSystem ω' (H' →L[ℂ] H'))
    (φ : V ≃ₗ[ℝ] V') (U : H ≃ₗᵢ[ℂ] H') : Prop :=
  ∀ x ψ, U (W x ψ) = W' (φ x) (U ψ)

variable (h : W.Intertwining W' φ U)

/-!

## A. Generators

-/

include h in
lemma intertwining_symm : W'.Intertwining W φ.symm U.symm := by
  intro x ψ
  apply U.injective
  simp [h _ _]

include h in
lemma mem_graph_generator_of_intertwining (x : V) {ψ χ : H}
    (hg : (ψ, χ) ∈ (W.generator x).graph) :
    (U ψ, U χ) ∈ (W'.generator (φ x)).graph := by
  rw [mem_graph_generator_iff] at hg ⊢
  simpa only [Function.comp_def, map_smul, map_sub, h _ _] using
    (U.continuous.tendsto χ).comp hg

include h in
/-- A unitary intertwining two Weyl systems identifies the full graphs of their generators. -/
lemma mem_graph_generator_iff_of_intertwining (x : V) (ψ χ : H) :
    (ψ, χ) ∈ (W.generator x).graph ↔ (U ψ, U χ) ∈ (W'.generator (φ x)).graph := by
  refine ⟨mem_graph_generator_of_intertwining h x, fun hg => ?_⟩
  simpa using mem_graph_generator_of_intertwining (intertwining_symm h) (φ x) hg

include h in
/-- A unitary intertwining two Weyl systems identifies the domains of corresponding generators. -/
lemma mem_domain_generator_iff_of_intertwining (x : V) (ψ : H) :
    ψ ∈ (W.generator x).domain ↔ U ψ ∈ (W'.generator (φ x)).domain := by
  constructor
  · intro hψ
    have hg := mem_graph_generator_of_intertwining h x ((W.generator x).mem_graph ⟨ψ, hψ⟩)
    obtain ⟨u, hu, _⟩ := (LinearPMap.mem_graph_iff _).1 hg
    dsimp at hu
    exact hu ▸ u.2
  · intro hψ
    have hg := ((W'.generator (φ x)).mem_graph ⟨U ψ, hψ⟩)
    obtain ⟨χ, hχ⟩ := U.surjective (W'.generator (φ x) ⟨U ψ, hψ⟩)
    rw [← hχ] at hg
    obtain ⟨u, hu, _⟩ := (LinearPMap.mem_graph_iff _).1
      ((mem_graph_generator_iff_of_intertwining h x ψ χ).2 hg)
    dsimp at hu
    exact hu ▸ u.2

/-!

## B. Smooth vectors

-/

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [FiniteDimensional ℝ V] in
include h in
lemma mem_smoothVectors_of_intertwining {ψ : H} (hψ : ψ ∈ W.smoothVectors) :
    U ψ ∈ W'.smoothVectors := by
  rw [mem_smoothVectors_iff] at hψ ⊢
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => U (W (φ.symm x) ψ)) :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (hψ.comp φ.symm.toContinuousLinearEquiv.contDiff)
  simpa only [h _ _, LinearEquiv.apply_symm_apply] using hc

include h in
/-- A unitary intertwining two Weyl systems maps their smooth vectors onto each other. -/
lemma mem_smoothVectors_iff_of_intertwining (ψ : H) :
    ψ ∈ W.smoothVectors ↔ U ψ ∈ W'.smoothVectors := by
  refine ⟨mem_smoothVectors_of_intertwining h, fun hψ => ?_⟩
  simpa using mem_smoothVectors_of_intertwining (intertwining_symm h) hψ

end QuantumMechanics.WeylSystem
