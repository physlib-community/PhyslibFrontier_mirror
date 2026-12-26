/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsIrreducible
public import PhyslibFrontier.QuantumMechanics.WeylSystem.VacuumProjection
/-!

# Unitarily equivalent Weyl systems

## i. Overview

Two Weyl systems, `W` on the Hilbert space `H` and `W'` on `H'`, describe the same physics if a
unitary operator `U : H → H'` turns one into the other, `U W(x) = W'(x) U` for every phase-space
vector `x`. They are then called unitarily equivalent. For example, the position and momentum
pictures of a particle are related in this way by the Fourier transform.

It is enough to compare one cyclic state of each. A state `Ω` is cyclic if the finite
superpositions `∑_x c_x W(x) Ω`, with complex coefficients `c_x`, are dense. Let `Ω` and `Ω'` be
cyclic states that give all Weyl operators the same expectation values,
`⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩`. Then the two systems are unitarily equivalent, by a unitary operator
`U` with `U Ω = Ω'`. It sends each superposition `∑_x c_x W(x) Ω` to `∑_x c_x W'(x) Ω'`. By the Weyl
relations the norms of these superpositions depend only on the coefficients and the expectation
values, `WeylSystem.norm_linearCombination_apply_eq`, so `U` preserves norms. The superpositions are
dense, so `U` extends to all states. This is the uniqueness part of the Gelfand–Naimark–Segal (GNS)
construction. In an irreducible Weyl system every nonzero state is cyclic.

This applies to all regular irreducible Weyl systems of the phase space `ℝⁿ × ℝⁿ`. Each has a vacuum
`Ω`, a state with `⟨Ω, W(q, p) Ω⟩ = e^{-(‖q‖² + ‖p‖²)/4}`. These expectation values are the same for
every such system, so any two of them are unitarily equivalent. This is the main step of the
Stone–von Neumann theorem, `WeylSystem.stone_von_neumann`.

## ii. Key results

- `WeylSystem.IsUnitarilyEquivalent` : unitary equivalence of two Weyl systems.
- `WeylSystem.exists_linearIsometryEquiv_of_inner_apply_eq` : Weyl systems with cyclic states of
  the same expectation values are unitarily equivalent, by a unitary operator that maps one state
  to the other.
- `WeylSystem.isUnitarilyEquivalent_of_inner_apply_eq` : irreducible Weyl systems with a state of
  the same expectation values are unitarily equivalent.
- `WeylSystem.IsIrreducible.isUnitarilyEquivalent` : regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`
  are unitarily equivalent.

## iii. Table of contents

- A. Unitary equivalence
- B. Unitary equivalence from expectation values
- C. Regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem).
  [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 174 (announcement of the Stone–von
  Neumann theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/174>.
  [ref: stone_1930]
* J. von Neumann, Die Eindeutigkeit der Schrödingerschen Operatoren, Math. Ann. 104 (1931),
  570–578, Section 1, p. 572 (the theorem),
  <https://gdz.sub.uni-goettingen.de/id/PPN235181684_0104?tify=%7B%22pages%22%3A%5B576%5D%7D>,
  and Section 3, from p. 575 (its proof),
  <https://gdz.sub.uni-goettingen.de/id/PPN235181684_0104?tify=%7B%22pages%22%3A%5B579%5D%7D>.
  [ref: vonneumann_1931]
* O. Bratteli, D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1,
  Section 2.3.3, Theorem 2.3.16 (the Gelfand–Naimark–Segal representation of a state, unique up to
  unitary equivalence). [ref: bratteli_robinson_1]
* Wikipedia contributors, Gelfand–Naimark–Segal construction, section The GNS construction (two
  representations with cyclic vectors that give the same state are unitarily equivalent).
  <https://en.wikipedia.org/wiki/Gelfand%E2%80%93Naimark%E2%80%93Segal_construction#The_GNS_construction>.
  [ref: wikipedia_gns_construction]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-!

## A. Unitary equivalence

-/

/-- Two Weyl systems `W` and `W'` for the same form, on Hilbert spaces `H` and `H'`, are unitarily
equivalent if there is a unitary operator `U : H → H'` with `U W(x) ψ = W'(x) U ψ` for every
phase-space vector `x` and every state `ψ`. -/
def IsUnitarilyEquivalent (W : WeylSystem ω (H →L[ℂ] H)) (W' : WeylSystem ω (H' →L[ℂ] H')) :
    Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H', ∀ x ψ, U (W x ψ) = W' x (U ψ)

/-!

## B. Unitary equivalence from expectation values

-/

/-- Let `Ω` and `Ω'` be cyclic states of the Weyl systems `W` and `W'`. A state `Ω` is cyclic if its
superpositions `∑_x c_x W(x) Ω`, with complex coefficients `c_x`, are dense. If the two states give
the same expectation values, `⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩` for every phase-space vector `x`, then a
unitary operator `U` maps `Ω` to `Ω'` and turns `W` into `W'`. This is the uniqueness of the
Gelfand–Naimark–Segal representation of a state. -/
lemma exists_linearIsometryEquiv_of_inner_apply_eq {W : WeylSystem ω (H →L[ℂ] H)}
    {W' : WeylSystem ω (H' →L[ℂ] H')} {Ω : H} {Ω' : H'}
    (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω))
    (hd' : DenseRange (Finsupp.linearCombination ℂ fun x => W' x Ω'))
    (h : ∀ x, ⟪Ω, W x Ω⟫_ℂ = ⟪Ω', W' x Ω'⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H', U Ω = Ω' ∧ ∀ x ψ, U (W x ψ) = W' x (U ψ) := by
  have hn c := (norm_linearCombination_apply_eq h c).symm
  let T := (Finsupp.linearCombination ℂ fun x => W' x Ω').extendOfIsometry hd hn
  have hT (x : V) : T (W x Ω) = W' x Ω' := by
    simpa using LinearMap.extendOfIsometry_eq _ hd hn (.single x 1)
  have hsurj : Function.Surjective T := by
    rw [← Set.range_eq_univ, ← T.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    refine (hd'.mono ?_).closure_eq
    rintro _ ⟨c, rfl⟩
    exact ⟨_, LinearMap.extendOfIsometry_eq _ hd hn c⟩
  refine ⟨.ofSurjective T hsurj, ?_, fun x ψ => ?_⟩
  · simpa [LinearIsometryEquiv.coe_ofSurjective] using hT 0
  simp only [LinearIsometryEquiv.coe_ofSurjective]
  refine hd.induction_on ψ (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hT,
    ← mul_apply_eq_comp, apply_mul_apply, smul_apply]

/-- Two irreducible Weyl systems `W` and `W'` are unitarily equivalent if there are nonzero states
`Ω` and `Ω'` with the same expectation values, `⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩` for every phase-space
vector `x`. It is the uniqueness of the Gelfand–Naimark–Segal representation of a state, as in
Theorem 2.3.16 of Bratteli and Robinson, Volume 1. -/
lemma isUnitarilyEquivalent_of_inner_apply_eq {W : WeylSystem ω (H →L[ℂ] H)}
    {W' : WeylSystem ω (H' →L[ℂ] H')} (hW : W.IsIrreducible) (hW' : W'.IsIrreducible)
    {Ω : H} {Ω' : H'} (hΩ : Ω ≠ 0) (hΩ' : Ω' ≠ 0)
    (h : ∀ x, ⟪Ω, W x Ω⟫_ℂ = ⟪Ω', W' x Ω'⟫_ℂ) : W.IsUnitarilyEquivalent W' :=
  let ⟨U, _, hU⟩ := exists_linearIsometryEquiv_of_inner_apply_eq
    (hW.denseRange_linearCombination hΩ) (hW'.denseRange_linearCombination hΩ') h
  ⟨U, hU⟩

/-!

## C. Regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`

-/

/-- Any two regular irreducible Weyl systems `W` and `W'` of the phase space `ℝⁿ × ℝⁿ` are unitarily
equivalent. Both have a vacuum, and the vacuum expectation values of their Weyl operators agree.
This is the Stone–von Neumann theorem in canonical coordinates, Theorem 14.8 of Hall. Stone
announced it in 1930 and von Neumann proved it in 1931. -/
lemma IsIrreducible.isUnitarilyEquivalent {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)}
    {W' : WeylSystem (Space.symplecticForm n) (H' →L[ℂ] H')} (hW : W.IsIrreducible)
    (hW' : W'.IsIrreducible) (hreg : W.IsRegular) (hreg' : W'.IsRegular) :
    W.IsUnitarilyEquivalent W' := by
  have := hW.nontrivial
  have := hW'.nontrivial
  obtain ⟨Ω, hΩ, h⟩ := exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm hreg
  obtain ⟨Ω', hΩ', h'⟩ := exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm hreg'
  exact isUnitarilyEquivalent_of_inner_apply_eq hW hW' (norm_ne_zero_iff.1 (by simp [hΩ]))
    (norm_ne_zero_iff.1 (by simp [hΩ'])) fun x => (h x).trans (h' x).symm

end WeylSystem

end QuantumMechanics
