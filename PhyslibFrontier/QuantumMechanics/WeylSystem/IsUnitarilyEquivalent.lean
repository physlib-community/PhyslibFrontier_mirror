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

For irreducible Weyl systems it is enough to compare one state of each. If states `Ω` and `Ω'` give
all Weyl operators the same expectation values, `⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩`, then the two systems
are unitarily equivalent. The operator `U` sends each finite superposition `∑_x c_x W(x) Ω`, with
complex coefficients `c_x`, to `∑_x c_x W'(x) Ω'`. By the Weyl relations the norms of these
superpositions depend only on the coefficients and the expectation values,
`WeylSystem.norm_linearCombination_apply_eq`, so `U` preserves norms. By irreducibility the
superpositions are dense, so `U` extends to all states.

This applies to all regular irreducible Weyl systems of the phase space `ℝⁿ × ℝⁿ`. Each has a vacuum
`Ω`, a state with `⟨Ω, W(q, p) Ω⟩ = e^{-(‖q‖² + ‖p‖²)/4}`. These expectation values are the same for
every such system, so any two of them are unitarily equivalent. This is the main step of the
Stone–von Neumann theorem, `WeylSystem.stone_von_neumann`.

## ii. Key results

- `WeylSystem.IsUnitarilyEquivalent` : unitary equivalence of two Weyl systems.
- `WeylSystem.isUnitarilyEquivalent_of_inner_apply_eq` : irreducible Weyl systems with a state of
  the same expectation values are unitarily equivalent.
- `WeylSystem.IsIrreducible.isUnitarilyEquivalent` : regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`
  are unitarily equivalent.

## iii. Table of contents

- A. Unitary equivalence
- B. Unitary equivalence from expectation values
- C. Regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Chapter 14 (the Stone–von Neumann theorem).
  [ref: hall2013quantum]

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

/-- Two irreducible Weyl systems `W` and `W'` are unitarily equivalent if there are nonzero states
`Ω` and `Ω'` with the same expectation values, `⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩` for every phase-space
vector `x`. The unitary operator sends each finite superposition `∑_x c_x W(x) Ω`, with complex
coefficients `c_x`, to `∑_x c_x W'(x) Ω'`. These two superpositions have the same norm by
`norm_linearCombination_apply_eq`. -/
lemma isUnitarilyEquivalent_of_inner_apply_eq {W : WeylSystem ω (H →L[ℂ] H)}
    {W' : WeylSystem ω (H' →L[ℂ] H')} (hW : W.IsIrreducible) (hW' : W'.IsIrreducible)
    {Ω : H} {Ω' : H'} (hΩ : Ω ≠ 0) (hΩ' : Ω' ≠ 0)
    (h : ∀ x, ⟪Ω, W x Ω⟫_ℂ = ⟪Ω', W' x Ω'⟫_ℂ) : W.IsUnitarilyEquivalent W' := by
  have hd := hW.denseRange_linearCombination hΩ
  have hd' := hW'.denseRange_linearCombination hΩ'
  have hn c := (norm_linearCombination_apply_eq h c).symm
  let T := (Finsupp.linearCombination ℂ fun x => W' x Ω').extendOfIsometry hd hn
  have hT (x : V) : T (W x Ω) = W' x Ω' := by
    simpa using LinearMap.extendOfIsometry_eq _ hd hn (.single x 1)
  have hsurj : Function.Surjective T := by
    rw [← Set.range_eq_univ, ← T.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    refine (hd'.mono ?_).closure_eq
    rintro _ ⟨c, rfl⟩
    exact ⟨_, LinearMap.extendOfIsometry_eq _ hd hn c⟩
  refine ⟨.ofSurjective T hsurj, fun x ψ => ?_⟩
  simp only [LinearIsometryEquiv.coe_ofSurjective]
  refine hd.induction_on ψ (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hT,
    ← mul_apply_eq_comp, apply_mul_apply, smul_apply]

/-!

## C. Regular irreducible Weyl systems of `ℝⁿ × ℝⁿ`

-/

/-- Any two regular irreducible Weyl systems `W` and `W'` of the phase space `ℝⁿ × ℝⁿ` are unitarily
equivalent. Both have a vacuum, and the vacuum expectation values of their Weyl operators agree. -/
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
