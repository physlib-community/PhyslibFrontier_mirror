/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!

# Irreducible Weyl systems

## i. Overview

A Weyl system on a Hilbert space is irreducible if the Hilbert space cannot be split into smaller
pieces, each mapped into itself by all Weyl operators: the only closed subspaces invariant under
every `W(x)` are `0` and the whole space. Physically, the Weyl operators then act on a single
elementary system rather than on several copies of one. For example, the Schrödinger
representation of one spinless particle on `L²(ℝⁿ)` is irreducible, see
`WeylSystem.schrodingerRepresentation_isIrreducible`. For a particle with spin, on
`L²(ℝⁿ) ⊗ ℂ²`, the Weyl operators do not act on the spin, so each spin component spans an invariant
subspace.

Irreducibility can be tested on matrix elements: it holds exactly when the Hilbert space is nonzero
and for any two nonzero states `ψ` and `φ` there is an `x` with `⟨φ, W(x) ψ⟩ ≠ 0`.

By the Stone–von Neumann theorem, `WeylSystem.stone_von_neumann`, every
regular irreducible Weyl system of a finite-dimensional symplectic phase space is unitarily
equivalent to the Schrödinger representation. Stone announced the theorem in 1930 and von Neumann
published its proof in 1931; Hall, Theorem 14.8, gives a modern statement.

## ii. Key results

- `WeylSystem.IsIrreducible` : the condition that the Hilbert space is nonzero and has no closed
  subspace, other than `0` and itself, that every `W(x)` maps into itself.
- `WeylSystem.isIrreducible_iff_inner_apply_eq_zero` : irreducibility in terms of the matrix
  elements `⟨φ, W(x) ψ⟩`.
- `WeylSystem.IsIrreducible.denseRange_linearCombination` : any nonzero state generates the whole
  Hilbert space, up to limits, under superpositions of Weyl operators.

## iii. Table of contents

- A. Irreducibility
- B. Irreducibility from matrix elements
- C. States generated from one state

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

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Irreducibility

-/

/-- A Weyl system on a Hilbert space is irreducible if the Hilbert space is not zero and the only
closed subspaces that every Weyl operator maps into themselves are the zero subspace and the
whole space. -/
structure IsIrreducible (W : WeylSystem ω (H →L[ℂ] H)) : Prop where
  /-- The Hilbert space contains a nonzero vector. -/
  nontrivial : Nontrivial H
  /-- A closed subspace invariant under all Weyl operators is `0` or the whole space. -/
  eq_bot_or_eq_top : ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ (x : V), ∀ ψ ∈ K, W x ψ ∈ K) → K = ⊥ ∨ K = ⊤

/-- An irreducible Weyl system stays irreducible in other linear coordinates on phase space, if
these reach every phase-space vector. -/
lemma IsIrreducible.comp {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    {ω' : LinearMap.BilinForm ℝ V'} {W : WeylSystem ω (H →L[ℂ] H)} (hW : W.IsIrreducible)
    (f : V' →ₗ[ℝ] V) (hf : ∀ x y, ω (f x) (f y) = ω' x y) (hsurj : Function.Surjective f) :
    (W.comp f hf).IsIrreducible where
  nontrivial := hW.nontrivial
  eq_bot_or_eq_top K hK h := hW.eq_bot_or_eq_top K hK (hsurj.forall.2 h)

/-!

## B. Irreducibility from matrix elements

-/

open scoped InnerProductSpace in
/-- A Weyl system on a nonzero Hilbert space is irreducible exactly when two states `ψ` and `φ`
whose matrix elements `⟨φ, W(x) ψ⟩` vanish for every phase-space vector `x` cannot both be nonzero.

If the Weyl system is irreducible, the states `χ` with `⟨φ, W(x) χ⟩ = 0` for all `x` form a closed
invariant subspace by the Weyl relations. It is `0`, so `ψ = 0`, or the whole space, so `φ = 0`.
Conversely, let `ψ ≠ 0` lie in a closed invariant subspace. Every `φ` orthogonal to this subspace
has `⟨φ, W(x) ψ⟩ = 0` for all `x`, so `φ = 0` and the subspace is the whole space. -/
lemma isIrreducible_iff_inner_apply_eq_zero (W : WeylSystem ω (H →L[ℂ] H)) :
    W.IsIrreducible ↔
      Nontrivial H ∧ ∀ ψ φ : H, (∀ x, ⟪φ, W x ψ⟫_ℂ = 0) → ψ = 0 ∨ φ = 0 := by
  refine ⟨fun h => ⟨h.nontrivial, fun ψ φ hφ => ?_⟩, fun h => ⟨h.1, fun K hK hinv => ?_⟩⟩
  · let K : Submodule ℂ H := ⨅ x, (innerSL ℂ φ ∘L W x).ker
    have hmem (χ : H) : χ ∈ K ↔ ∀ x, ⟪φ, W x χ⟫_ℂ = 0 := by simp [K]
    have hclosed : IsClosed (K : Set H) := by
      simp only [K, Submodule.coe_iInf]
      exact isClosed_iInter fun x => (innerSL ℂ φ ∘L W x).isClosed_ker
    refine (h.eq_bot_or_eq_top K hclosed fun y χ hχ => (hmem _).2 fun x => ?_).imp
      (fun hK => ?_) (fun hK => ?_)
    · rw [← mul_apply_eq_comp, W.apply_mul_apply, smul_apply, inner_smul_right,
        (hmem χ).1 hχ, mul_zero]
    · simpa [hK] using (hmem ψ).2 hφ
    · simpa using (hmem φ).1 (hK ▸ Submodule.mem_top) 0
  · have := hK.completeSpace_coe
    refine or_iff_not_imp_left.2 fun hbot => ?_
    obtain ⟨ψ, hψ, hψ0⟩ := K.ne_bot_iff.1 hbot
    refine K.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun φ hφ => ?_)
    exact (h.2 ψ φ fun x => K.inner_left_of_mem_orthogonal (hinv x ψ hψ) hφ).resolve_left hψ0

/-!

## C. States generated from one state

-/

/-- In an irreducible Weyl system `W` every nonzero state `Ω` generates the Hilbert space. The
superpositions `∑_x c_x W(x) Ω` over phase-space vectors `x`, with finitely many nonzero complex
coefficients `c_x`, are dense. A state orthogonal to all `W(x) Ω` would have only zero matrix
elements with `Ω`, so it is `0`. -/
lemma IsIrreducible.denseRange_linearCombination {W : WeylSystem ω (H →L[ℂ] H)}
    (hW : W.IsIrreducible) {Ω : H} (hΩ : Ω ≠ 0) :
    DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  refine Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun φ hφ => ?_))
  exact (((isIrreducible_iff_inner_apply_eq_zero W).1 hW).2 Ω φ fun x =>
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self x))
      hφ).resolve_left hΩ

end WeylSystem

end QuantumMechanics
