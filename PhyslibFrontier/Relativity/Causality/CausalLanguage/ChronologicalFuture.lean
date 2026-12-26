/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.FutureLightCone
/-!

# The chronological future in the causal language

## i. Overview

The chronological future of an event contains the events which it can reach by a signal slower than
light. An observer with mass can travel to exactly these events. In this module we define it in the
causal language, as the causal future without the light cone. We give both the meaning of the
definition in any spacetime and its formula, so every isomorphism of spacetimes preserves
chronological futures. For Minkowski spacetime the definition agrees with the usual one, see
`SpaceTime.chronologicalFuture_eq`.

## ii. Key results

- `FirstOrder.Language.causal.chronologicalFuture` : the chronological future of an event in any
  spacetime.
- `FirstOrder.Language.causal.realize_chronologicalFutureFormula` : its formula has the intended
  meaning.
- `FirstOrder.Language.causal.map_mem_chronologicalFuture_iff` : isomorphisms preserve chronological
  futures.

## iii. Table of contents

- A. The chronological future
- B. Isomorphisms preserve chronological futures

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language.causal

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-!

## A. The chronological future

-/

/-- The chronological future of an event `p`, the set of events which a signal slower than light
can reach from `p`. It is the causal future without the light cone. -/
def chronologicalFuture (p : M) : Set M := causalFuture p \ futureLightCone p

/-- The event `q` is in the chronological future of `p` if and only if it is in the causal future
of `p` but not on the future light cone of `p`. -/
lemma mem_chronologicalFuture_iff {p q : M} :
    q ∈ chronologicalFuture p ↔ q ∈ causalFuture p ∧ q ∉ futureLightCone p := Iff.rfl

/-- The formula stating that the event `j` is in the chronological future of the event `i`. -/
def chronologicalFutureFormula {α : Type*} {n : ℕ} (i j : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  causalFutureFormula i j ⊓ ∼(futureLightConeFormula i j)

/-- The formula for the chronological future has the intended meaning in every spacetime. -/
@[simp]
lemma realize_chronologicalFutureFormula {α : Type*} {n : ℕ} (i j : α ⊕ Fin n) (v : α → M)
    (xs : Fin n → M) : (chronologicalFutureFormula i j).Realize v xs ↔
      Sum.elim v xs j ∈ chronologicalFuture (Sum.elim v xs i) := by
  simp [chronologicalFutureFormula, mem_chronologicalFuture_iff]

/-!

## B. Isomorphisms preserve chronological futures

-/

/-- An isomorphism of spacetimes preserves chronological futures, because the chronological future
is given by a formula of the causal language. -/
@[simp]
lemma map_mem_chronologicalFuture_iff (g : M ≃[Language.causal] N) {p q : M} :
    g q ∈ chronologicalFuture (g p) ↔ q ∈ chronologicalFuture p := by
  simpa [Formula.Realize] using
    realize_map_pair_iff g (chronologicalFutureFormula (Sum.inl 0) (Sum.inl 1)) p q

end FirstOrder.Language.causal
