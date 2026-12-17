/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.Basic
/-!

# The light cone in the causal language

## i. Overview

The causal language has only cause and effect as a primitive notion. In this module we define the
future light cone of an event in this language. The idea is that nothing can overtake light. The
event `q` is on the future light cone of `p` if it is in the causal future of `p`, and any two
events causally between `p` and `q` are causally related. If a slower signal could also get from `p`
to `q`, then there would be time for detours in different directions, and events on different
detours need not be related.

We give both the meaning of the definition in any spacetime and its formula. Because there is a
formula, every isomorphism of spacetimes preserves light cones. For Minkowski spacetime the
definition agrees with the usual one, see `SpaceTime.futureLightCone_eq`.

## ii. Key results

- `FirstOrder.Language.causal.futureLightCone` : the future light cone of an event in any spacetime.
- `FirstOrder.Language.causal.realize_futureLightConeFormula` : the formula for the light cone has
  the intended meaning.
- `FirstOrder.Language.causal.map_mem_futureLightCone_iff` : isomorphisms preserve light cones.

## iii. Table of contents

- A. The future light cone
- B. The formula for the future light cone
- C. Isomorphisms preserve light cones

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language.causal

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-!

## A. The future light cone

-/

/-- The future light cone of an event `p`, in terms of the causal order alone. It contains the
events `q` in the causal future of `p` for which any two events causally between `p` and `q` are
causally related. -/
def futureLightCone (p : M) : Set M :=
  {q | q ∈ causalFuture p ∧ ∀ r s, r ∈ causalFuture p ∧ q ∈ causalFuture r →
    s ∈ causalFuture p ∧ q ∈ causalFuture s → s ∈ causalFuture r ∨ r ∈ causalFuture s}

/-- The event `q` is on the future light cone of `p` if and only if it is in the causal future of
`p`, and any two events causally between `p` and `q` are causally related. -/
lemma mem_futureLightCone_iff {p q : M} :
    q ∈ futureLightCone p ↔ q ∈ causalFuture p ∧ ∀ r s, r ∈ causalFuture p ∧ q ∈ causalFuture r →
      s ∈ causalFuture p ∧ q ∈ causalFuture s → s ∈ causalFuture r ∨ r ∈ causalFuture s := Iff.rfl

/-!

## B. The formula for the future light cone

-/

section Formula

variable {α : Type*} {n : ℕ}

/-- The formula stating that the event `j` is on the future light cone of the event `i`. The two
new variables `r` and `s` are the events between them. -/
def futureLightConeFormula (i j : α ⊕ Fin n) : Language.causal.BoundedFormula α n :=
  let i' : α ⊕ Fin (n + 2) := i.map id fun k => k.castSucc.castSucc
  let j' : α ⊕ Fin (n + 2) := j.map id fun k => k.castSucc.castSucc
  let r : α ⊕ Fin (n + 2) := Sum.inr (Fin.last n).castSucc
  let s : α ⊕ Fin (n + 2) := Sum.inr (Fin.last (n + 1))
  causalFutureFormula i j ⊓ ∀' ∀' ((causalFutureFormula i' r ⊓ causalFutureFormula r j') ⟹
    (causalFutureFormula i' s ⊓ causalFutureFormula s j') ⟹
      (causalFutureFormula r s ⊔ causalFutureFormula s r))

/-- The formula for the future light cone has the intended meaning in every spacetime. -/
@[simp]
lemma realize_futureLightConeFormula (i j : α ⊕ Fin n) (v : α → M) (xs : Fin n → M) :
    (futureLightConeFormula i j).Realize v xs ↔
      Sum.elim v xs j ∈ futureLightCone (Sum.elim v xs i) := by
  have hlift (k : α ⊕ Fin n) (r s : M) : Sum.elim v (Fin.snoc (Fin.snoc xs r) s : Fin (n + 2) → M)
      (k.map id fun l => l.castSucc.castSucc) = Sum.elim v xs k := by
    cases k <;> simp
  simp [futureLightConeFormula, mem_futureLightCone_iff, hlift]

end Formula

/-!

## C. Isomorphisms preserve light cones

-/

/-- An isomorphism of spacetimes preserves light cones, because the light cone is given by a
formula of the causal language. -/
@[simp]
lemma map_mem_futureLightCone_iff (g : M ≃[Language.causal] N) {p q : M} :
    g q ∈ futureLightCone (g p) ↔ q ∈ futureLightCone p := by
  simpa [Formula.Realize] using
    realize_map_pair_iff g (futureLightConeFormula (Sum.inl 0) (Sum.inl 1)) p q

end FirstOrder.Language.causal
