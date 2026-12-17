/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ChronologicalFuture
import Mathlib.Tactic.FinCases
/-!

# Null hyperplanes in the causal language

## i. Overview

The wavefront of a plane light wave moves through space at the speed of light. The events on one
wavefront form a null hyperplane in spacetime. Each light ray lies in exactly one null hyperplane.
In this module we define this hyperplane in the causal language, so from cause and effect alone.

Take two events `p` and `q` which are connected by a light signal. The events which light signals
can connect to both of them form the light ray through `p` and `q`. An event `x` is in the null
hyperplane of the light ray if no signal slower than light can travel between `x` and an event of
the ray, in either direction.

The definition is given by a formula, so every isomorphism of spacetimes preserves null hyperplanes.
In Minkowski spacetime the null hyperplane consists of exactly the events `x` for which the vector
from `p` to `x` is orthogonal to the vector from `p` to `q`, see `SpaceTime.mem_nullHyperplane_iff`.
So cause and effect determine when a vector is orthogonal to a light signal.

## ii. Key results

- `FirstOrder.Language.causal.nullHyperplane` : the null hyperplane of the light ray through two
  events, in any spacetime.
- `FirstOrder.Language.causal.realize_nullHyperplaneFormula` : the formula for the null hyperplane
  has the intended meaning in every spacetime.
- `FirstOrder.Language.causal.map_mem_nullHyperplane_iff` : isomorphisms preserve null hyperplanes.

## iii. Table of contents

- A. The null hyperplane of a light ray
- B. Isomorphisms preserve null hyperplanes

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.1, where the null
  hyperplane is called the lightlike hyperplane containing a lightlike vector.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS1>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language.causal

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-!

## A. The null hyperplane of a light ray

-/

/-- The null hyperplane of the light ray through the events `p` and `q`. It consists of exactly the
events `x` such that no signal slower than light can travel between `x` and an event `r` of the
light ray. The events of the light ray are those which light signals can connect to both `p` and
`q`. This is the intended meaning when a light signal connects `p` and `q`, and they are different
events. -/
def nullHyperplane (p q : M) : Set M :=
  {x | ∀ r, (r ∈ futureLightCone p ∨ p ∈ futureLightCone r) →
    (r ∈ futureLightCone q ∨ q ∈ futureLightCone r) →
      x ∉ chronologicalFuture r ∧ r ∉ chronologicalFuture x}

/-- The event `x` is in the null hyperplane of the light ray through `p` and `q` if and only if no
signal slower than light can travel between `x` and an event of the light ray. -/
lemma mem_nullHyperplane_iff {p q x : M} :
    x ∈ nullHyperplane p q ↔ ∀ r, (r ∈ futureLightCone p ∨ p ∈ futureLightCone r) →
      (r ∈ futureLightCone q ∨ q ∈ futureLightCone r) →
        x ∉ chronologicalFuture r ∧ r ∉ chronologicalFuture x := Iff.rfl

/-- The formula stating that the event `k` is in the null hyperplane of the light ray through the
events `i` and `j`. The new variable `r` is an event of the light ray. -/
def nullHyperplaneFormula {α : Type*} {n : ℕ} (i j k : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let i' : α ⊕ Fin (n + 1) := i.map id Fin.castSucc
  let j' : α ⊕ Fin (n + 1) := j.map id Fin.castSucc
  let k' : α ⊕ Fin (n + 1) := k.map id Fin.castSucc
  let r : α ⊕ Fin (n + 1) := Sum.inr (Fin.last n)
  ∀' ((futureLightConeFormula i' r ⊔ futureLightConeFormula r i') ⟹
    (futureLightConeFormula j' r ⊔ futureLightConeFormula r j') ⟹
      (∼(chronologicalFutureFormula r k') ⊓ ∼(chronologicalFutureFormula k' r)))

/-- The formula for the null hyperplane has the intended meaning in every spacetime. -/
@[simp]
lemma realize_nullHyperplaneFormula {α : Type*} {n : ℕ} (i j k : α ⊕ Fin n) (v : α → M)
    (xs : Fin n → M) : (nullHyperplaneFormula i j k).Realize v xs ↔
      Sum.elim v xs k ∈ nullHyperplane (Sum.elim v xs i) (Sum.elim v xs j) := by
  have hlift (l : α ⊕ Fin n) (r : M) : Sum.elim v (Fin.snoc xs r : Fin (n + 1) → M)
      (l.map id Fin.castSucc) = Sum.elim v xs l := by
    cases l <;> simp
  simp [nullHyperplaneFormula, mem_nullHyperplane_iff, hlift]

/-!

## B. Isomorphisms preserve null hyperplanes

-/

/-- An isomorphism of spacetimes preserves null hyperplanes, because the null hyperplane is given by
a formula of the causal language. -/
@[simp]
lemma map_mem_nullHyperplane_iff (g : M ≃[Language.causal] N) {p q x : M} :
    g x ∈ nullHyperplane (g p) (g q) ↔ x ∈ nullHyperplane p q := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, x])
    (nullHyperplaneFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2))
  simpa [Formula.Realize] using h

end FirstOrder.Language.causal
