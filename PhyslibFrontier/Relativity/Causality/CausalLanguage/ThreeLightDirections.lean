/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
/-!

# Counting light directions in the causal language

## i. Overview

Can a single flash reach three receivers so that none of the reception events can influence
another? In Minkowski spacetime this requires three different directions of propagation.
There are only two in one spatial dimension. In two or more spatial dimensions we can place
three receivers at equal distances from the source in three different directions.

We express the availability of three directions at every event by a first-order sentence.
It uses only the causal order, with no coordinates or reference to dimension. Among Minkowski
spacetimes with positive spatial dimension it detects exactly the dimension threshold in the
Alexandrov-Zeeman theorem.

## ii. Key results

- `FirstOrder.Language.causal.threeLightDirections` : a sentence asking for three pairwise
  causally unrelated events on each future light cone.
- `FirstOrder.Language.causal.spaceTime_realize_threeLightDirections_iff` : for positive spatial
  dimension the sentence holds in Minkowski spacetime exactly from two spatial dimensions on.

## iii. Table of contents

- A. A sentence about three light signals
- B. The spatial dimension of Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Lorentz.Vector SpaceTime

namespace causal

/-!

## A. A sentence about three light signals

-/

/-- Every flash can reach three pairwise causally unrelated reception events.
This sentence tests whether space allows more than the two directions along a line. -/
def threeLightDirections : Language.causal.Sentence :=
  let unrelated (i j : Fin 4) :=
    ∼(causalFutureFormula (α := Empty) (.inr i) (.inr j) ⊔ causalFutureFormula (.inr j) (.inr i))
  ∀' ∃' ∃' ∃' (futureLightConeFormula (.inr 0) (.inr 1) ⊓
    futureLightConeFormula (.inr 0) (.inr 2) ⊓ futureLightConeFormula (.inr 0) (.inr 3) ⊓
    unrelated 1 2 ⊓ unrelated 1 3 ⊓ unrelated 2 3)

/-- The three directions sentence requires three mutually incomparable events on every
future light cone. -/
lemma realize_threeLightDirections_iff {M : Type*} [Language.causal.Structure M] :
    M ⊨ threeLightDirections ↔ ∀ p : M, ∃ x y z : M,
      x ∈ futureLightCone p ∧ y ∈ futureLightCone p ∧ z ∈ futureLightCone p ∧
      ¬ (y ∈ causalFuture x ∨ x ∈ causalFuture y) ∧
      ¬ (z ∈ causalFuture x ∨ x ∈ causalFuture z) ∧
      ¬ (z ∈ causalFuture y ∨ y ∈ causalFuture z) := by
  simp [threeLightDirections, Sentence.Realize, Formula.Realize, Fin.snoc, and_assoc]

/-!

## B. The spatial dimension of Minkowski spacetime

-/

variable {d : ℕ}

lemma spaceTime_realize_threeLightDirections_iff_exists_not_causallyRelated :
    SpaceTime (d + 1) ⊨ threeLightDirections ↔ ∀ p : SpaceTime (d + 1),
      ∃ x y z : SpaceTime (d + 1), x ∈ futureLightConeBoundary p ∧
        y ∈ futureLightConeBoundary p ∧ z ∈ futureLightConeBoundary p ∧
        ¬ causallyRelated x y ∧ ¬ causallyRelated x z ∧ ¬ causallyRelated y z := by
  simp only [realize_threeLightDirections_iff, futureLightCone_eq, mem_causalFuture_iff,
    causallyRelated_iff]

/-- In one spatial dimension not every future light cone contains three pairwise spacelike
separated events. -/
lemma not_spaceTime_one_realize_threeLightDirections : ¬ SpaceTime 1 ⊨ threeLightDirections := by
  intro h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
    (spaceTime_realize_threeLightDirections_iff_exists_not_causallyRelated (d := 0)).mp h 0
  exact (causallyRelated_or_of_mem_futureLightConeBoundary hx hy hz).elim hxy
    (Or.rec hxz hyz)

/-- In at least two spatial dimensions every future light cone contains three pairwise
spacelike separated events. -/
lemma spaceTime_realize_threeLightDirections (d : ℕ) :
    SpaceTime (d + 2) ⊨ threeLightDirections :=
  spaceTime_realize_threeLightDirections_iff_exists_not_causallyRelated.mpr
    exists_mem_futureLightConeBoundary_not_causallyRelated

/-- Among Minkowski spacetimes with positive spatial dimension every flash admits three
pairwise spacelike separated receptions exactly from two spatial dimensions on. -/
lemma spaceTime_realize_threeLightDirections_iff :
    SpaceTime (d + 1) ⊨ threeLightDirections ↔ 2 ≤ d + 1 := by
  cases d with
  | zero => exact iff_of_false not_spaceTime_one_realize_threeLightDirections (by decide)
  | succ d => exact iff_of_true (spaceTime_realize_threeLightDirections d) (by omega)

end causal

end FirstOrder.Language
