/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsConnected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
/-!

# The loop number of a Feynman graph

## i. Overview

The loop number of a Feynman graph is the number of independent loop momenta, the momenta which
are not fixed by conservation of momentum at the vertices. It is the number of internal edges
plus the number of connected components, minus the number of vertices.

In this module we define the loop number by this formula. For a connected Feynman graph there
is one connected component.

## ii. Key results

- `FeynmanGraph.loopNumber` : the number of loops of a Feynman graph.
- `FeynmanGraph.IsConnected.loopNumber_add_card` : for a connected Feynman graph, the loop
  number plus the number of vertices is the number of internal edges plus one.

## iii. Table of contents

- A. The loop number
- B. The loop number of a connected Feynman graph

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (23), the loop number of a
  connected graph. <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>.
  [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 6, eq. (70), the loop number of a
  graph with several connected components. <https://ar5iv.labs.arxiv.org/html/1002.3458#S6>.
  [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

variable {V E : Type*} [Fintype V] [Fintype E] {G : FeynmanGraph V E}

/-!

## A. The loop number

-/

/-- The loop number of a Feynman graph, the number of internal edges plus the number of
connected components, minus the number of vertices. -/
noncomputable def loopNumber (G : FeynmanGraph V E) : ℕ :=
  Fintype.card E + Nat.card (G.toSimpleGraph Set.univ).ConnectedComponent - Fintype.card V

/-!

## B. The loop number of a connected Feynman graph

-/

/-- For a connected Feynman graph, the loop number plus the number of vertices is the number of
internal edges plus one. -/
lemma IsConnected.loopNumber_add_card (hG : G.IsConnected) :
    G.loopNumber + Fintype.card V = Fintype.card E + 1 := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  have h' : Nat.card (G.toSimpleGraph Set.univ).edgeSet ≤ Fintype.card E := by
    rw [Nat.card_coe_set_eq, edgeSet_toSimpleGraph, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans (Set.ncard_image_le)
  rw [Nat.card_eq_fintype_card] at h
  rw [loopNumber, SimpleGraph.card_connectedComponent_eq_one_iff.mpr hG]
  omega

end FeynmanGraph
