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

In this module we define the loop number by this formula. For any Feynman graph, the loop
number plus the number of vertices equals the number of internal edges plus the number of
connected components. For a connected Feynman graph there is one connected component.

## ii. Key results

- `FeynmanGraph.loopNumber` : the number of loops of a Feynman graph.
- `FeynmanGraph.loopNumber_add_card` : the loop number plus the number of vertices is the number
  of internal edges plus the number of connected components.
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

/-- The loop number of a Feynman graph plus the number of vertices equals the number of internal
edges plus the number of connected components. -/
lemma loopNumber_add_card :
    G.loopNumber + Fintype.card V =
      Fintype.card E + Nat.card (G.toSimpleGraph Set.univ).ConnectedComponent := by
  obtain ⟨F, hle, hacyc, hreach⟩ := (G.toSimpleGraph Set.univ).exists_isAcyclic_reachable_eq_le
  have hcc : Nat.card F.ConnectedComponent =
      Nat.card (G.toSimpleGraph Set.univ).ConnectedComponent :=
    congrArg (fun r => Nat.card (Quot r)) hreach
  have hedge : F.edgeSet.ncard ≤ Fintype.card E := by
    have hsub : F.edgeSet ⊆ (G.toSimpleGraph Set.univ).edgeSet :=
      SimpleGraph.edgeSet_subset_edgeSet.mpr hle
    have hcard : (G.toSimpleGraph Set.univ).edgeSet.ncard ≤ Fintype.card E := by
      rw [edgeSet_toSimpleGraph, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact (Set.ncard_le_ncard Set.sdiff_subset).trans Set.ncard_image_le
    exact (Set.ncard_le_ncard hsub).trans hcard
  have hsum := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [hcc, Nat.card_eq_fintype_card (α := V)] at hsum
  rw [loopNumber]
  omega

/-!

## B. The loop number of a connected Feynman graph

-/

/-- For a connected Feynman graph, the loop number plus the number of vertices is the number of
internal edges plus one. -/
lemma IsConnected.loopNumber_add_card (hG : G.IsConnected) :
    G.loopNumber + Fintype.card V = Fintype.card E + 1 := by
  rw [FeynmanGraph.loopNumber_add_card, SimpleGraph.card_connectedComponent_eq_one_iff.mpr hG]

end FeynmanGraph
