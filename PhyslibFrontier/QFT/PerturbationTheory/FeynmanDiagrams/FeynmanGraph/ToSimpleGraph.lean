/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Set.Card
/-!

# The simple graph formed by internal edges of a Feynman graph

## i. Overview

Whether a Feynman graph is connected depends only on which pairs of distinct vertices are joined
by an internal edge. It does not depend on how many internal edges join them.

In this module we define the simple graph formed by a set of internal edges of a Feynman graph.
Two distinct vertices are adjacent in it when an internal edge of the set joins them. Connected
Feynman graphs, the loop number and spanning trees are defined through it.

The simple graph does not record an internal edge which starts and ends at the same vertex, nor
how many internal edges join two vertices. Such internal edges form closed loops of the Feynman
graph which the simple graph does not see. The definition of a spanning tree therefore excludes
them separately.

## ii. Key results

- `FeynmanGraph.toSimpleGraph` : the simple graph formed by a set of internal edges.
- `FeynmanGraph.edgeSet_toSimpleGraph` : its edges are the pairs of distinct vertices joined by
  an internal edge of the set.
- `FeynmanGraph.toSimpleGraph_mono` : a larger set of internal edges forms a larger simple
  graph.
- `FeynmanGraph.toSimpleGraph_insert` : adding an internal edge adds the edge between its two
  vertices.

## iii. Table of contents

- A. The simple graph formed by a set of internal edges
- B. The edges of the simple graph

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, the sub-graphs of a graph.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

variable {V E : Type*} (G : FeynmanGraph V E)

/-!

## A. The simple graph formed by a set of internal edges

-/

/-- The simple graph formed by a set of internal edges of a Feynman graph. Two distinct vertices
are adjacent in it when an internal edge of the set joins them. -/
def toSimpleGraph (T : Set E) : SimpleGraph V := SimpleGraph.fromEdgeSet (G.ends '' T)

/-!

## B. The edges of the simple graph

-/

/-- The edges of the simple graph formed by a set of internal edges are the pairs of distinct
vertices joined by an internal edge of the set. -/
lemma edgeSet_toSimpleGraph (T : Set E) :
    (G.toSimpleGraph T).edgeSet = G.ends '' T \ Sym2.diagSet :=
  SimpleGraph.edgeSet_fromEdgeSet _

/-- Two vertices are adjacent in the simple graph formed by a set of internal edges exactly when
they are distinct and an internal edge of the set joins them. -/
lemma toSimpleGraph_adj (T : Set E) {u v : V} :
    (G.toSimpleGraph T).Adj u v ↔ s(u, v) ∈ G.ends '' T ∧ u ≠ v :=
  SimpleGraph.fromEdgeSet_adj _

/-- A set of internal edges forms a given simple graph when the pairs of vertices joined by
these internal edges are exactly the edges of the simple graph. -/
lemma toSimpleGraph_eq_of_image_ends_eq {T : Set E} {H : SimpleGraph V}
    (h : G.ends '' T = H.edgeSet) : G.toSimpleGraph T = H := by
  rw [toSimpleGraph, h, SimpleGraph.fromEdgeSet_edgeSet]

/-- A larger set of internal edges forms a larger simple graph. -/
lemma toSimpleGraph_mono {S T : Set E} (h : S ⊆ T) : G.toSimpleGraph S ≤ G.toSimpleGraph T :=
  SimpleGraph.fromEdgeSet_mono (Set.image_mono h)

/-- Adding an internal edge joining two vertices to a set of internal edges adds the edge
between these two vertices to the simple graph. -/
lemma toSimpleGraph_insert (T : Set E) {e : E} {u v : V} (he : G.ends e = s(u, v)) :
    G.toSimpleGraph (insert e T) = G.toSimpleGraph T ⊔ SimpleGraph.edge u v := by
  rw [toSimpleGraph, toSimpleGraph, Set.image_insert_eq, he, Set.insert_eq,
    SimpleGraph.fromEdgeSet_union, sup_comm, SimpleGraph.edge]

/-- When a set of internal edges contains no self-loops and no parallel edges, the simple graph
it forms has as many edges as the set. -/
lemma ncard_edgeSet_toSimpleGraph {T : Set E} (hdiag : ∀ e ∈ T, ¬ (G.ends e).IsDiag)
    (hinj : Set.InjOn G.ends T) :
    (G.toSimpleGraph T).edgeSet.ncard = T.ncard := by
  rw [edgeSet_toSimpleGraph, sdiff_eq_left.mpr, hinj.ncard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩
  exact hdiag e he

end FeynmanGraph
