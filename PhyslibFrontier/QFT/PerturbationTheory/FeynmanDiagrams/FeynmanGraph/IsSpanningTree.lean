/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.LoopNumber
/-!

# Spanning trees of a Feynman graph

## i. Overview

A spanning tree of a Feynman graph is a set of internal edges which joins all the vertices and
contains no closed loop. Cutting the internal edges outside a spanning tree turns the Feynman
graph into a tree graph, so the number of these edges is the loop number. The first Symanzik
polynomial is a sum over the spanning trees.

In this module we define the spanning trees of a Feynman graph. A closed loop of a Feynman
graph can be a single internal edge, or two internal edges joining the same two vertices. The
definition excludes these two cases, and asks that the remaining simple graph is a tree.

## ii. Key results

- `FeynmanGraph.IsSpanningTree` : a set of internal edges is a spanning tree.
- `FeynmanGraph.IsSpanningTree.card_add_one` : a spanning tree has one internal edge fewer than
  the Feynman graph has vertices.
- `FeynmanGraph.IsSpanningTree.card_compl` : the number of internal edges outside a spanning
  tree is the loop number.
- `FeynmanGraph.IsConnected.exists_isSpanningTree` : a connected Feynman graph has a spanning
  tree.

## iii. Table of contents

- A. Spanning trees
- B. The number of internal edges of a spanning tree
- C. Spanning trees and connected Feynman graphs
- D. Spanning trees and the loop number

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, the spanning trees of a graph.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Spanning trees

-/

variable (G) in
/-- A set of internal edges of a Feynman graph is a spanning tree when it joins all the vertices
and contains no closed loop. -/
structure IsSpanningTree (T : Set E) : Prop where
  /-- No internal edge of a spanning tree starts and ends at the same vertex. -/
  not_isDiag_ends : ∀ e ∈ T, ¬ (G.ends e).IsDiag
  /-- No two internal edges of a spanning tree join the same two vertices. -/
  injOn_ends : Set.InjOn G.ends T
  /-- The simple graph formed by a spanning tree is a tree. -/
  isTree : (G.toSimpleGraph T).IsTree

/-- A spanning tree of a Feynman graph contains no self-loop. -/
lemma IsSpanningTree.notMem_of_isDiag {T : Set E} (hT : G.IsSpanningTree T) {e : E}
    (hdiag : (G.ends e).IsDiag) : e ∉ T :=
  fun he => hT.not_isDiag_ends e he hdiag

/-- The simple graph formed by a spanning tree has as many edges as the spanning tree. -/
lemma IsSpanningTree.ncard_edgeSet_toSimpleGraph {T : Set E} (hT : G.IsSpanningTree T) :
    (G.toSimpleGraph T).edgeSet.ncard = T.ncard :=
  G.ncard_edgeSet_toSimpleGraph hT.not_isDiag_ends hT.injOn_ends

/-- A spanning tree of a Feynman graph with finitely many vertices has finitely many internal
edges. -/
lemma IsSpanningTree.finite [Finite V] {T : Set E} (hT : G.IsSpanningTree T) : T.Finite :=
  (Set.toFinite (G.ends '' T)).of_finite_image hT.injOn_ends

/-!

## B. The number of internal edges of a spanning tree

-/

/-- A spanning tree has one internal edge fewer than the Feynman graph has vertices. -/
lemma IsSpanningTree.card_add_one [Fintype V] {T : Finset E} (hT : G.IsSpanningTree T) :
    T.card + 1 = Fintype.card V := by
  have h := hT.isTree.ncard_edgeSet_add_one
  rwa [edgeSet_toSimpleGraph, sdiff_eq_left.mpr, hT.injOn_ends.ncard_image, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at h
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩
  exact hT.not_isDiag_ends e he

/-!

## C. Spanning trees and connected Feynman graphs

-/

/-- A Feynman graph with a spanning tree is connected. -/
lemma IsSpanningTree.isConnected {T : Set E} (hT : G.IsSpanningTree T) : G.IsConnected :=
  .of_toSimpleGraph_connected hT.isTree.connected

/-- A set of internal edges joining all vertices is a spanning tree if it has one fewer
edge than the number of vertices. -/
lemma IsSpanningTree.of_connected_of_ncard_add_one [Finite V] [Finite E] {T : Set E}
    (hconn : (G.toSimpleGraph T).Connected) (hT_card : T.ncard + 1 = Nat.card V) :
    G.IsSpanningTree T := by
  have hlow := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at hlow
  have hmid : (G.toSimpleGraph T).edgeSet.ncard ≤
      (G.ends '' T).ncard := by
    rw [edgeSet_toSimpleGraph]
    exact Set.ncard_le_ncard Set.sdiff_subset
  have htop : (G.ends '' T).ncard ≤ T.ncard := Set.ncard_image_le
  have hedge_eq : (G.toSimpleGraph T).edgeSet.ncard = T.ncard := by omega
  have himg_eq : (G.ends '' T).ncard = T.ncard := by omega
  have hsdiff_eq : (G.ends '' T \ Sym2.diagSet) =
      G.ends '' T := by
    refine Set.eq_of_subset_of_ncard_le Set.sdiff_subset ?_ (Set.toFinite _)
    rw [← edgeSet_toSimpleGraph, hedge_eq, himg_eq]
  have hnot_diag : ∀ e' ∈ T, ¬ (G.ends e').IsDiag := by
    intro e' he' hd
    have hmem : G.ends e' ∈ G.ends '' T \ Sym2.diagSet := by
      rw [hsdiff_eq]
      exact ⟨e', he', rfl⟩
    exact hmem.2 hd
  have hinj : Set.InjOn G.ends T :=
    Set.injOn_of_ncard_image_eq himg_eq (Set.toFinite T)
  have htree : (G.toSimpleGraph T).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hconn, by rw [Nat.card_coe_set_eq, hedge_eq, hT_card]⟩
  exact ⟨hnot_diag, hinj, htree⟩

/-- A connected Feynman graph has a spanning tree. -/
lemma IsConnected.exists_isSpanningTree (hG : G.IsConnected) : ∃ T, G.IsSpanningTree T := by
  obtain ⟨H, hle, hH⟩ := hG.exists_isTree_le
  have hmem (a : H.edgeSet) : ∃ e, G.ends e = a := by
    have ha := SimpleGraph.edgeSet_subset_edgeSet.mpr hle a.2
    rw [edgeSet_toSimpleGraph] at ha
    obtain ⟨e, -, he⟩ := ha.1
    exact ⟨e, he⟩
  choose f hf using hmem
  have hT : G.ends '' Set.range f = H.edgeSet := by
    ext a
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hf]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hf a ▸ H.not_isDiag_of_mem_edgeSet a.2
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hf, hf] at hab
    rw [Subtype.ext hab]
  · rwa [G.toSimpleGraph_eq_of_image_ends_eq hT]

/-!

## D. Spanning trees and the loop number

-/

/-- The number of internal edges outside a spanning tree is the loop number of the Feynman
graph. -/
lemma IsSpanningTree.card_compl [Fintype V] [Fintype E] [DecidableEq E] {T : Finset E}
    (hT : G.IsSpanningTree T) : Tᶜ.card = G.loopNumber := by
  have h := hT.isConnected.loopNumber_add_card
  have h' := hT.card_add_one
  rw [Finset.card_compl]
  omega

/-- Every spanning tree of a tree-level Feynman graph contains all internal edges. -/
lemma IsSpanningTree.eq_univ_of_loopNumber_eq_zero [Fintype V] [Fintype E] [DecidableEq E]
    {T : Finset E} (hT : G.IsSpanningTree T) (hL : G.loopNumber = 0) :
    T = Finset.univ := by
  rw [← compl_compl T, Finset.card_eq_zero.mp (hT.card_compl.trans hL), Finset.compl_empty]

/-- Every spanning tree of a one-loop Feynman graph omits a single internal edge. -/
lemma IsSpanningTree.exists_compl_eq_singleton_of_loopNumber_eq_one [Fintype V] [Fintype E]
    [DecidableEq E] {T : Finset E} (hT : G.IsSpanningTree T) (hL : G.loopNumber = 1) :
    ∃ e : E, Tᶜ = {e} :=
  Finset.card_eq_one.mp (hT.card_compl.trans hL)

end FeynmanGraph
