/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTree
/-!

# Spanning 2-forests of a Feynman graph

## i. Overview

A spanning 2-forest of a Feynman graph is a set of internal edges which contains no closed loop
and splits the vertices into exactly two connected pieces. Each piece is a tree, which may be a
single vertex. The second Symanzik polynomial is a sum over the spanning 2-forests. Each term
carries the square of the external momentum flowing from one piece into the other.

In this module we define the spanning 2-forests of a Feynman graph and relate them to spanning
trees. A spanning 2-forest has two internal edges fewer than the Feynman graph has vertices.
For a connected Feynman graph, the number of internal edges outside a spanning 2-forest is
therefore the loop number plus one. Removing an internal edge from a spanning tree leaves a
spanning 2-forest. Conversely, adding an internal edge joining the two pieces of a spanning
2-forest gives a spanning tree. In a connected Feynman graph such an internal edge always
exists.

## ii. Key results

- `FeynmanGraph.IsSpanningTwoForest` : a set of internal edges is a spanning 2-forest.
- `FeynmanGraph.IsSpanningTwoForest.card_add_two` : a spanning 2-forest has two internal edges
  fewer than the Feynman graph has vertices.
- `FeynmanGraph.IsSpanningTwoForest.card_compl` : in a connected Feynman graph, the number of
  internal edges outside a spanning 2-forest is the loop number plus one.
- `FeynmanGraph.IsSpanningTree.isSpanningTwoForest_diff_singleton` : removing an internal edge
  from a spanning tree leaves a spanning 2-forest.
- `FeynmanGraph.IsSpanningTwoForest.isSpanningTree_insert` : adding an internal edge joining the
  two pieces of a spanning 2-forest gives a spanning tree.
- `FeynmanGraph.IsSpanningTwoForest.exists_isSpanningTree_insert` : in a connected Feynman graph,
  every spanning 2-forest is a spanning tree with one internal edge removed.
- `FeynmanGraph.IsConnected.exists_isSpanningTwoForest` : a connected Feynman graph with at
  least two vertices has a spanning 2-forest.

## iii. Table of contents

- A. Spanning 2-forests
- B. The number of internal edges of a spanning 2-forest
- C. Spanning 2-forests from spanning trees
- D. Spanning trees from spanning 2-forests

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, spanning 2-forests and eq. (27),
  the second Symanzik polynomial as a sum over spanning 2-forests.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Spanning 2-forests

-/

variable (G) in
/-- A set of internal edges of a Feynman graph is a spanning 2-forest when it contains no closed
loop and splits the vertices into exactly two connected pieces. -/
structure IsSpanningTwoForest (F : Set E) : Prop where
  /-- No internal edge of a spanning 2-forest starts and ends at the same vertex. -/
  not_isDiag_ends : ∀ e ∈ F, ¬ (G.ends e).IsDiag
  /-- No two internal edges of a spanning 2-forest join the same two vertices. -/
  injOn_ends : Set.InjOn G.ends F
  /-- The simple graph formed by a spanning 2-forest has no closed loop. -/
  isAcyclic : (G.toSimpleGraph F).IsAcyclic
  /-- The simple graph formed by a spanning 2-forest has two connected components. -/
  card_connectedComponent : Nat.card (G.toSimpleGraph F).ConnectedComponent = 2

/-- A spanning 2-forest of a Feynman graph contains no self-loop. -/
lemma IsSpanningTwoForest.notMem_of_isDiag {F : Set E} (hF : G.IsSpanningTwoForest F) {e : E}
    (hdiag : (G.ends e).IsDiag) : e ∉ F :=
  fun he => hF.not_isDiag_ends e he hdiag

/-- The simple graph formed by a spanning 2-forest has as many edges as the spanning
2-forest. -/
lemma IsSpanningTwoForest.ncard_edgeSet_toSimpleGraph {F : Set E}
    (hF : G.IsSpanningTwoForest F) : (G.toSimpleGraph F).edgeSet.ncard = F.ncard :=
  G.ncard_edgeSet_toSimpleGraph hF.not_isDiag_ends hF.injOn_ends

/-- A spanning 2-forest of a Feynman graph with finitely many vertices has finitely many internal
edges. -/
lemma IsSpanningTwoForest.finite [Finite V] {F : Set E} (hF : G.IsSpanningTwoForest F) :
    F.Finite :=
  (Set.toFinite (G.ends '' F)).of_finite_image hF.injOn_ends

/-- In a spanning 2-forest, any two vertices that are both unreachable from a third vertex lie in
the same connected piece and are therefore reachable from each other. -/
lemma IsSpanningTwoForest.reachable_toSimpleGraph_of_not_reachable {F : Set E}
    (hF : G.IsSpanningTwoForest F) {u v w : V}
    (hu : ¬ (G.toSimpleGraph F).Reachable u v) (hw : ¬ (G.toSimpleGraph F).Reachable w v) :
    (G.toSimpleGraph F).Reachable u w := by
  classical
  have hfin : Finite (G.toSimpleGraph F).ConnectedComponent :=
    Nat.finite_of_card_ne_zero (by rw [hF.card_connectedComponent]; omega)
  let : Fintype (G.toSimpleGraph F).ConnectedComponent := Fintype.ofFinite _
  have hcard : Fintype.card (G.toSimpleGraph F).ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card, hF.card_connectedComponent]
  set cu := (G.toSimpleGraph F).connectedComponentMk u
  set cv := (G.toSimpleGraph F).connectedComponentMk v
  set cw := (G.toSimpleGraph F).connectedComponentMk w
  have huv : cu ≠ cv := fun h => hu (SimpleGraph.ConnectedComponent.exact h)
  have hwv : cw ≠ cv := fun h => hw (SimpleGraph.ConnectedComponent.exact h)
  by_contra huw
  have huw' : cu ≠ cw := fun h => huw (SimpleGraph.ConnectedComponent.exact h)
  have hle : ({cu, cv, cw} : Finset (G.toSimpleGraph F).ConnectedComponent).card ≤
      Fintype.card (G.toSimpleGraph F).ConnectedComponent := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [huv, huw']),
    Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton, hcard] at hle
  omega

/-!

## B. The number of internal edges of a spanning 2-forest

-/

/-- A spanning 2-forest has two internal edges fewer than the Feynman graph has vertices. -/
lemma IsSpanningTwoForest.ncard_add_two [Finite V] {F : Set E} (hF : G.IsSpanningTwoForest F) :
    F.ncard + 2 = Nat.card V := by
  have h := hF.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  rwa [hF.ncard_edgeSet_toSimpleGraph, hF.card_connectedComponent] at h

/-- A set of internal edges forms a spanning 2-forest if it gives exactly two connected
components on the full vertex set and contains two fewer edges than there are vertices. -/
lemma IsSpanningTwoForest.of_card_connectedComponent_of_ncard_add_two [Finite V] [Finite E]
    {T : Set E} (hcc : Nat.card (G.toSimpleGraph T).ConnectedComponent = 2)
    (hcard : T.ncard + 2 = Nat.card V) : G.IsSpanningTwoForest T := by
  obtain ⟨F, hle, hacyc, hreach⟩ := (G.toSimpleGraph T).exists_isAcyclic_reachable_eq_le
  have hcomp : Nat.card F.ConnectedComponent = 2 :=
    (congrArg (fun r => Nat.card (Quot r)) hreach).trans hcc
  have hsum := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hsub := SimpleGraph.edgeSet_subset_edgeSet.mpr hle
  have hlow := Set.ncard_le_ncard hsub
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
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  exact ⟨hnot_diag, hinj, SimpleGraph.edgeSet_injective heq ▸ hacyc, hcc⟩

/-- A Feynman graph that admits a spanning 2-forest has at least two vertices. -/
lemma IsSpanningTwoForest.nontrivial [Finite V] {F : Set E} (hF : G.IsSpanningTwoForest F) :
    Nontrivial V :=
  Finite.one_lt_card_iff_nontrivial.mp (by have := hF.ncard_add_two; omega)

/-- A spanning 2-forest, as a finite set of internal edges, has two internal edges fewer than
the Feynman graph has vertices. -/
lemma IsSpanningTwoForest.card_add_two [Fintype V] {F : Finset E}
    (hF : G.IsSpanningTwoForest F) : F.card + 2 = Fintype.card V := by
  rw [← Set.ncard_coe_finset, ← Nat.card_eq_fintype_card]
  exact hF.ncard_add_two

/-- In a connected Feynman graph, the number of internal edges outside a spanning 2-forest is
the loop number plus one. -/
lemma IsSpanningTwoForest.card_compl [Fintype V] [Fintype E] [DecidableEq E] {F : Finset E}
    (hG : G.IsConnected) (hF : G.IsSpanningTwoForest F) : Fᶜ.card = G.loopNumber + 1 := by
  have h := hG.loopNumber_add_card
  have h' := hF.card_add_two
  rw [Finset.card_compl]
  omega

/-!

## C. Spanning 2-forests from spanning trees

-/

/-- Removing an internal edge from a spanning tree leaves a spanning 2-forest. -/
lemma IsSpanningTree.isSpanningTwoForest_diff_singleton [Finite V] {T : Set E}
    (hT : G.IsSpanningTree T) {e : E} (he : e ∈ T) : G.IsSpanningTwoForest (T \ {e}) := by
  have hdiag : ∀ f ∈ T \ {e}, ¬ (G.ends f).IsDiag := fun f hf => hT.not_isDiag_ends f hf.1
  have hinj : Set.InjOn G.ends (T \ {e}) := hT.injOn_ends.mono Set.sdiff_subset
  have hacyc : (G.toSimpleGraph (T \ {e})).IsAcyclic :=
    hT.isTree.isAcyclic.anti (G.toSimpleGraph_mono Set.sdiff_subset)
  refine ⟨hdiag, hinj, hacyc, ?_⟩
  have h1 := hacyc.ncard_edgeSet_add_card_connectedComponent
  have h2 := hT.isTree.ncard_edgeSet_add_one
  have h3 := Set.ncard_sdiff_singleton_add_one he hT.finite
  rw [G.ncard_edgeSet_toSimpleGraph hdiag hinj] at h1
  rw [hT.ncard_edgeSet_toSimpleGraph] at h2
  omega

/-- A connected Feynman graph with at least two vertices has a spanning 2-forest. -/
lemma IsConnected.exists_isSpanningTwoForest [Finite V] [Nontrivial V] (hG : G.IsConnected) :
    ∃ F, G.IsSpanningTwoForest F := by
  obtain ⟨T, hT⟩ := hG.exists_isSpanningTree
  have h := hT.isTree.ncard_edgeSet_add_one
  have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [hT.ncard_edgeSet_toSimpleGraph] at h
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by omega)
  exact ⟨T \ {e}, hT.isSpanningTwoForest_diff_singleton he⟩

/-!

## D. Spanning trees from spanning 2-forests

-/

/-- Adding to a spanning 2-forest an internal edge which joins its two pieces gives a spanning
tree. -/
lemma IsSpanningTwoForest.isSpanningTree_insert [Finite V] {F : Set E}
    (hF : G.IsSpanningTwoForest F) {e : E} {u v : V} (he : G.ends e = s(u, v))
    (huv : ¬ (G.toSimpleGraph F).Reachable u v) : G.IsSpanningTree (insert e F) := by
  have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
  have himage : G.ends e ∉ G.ends '' F := fun h =>
    huv (SimpleGraph.Adj.reachable ((G.toSimpleGraph_adj _).mpr ⟨he ▸ h, hne⟩))
  have heF : e ∉ F := fun h => himage ⟨e, h, rfl⟩
  have hdiag : ∀ f ∈ insert e F, ¬ (G.ends f).IsDiag := by
    rintro f (rfl | hf)
    · rw [he, Sym2.mk_isDiag_iff]
      exact hne
    · exact hF.not_isDiag_ends f hf
  have hinj : Set.InjOn G.ends (insert e F) :=
    (Set.injOn_insert heF).mpr ⟨hF.injOn_ends, himage⟩
  refine ⟨hdiag, hinj, ?_⟩
  have hacyc : (G.toSimpleGraph (insert e F)).IsAcyclic := by
    rw [G.toSimpleGraph_insert F he]
    exact hF.isAcyclic.sup_edge_of_not_reachable huv
  refine SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hacyc, ?_⟩
  rw [G.ncard_edgeSet_toSimpleGraph hdiag hinj, Set.ncard_insert_of_notMem heF hF.finite,
    ← hF.ncard_add_two]

/-- In a connected Feynman graph, some internal edge joins the two pieces of a spanning
2-forest. -/
lemma IsSpanningTwoForest.exists_ends_eq_and_not_reachable {F : Set E} (hG : G.IsConnected)
    (hF : G.IsSpanningTwoForest F) :
    ∃ e u v, G.ends e = s(u, v) ∧ ¬ (G.toSimpleGraph F).Reachable u v := by
  have : Finite (G.toSimpleGraph F).ConnectedComponent :=
    Nat.finite_of_card_ne_zero (by rw [hF.card_connectedComponent]; omega)
  have : Nontrivial (G.toSimpleGraph F).ConnectedComponent :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hF.card_connectedComponent]; omega)
  obtain ⟨c, c', hcc'⟩ := exists_pair_ne (G.toSimpleGraph F).ConnectedComponent
  obtain ⟨u, rfl⟩ := c.exists_rep
  obtain ⟨w, rfl⟩ := c'.exists_rep
  obtain ⟨p⟩ := hG.preconnected u w
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart
    ((G.toSimpleGraph F).connectedComponentMk u).supp rfl (fun h => hcc' h.symm)
  obtain ⟨⟨e, -, he⟩, -⟩ := (G.toSimpleGraph_adj _).mp d.adj
  refine ⟨e, d.fst, d.snd, he, fun h => hd' ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hd ⊢
  rw [← hd]
  exact (SimpleGraph.ConnectedComponent.sound h).symm

/-- In a connected Feynman graph, every spanning 2-forest becomes a spanning tree when a suitable
internal edge outside it is added. -/
lemma IsSpanningTwoForest.exists_isSpanningTree_insert [Finite V] {F : Set E}
    (hG : G.IsConnected) (hF : G.IsSpanningTwoForest F) :
    ∃ e ∉ F, G.IsSpanningTree (insert e F) := by
  obtain ⟨e, u, v, he, huv⟩ := hF.exists_ends_eq_and_not_reachable hG
  refine ⟨e, fun heF => huv ?_, hF.isSpanningTree_insert he huv⟩
  refine SimpleGraph.Adj.reachable ((G.toSimpleGraph_adj _).mpr ⟨⟨e, heF, he⟩, ?_⟩)
  rintro rfl
  exact huv (SimpleGraph.Reachable.refl u)

end FeynmanGraph
