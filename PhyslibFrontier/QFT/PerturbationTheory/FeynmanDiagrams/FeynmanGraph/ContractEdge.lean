/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.DeleteEdge
/-!

# Contracting an internal edge of a Feynman graph

## i. Overview

Contracting a propagator of a Feynman diagram removes that internal edge and merges its two
endpoints into a single vertex. Every other internal edge keeps its endpoints up to this
identification.

In this module we define the Feynman graph obtained by contracting an internal edge. For an
internal edge that is not a self-loop, the spanning trees of the contracted graph correspond to
the spanning trees of the original graph that contain that edge. Combining edge contraction with
edge deletion gives the deletion-contraction recurrence for the first Symanzik polynomial.

## ii. Key results

- `FeynmanGraph.contractEdgeRel` : the vertex identification relation for contracting an internal
  edge.
- `FeynmanGraph.contractEdge` : the Feynman graph obtained by contracting an internal edge.
- `FeynmanGraph.natCard_quot_contractEdgeRel_add_one` : contracting a non-self-loop edge reduces
  the number of vertices by one.
- `FeynmanGraph.isSpanningTwoForest_contractEdge_iff` : the spanning 2-forest correspondence
  for a non-self-loop edge.
- `FeynmanGraph.isSpanningTree_contractEdge_iff` : for a non-self-loop edge, a set of remaining
  internal edges is a spanning tree after contraction exactly when adding that edge gives a
  spanning tree of the original Feynman graph.
- `FeynmanGraph.firstSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge` : for
  a non-self-loop edge, the first Symanzik polynomial is the first Symanzik polynomial of the
  contracted graph plus the Feynman parameter of that edge times the first Symanzik polynomial
  of the graph with that edge deleted.

## iii. Table of contents

- A. Contracting an internal edge
- B. Vertices and connectivity after contraction
- C. Spanning trees after contraction
- D. Spanning 2-forests after contraction
- E. The deletion-contraction recurrence

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, contraction of an internal edge and
  the deletion-contraction recurrence for the first Symanzik polynomial.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S6>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Contracting an internal edge

-/

variable (G) in
/-- Two vertices are identified when contracting an internal edge if they are equal or are the
two endpoints of that edge. -/
def contractEdgeRel (e : E) (x y : V) : Prop := x = y ∨ s(x, y) = G.ends e

variable (G) in
/-- The Feynman graph obtained by contracting an internal edge, identifying its two endpoints
and removing the edge. -/
def contractEdge (e : E) :
    FeynmanGraph (Quot (G.contractEdgeRel e)) {e' : E // e' ≠ e} where
  ends e' := Sym2.map (Quot.mk (G.contractEdgeRel e)) (G.ends e'.1)

/-- The endpoints of a remaining internal edge after contraction are the images of its original
endpoints under the vertex identification. -/
@[simp]
lemma contractEdge_ends (e : E) (e' : {e' : E // e' ≠ e}) :
    (G.contractEdge e).ends e' = Sym2.map (Quot.mk (G.contractEdgeRel e)) (G.ends e'.1) := rfl

/-!

## B. Vertices and connectivity after contraction

-/

/-- Two vertices represent the same vertex after contracting an internal edge exactly when they
are equal or are the two endpoints of that edge. -/
lemma quot_mk_contractEdgeRel_eq_iff (e : E) (x y : V) :
    Quot.mk (G.contractEdgeRel e) x = Quot.mk (G.contractEdgeRel e) y ↔
      x = y ∨ s(x, y) = G.ends e := by
  have heqv : Equivalence (G.contractEdgeRel e) := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm (by rw [Sym2.eq_swap]; exact id), ?_⟩
    rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · have hmem := hab.trans hbc.symm
      rcases Sym2.eq_iff.mp hmem with ⟨hab', hbc'⟩ | ⟨hac, _⟩
      · exact Or.inl (hab'.trans hbc')
      · exact Or.inl hac
  rw [Quot.eq, heqv.eqvGen_iff, contractEdgeRel]

/-- After contracting an internal edge, the image of that edge's endpoints is a self-loop. -/
lemma isDiag_map_contractEdgeRel (e : E) :
    (Sym2.map (Quot.mk (G.contractEdgeRel e)) (G.ends e)).IsDiag := by
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (G.ends e)
  have hq : Quot.mk (G.contractEdgeRel e) u = Quot.mk (G.contractEdgeRel e) v :=
    (quot_mk_contractEdgeRel_eq_iff (G := G) e u v).mpr (Or.inr huv)
  have hmap : Sym2.map (Quot.mk (G.contractEdgeRel e)) (G.ends e) =
      s(Quot.mk (G.contractEdgeRel e) u, Quot.mk (G.contractEdgeRel e) v) :=
    congrArg (Sym2.map _) huv.symm
  rw [hmap, Sym2.mk_isDiag_iff]
  exact hq

/-- Contracting a non-self-loop internal edge reduces the number of vertices of a Feynman graph
by one. -/
lemma natCard_quot_contractEdgeRel_add_one [Finite V] {e : E} (hdiag : ¬ (G.ends e).IsDiag) :
    Nat.card (Quot (G.contractEdgeRel e)) + 1 = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (G.ends e)
  have hne : u ≠ v := by
    intro h
    exact hdiag (by rw [← huv, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have heq :
      Function.Bijective (fun x : {x : V // x ≠ v} => Quot.mk (G.contractEdgeRel e) x.1) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rcases (quot_mk_contractEdgeRel_eq_iff (G := G) e x y).mp hxy with rfl | hpair
      · rfl
      · rw [← huv, Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact absurd rfl hy
        · exact absurd rfl hx
    · intro q
      refine Quot.inductionOn q fun x => ?_
      by_cases hx : x = v
      · refine ⟨⟨u, hne⟩, (quot_mk_contractEdgeRel_eq_iff (G := G) e u x).mpr (Or.inr ?_)⟩
        rw [hx]
        exact huv
      · exact ⟨⟨x, hx⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ heq), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_unique (α := {x : V // x = v})]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Vertices joined by a path remain connected after contracting an internal edge. -/
lemma reachable_toSimpleGraph_contractEdge_of_reachable_toSimpleGraph {e : E}
    {T : Set {e' : E // e' ≠ e}} {u v : V}
    (hr : (G.toSimpleGraph (insert e (Subtype.val '' T))).Reachable u v) :
    ((G.contractEdge e).toSimpleGraph T).Reachable (Quot.mk _ u) (Quot.mk _ v) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj p ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    by_cases hxy : Quot.mk (G.contractEdgeRel e) x = Quot.mk (G.contractEdgeRel e) y
    · rw [hxy]
    · refine SimpleGraph.Adj.reachable ?_
      have hmem : s(x, y) ∈ (G.toSimpleGraph (insert e (Subtype.val '' T))).edgeSet := hadj
      rw [edgeSet_toSimpleGraph] at hmem
      obtain ⟨⟨e₀, he₀, hpair⟩, _⟩ := hmem
      rcases he₀ with he₀ | ⟨e', he', rfl⟩
      · exact absurd ((quot_mk_contractEdgeRel_eq_iff (G := G) e x y).mpr
          (Or.inr (hpair.symm.trans (congrArg G.ends he₀)))) hxy
      · rw [← SimpleGraph.mem_edgeSet, edgeSet_toSimpleGraph]
        refine ⟨⟨e', he', ?_⟩, ?_⟩
        · rw [contractEdge_ends, hpair]
          rfl
        · exact Sym2.mk_isDiag_iff.not.mpr hxy

/-- If a set of internal edges together with a contracted edge connects all vertices of a Feynman
graph, then those edges connect all vertices of the contracted graph. -/
lemma connected_toSimpleGraph_contractEdge_of_connected_toSimpleGraph {e : E}
    {T : Set {e' : E // e' ≠ e}}
    (hconn : (G.toSimpleGraph (insert e (Subtype.val '' T))).Connected) :
    ((G.contractEdge e).toSimpleGraph T).Connected := by
  have : Nonempty (Quot (G.contractEdgeRel e)) :=
    ⟨Quot.mk (G.contractEdgeRel e) hconn.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  refine Quot.inductionOn a fun u => Quot.inductionOn b fun v => ?_
  exact reachable_toSimpleGraph_contractEdge_of_reachable_toSimpleGraph (hconn u v)

/-- If two vertices are joined by a path after contracting a non-self-loop internal edge, they
are joined by a path in the original graph once that edge is added to the edges used. -/
lemma reachable_toSimpleGraph_of_reachable_toSimpleGraph_contractEdge {e : E}
    {T : Set {e' : E // e' ≠ e}}
    (hdiag : ¬ (G.ends e).IsDiag) {q₁ q₂ : Quot (G.contractEdgeRel e)}
    (hr : ((G.contractEdge e).toSimpleGraph T).Reachable q₁ q₂)
    {a b : V} (ha : Quot.mk (G.contractEdgeRel e) a = q₁)
    (hb : Quot.mk (G.contractEdgeRel e) b = q₂) :
    (G.toSimpleGraph (insert e (Subtype.val '' T))).Reachable a b := by
  have hadj_r {u v : V}
      (huv : Quot.mk (G.contractEdgeRel e) u = Quot.mk (G.contractEdgeRel e) v) :
      (G.toSimpleGraph (insert e (Subtype.val '' T))).Reachable u v := by
    rcases (quot_mk_contractEdgeRel_eq_iff (G := G) e u v).mp huv with rfl | hpair
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [← SimpleGraph.mem_edgeSet, edgeSet_toSimpleGraph]
      exact ⟨⟨e, Set.mem_insert e _, hpair.symm⟩, fun hd => hdiag (hpair ▸ hd)⟩
  obtain ⟨w⟩ := hr
  induction w generalizing a b with
  | nil => exact hadj_r (ha.trans hb.symm)
  | @cons q₁ q₂ q₃ hadj w ih =>
    have hmem : s(q₁, q₂) ∈ ((G.contractEdge e).toSimpleGraph T).edgeSet := hadj
    rw [edgeSet_toSimpleGraph] at hmem
    obtain ⟨⟨e', he', hpair⟩, hnd⟩ := hmem
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e'.1)
    rw [contractEdge_ends, ← hxy] at hpair
    have hpair' : s(Quot.mk (G.contractEdgeRel e) x, Quot.mk (G.contractEdgeRel e) y) =
        s(q₁, q₂) := hpair
    rw [Sym2.eq_iff] at hpair'
    have hne_xy : x ≠ y := by
      intro h
      exact hnd (by rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h])
    have hxy_adj : (G.toSimpleGraph (insert e (Subtype.val '' T))).Adj x y := by
      rw [← SimpleGraph.mem_edgeSet, edgeSet_toSimpleGraph]
      exact ⟨⟨e'.1, Set.mem_insert_of_mem _ ⟨e', he', rfl⟩, hxy.symm⟩,
        Sym2.mk_isDiag_iff.not.mpr hne_xy⟩
    rcases hpair' with ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩
    · exact (hadj_r (ha.trans hq₁.symm)).trans
        (hxy_adj.reachable.trans (ih hq₂ hb))
    · exact (hadj_r (ha.trans hq₂.symm)).trans
        (hxy_adj.symm.reachable.trans (ih hq₁ hb))

/-- If a set of remaining internal edges connects all vertices of the contracted graph on a
non-self-loop edge, then adding that edge connects all vertices of the original Feynman graph. -/
lemma connected_toSimpleGraph_of_connected_toSimpleGraph_contractEdge {e : E}
    {T : Set {e' : E // e' ≠ e}} (hdiag : ¬ (G.ends e).IsDiag)
    (hconn : ((G.contractEdge e).toSimpleGraph T).Connected) :
    (G.toSimpleGraph (insert e (Subtype.val '' T))).Connected := by
  obtain ⟨u₀⟩ : Nonempty V := Quot.inductionOn hconn.nonempty.some fun v => ⟨v⟩
  have : Nonempty V := ⟨u₀⟩
  exact SimpleGraph.Connected.mk fun u v =>
    reachable_toSimpleGraph_of_reachable_toSimpleGraph_contractEdge hdiag (hconn _ _) rfl rfl

/-!

## C. Spanning trees after contraction

-/

private lemma ncard_edgeSet_toSimpleGraph_insert_val [Finite E] {e : E}
    {T : Set {e' : E // e' ≠ e}}
    (hdiag : ∀ e₀ ∈ insert e (Subtype.val '' T), ¬ (G.ends e₀).IsDiag)
    (hinj : Set.InjOn G.ends (insert e (Subtype.val '' T))) :
    (G.toSimpleGraph (insert e (Subtype.val '' T))).edgeSet.ncard = T.ncard + 1 := by
  rw [G.ncard_edgeSet_toSimpleGraph hdiag hinj,
    Set.ncard_insert_of_notMem (by rintro ⟨e', _, h⟩; exact e'.2 h),
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Adding a contracted non-self-loop edge to a spanning tree of the contracted graph gives a
spanning tree of the original Feynman graph. -/
lemma IsSpanningTree.of_contractEdge [Finite V] [Finite E] {e : E} (hdiag : ¬ (G.ends e).IsDiag)
    {T : Set {e' : E // e' ≠ e}} (hT : (G.contractEdge e).IsSpanningTree T) :
    G.IsSpanningTree (insert e (Subtype.val '' T)) := by
  have hcardV := natCard_quot_contractEdgeRel_add_one (G := G) hdiag
  have hconn :=
    connected_toSimpleGraph_of_connected_toSimpleGraph_contractEdge hdiag hT.isTree.connected
  have hnot_diag : ∀ e₀ ∈ insert e (Subtype.val '' T), ¬ (G.ends e₀).IsDiag := by
    rintro e₀ (rfl | ⟨e', he', rfl⟩)
    · exact hdiag
    · intro hd
      exact hT.not_isDiag_ends e' he' (by rw [contractEdge_ends]; exact hd.map)
  have hinj : Set.InjOn G.ends (insert e (Subtype.val '' T)) := by
    rintro e₀ (he₀ | ⟨e₁, h₁, rfl⟩) e₀' (he₀' | ⟨e₂, h₂, rfl⟩) heq
    · exact he₀.trans he₀'.symm
    · exfalso
      have hd : ((G.contractEdge e).ends e₂).IsDiag := by
        rw [contractEdge_ends, ← heq, he₀]
        exact isDiag_map_contractEdgeRel e
      exact hT.not_isDiag_ends e₂ h₂ hd
    · exfalso
      have hd : ((G.contractEdge e).ends e₁).IsDiag := by
        rw [contractEdge_ends, heq, he₀']
        exact isDiag_map_contractEdgeRel e
      exact hT.not_isDiag_ends e₁ h₁ hd
    · exact congrArg Subtype.val (hT.injOn_ends h₁ h₂ (congrArg (Sym2.map _) heq))
  have hedge : Nat.card (G.toSimpleGraph (insert e (Subtype.val '' T))).edgeSet + 1 =
      Nat.card V := by
    have htree_card := hT.isTree.ncard_edgeSet_add_one
    rw [hT.ncard_edgeSet_toSimpleGraph] at htree_card
    rw [Nat.card_coe_set_eq, G.ncard_edgeSet_toSimpleGraph_insert_val hnot_diag hinj]
    omega
  exact ⟨hnot_diag, hinj, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge⟩⟩

/-- Removing a contracted non-self-loop edge from a spanning tree containing it gives a spanning
tree of the contracted Feynman graph. -/
lemma IsSpanningTree.contractEdge [Finite V] [Finite E] {e : E} (hdiag : ¬ (G.ends e).IsDiag)
    {T : Set {e' : E // e' ≠ e}} (hS : G.IsSpanningTree (insert e (Subtype.val '' T))) :
    (G.contractEdge e).IsSpanningTree T := by
  have hcardV := natCard_quot_contractEdgeRel_add_one (G := G) hdiag
  have hconn := connected_toSimpleGraph_contractEdge_of_connected_toSimpleGraph hS.isTree.connected
  have hS_card := hS.isTree.ncard_edgeSet_add_one
  rw [G.ncard_edgeSet_toSimpleGraph_insert_val hS.not_isDiag_ends hS.injOn_ends] at hS_card
  have hT_card : T.ncard + 1 = Nat.card (Quot (G.contractEdgeRel e)) := by omega
  exact IsSpanningTree.of_connected_of_ncard_add_one hconn hT_card

/-- For a non-self-loop edge, a set of remaining internal edges is a spanning tree after
contraction exactly when adding that edge gives a spanning tree of the original Feynman graph. -/
lemma isSpanningTree_contractEdge_iff [Finite V] [Finite E] {e : E} (hdiag : ¬ (G.ends e).IsDiag)
    (T : Set {e' : E // e' ≠ e}) :
    (G.contractEdge e).IsSpanningTree T ↔ G.IsSpanningTree (insert e (Subtype.val '' T)) :=
  ⟨IsSpanningTree.of_contractEdge hdiag, IsSpanningTree.contractEdge hdiag⟩

/-- Every spanning tree of a Feynman graph containing a non-self-loop internal edge comes from a
spanning tree of the graph with that edge contracted. -/
lemma IsSpanningTree.exists_contractEdge_of_mem [Finite V] [Finite E] [DecidableEq E] {e : E}
    (hdiag : ¬ (G.ends e).IsDiag) {T : Finset E} (hT : G.IsSpanningTree (T : Set E)) (heT : e ∈ T) :
    ∃ T' : Finset {e' : E // e' ≠ e},
      (G.contractEdge e).IsSpanningTree (T' : Set {e' : E // e' ≠ e}) ∧
      insert e (T'.map ⟨Subtype.val, Subtype.val_injective⟩) = T := by
  let T' := T.subtype fun x => x ≠ e
  have hins : insert e (T'.map (Function.Embedding.subtype _)) = T := by
    rw [Finset.subtype_map, Finset.filter_ne', Finset.insert_erase heT]
  refine ⟨T', ?_, hins⟩
  rw [isSpanningTree_contractEdge_iff hdiag]
  have hset : insert e (Subtype.val '' (T' : Set {e' : E // e' ≠ e})) = (T : Set E) := by
    simpa [Finset.coe_insert, Finset.coe_map] using congrArg (fun S : Finset E => (S : Set E)) hins
  exact hset.symm ▸ hT

/-!

## D. Spanning 2-forests after contraction

-/

/-- Contracting a non-self-loop edge preserves the number of components of any subgraph
containing that edge and all vertices. -/
lemma card_connectedComponent_contractEdge {e : E} (hdiag : ¬ (G.ends e).IsDiag)
    (T : Set {e' : E // e' ≠ e}) :
    Nat.card ((G.contractEdge e).toSimpleGraph T).ConnectedComponent =
      Nat.card (G.toSimpleGraph (insert e (Subtype.val '' T))).ConnectedComponent := by
  let H := G.toSimpleGraph (insert e (Subtype.val '' T))
  let L := (G.contractEdge e).toSimpleGraph T
  let f : H.ConnectedComponent → L.ConnectedComponent := Quot.lift
    (fun v => L.connectedComponentMk (Quot.mk _ v))
    (fun _ _ h => Quot.sound (reachable_toSimpleGraph_contractEdge_of_reachable_toSimpleGraph h))
  symm
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro a b
    refine Quot.inductionOn a fun u => Quot.inductionOn b fun v => ?_
    intro h
    exact Quot.sound (reachable_toSimpleGraph_of_reachable_toSimpleGraph_contractEdge
      (T := T) hdiag (SimpleGraph.ConnectedComponent.exact h) rfl rfl)
  · intro a
    refine Quot.inductionOn a fun q => Quot.inductionOn q fun u => ?_
    exact ⟨H.connectedComponentMk u, rfl⟩

/-- Spanning 2-forests after contraction correspond to spanning 2-forests containing the
contracted non-self-loop edge. -/
lemma isSpanningTwoForest_contractEdge_iff [Finite V] [Finite E] {e : E}
    (hdiag : ¬ (G.ends e).IsDiag) (T : Set {e' : E // e' ≠ e}) :
    (G.contractEdge e).IsSpanningTwoForest T ↔
      G.IsSpanningTwoForest (insert e (Subtype.val '' T)) := by
  have hv := natCard_quot_contractEdgeRel_add_one (G := G) hdiag
  have hc := card_connectedComponent_contractEdge hdiag T
  have ht : (insert e (Subtype.val '' T)).ncard = T.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem (by rintro ⟨e', _, h⟩; exact e'.2 h),
      Set.ncard_image_of_injective _ Subtype.val_injective]
  constructor <;> intro h
  · apply IsSpanningTwoForest.of_card_connectedComponent_of_ncard_add_two
      (hc.symm.trans h.card_connectedComponent)
    have := h.ncard_add_two
    omega
  · apply IsSpanningTwoForest.of_card_connectedComponent_of_ncard_add_two
      (hc.trans h.card_connectedComponent)
    have := h.ncard_add_two
    omega

/-- Every spanning 2-forest of a Feynman graph containing a non-self-loop internal edge comes from a
spanning 2-forest of the graph with that edge contracted. -/
lemma IsSpanningTwoForest.exists_contractEdge_of_mem [Finite V] [Finite E] [DecidableEq E] {e : E}
    (hdiag : ¬ (G.ends e).IsDiag) {T : Finset E} (hT : G.IsSpanningTwoForest (T : Set E))
    (heT : e ∈ T) :
    ∃ T' : Finset {e' : E // e' ≠ e},
      (G.contractEdge e).IsSpanningTwoForest (T' : Set {e' : E // e' ≠ e}) ∧
      insert e (T'.map ⟨Subtype.val, Subtype.val_injective⟩) = T := by
  let T' := T.subtype fun x => x ≠ e
  have hins : insert e (T'.map (Function.Embedding.subtype _)) = T := by
    rw [Finset.subtype_map, Finset.filter_ne', Finset.insert_erase heT]
  refine ⟨T', ?_, hins⟩
  rw [isSpanningTwoForest_contractEdge_iff hdiag]
  have hset : insert e (Subtype.val '' (T' : Set {e' : E // e' ≠ e})) = (T : Set E) := by
    simpa [Finset.coe_insert, Finset.coe_map] using congrArg (fun S : Finset E => (S : Set E)) hins
  exact hset.symm ▸ hT

/-!

## E. The deletion-contraction recurrence

-/

/-- The sum over spanning trees containing a non-self-loop internal edge of the product of the
Feynman parameters of the internal edges outside each tree equals the first Symanzik polynomial
of the graph with that edge contracted. -/
lemma sum_filter_mem_isSpanningTree_eq_rename_contractEdge [Finite V] [Fintype E] [DecidableEq E]
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)]
    {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : ¬ (G.ends e).IsDiag) :
    ∑ T ∈ (Finset.univ.filter fun T : Finset E => G.IsSpanningTree (T : Set E)).filter
        (fun T => e ∈ T), ∏ x ∈ Tᶜ, (X x : MvPolynomial E ℝ) =
      MvPolynomial.rename Subtype.val (G.contractEdge e).firstSymanzikPolynomial := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, map_sum]
  symm
  let emb : {e' : E // e' ≠ e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_nbij (fun T : Finset {e' : E // e' ≠ e} => insert e (T.map emb))
    ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_insert_self e _⟩
    rw [Finset.coe_insert, Finset.coe_map]
    exact (isSpanningTree_contractEdge_iff hdiag T).mp (Finset.mem_filter.mp hT).2
  · intro T₁ _ T₂ _ heq
    have h1 : e ∉ T₁.map emb := by simp [emb]
    have h2 : e ∉ T₂.map emb := by simp [emb]
    have hmap : T₁.map emb = T₂.map emb := by
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun S => S.erase e) heq
    exact Finset.map_injective emb hmap
  · intro T hT
    obtain ⟨hT', heT⟩ := Finset.mem_filter.mp hT
    obtain ⟨T', hT'', hins⟩ := (Finset.mem_filter.mp hT').2.exists_contractEdge_of_mem hdiag heT
    exact ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT''⟩, hins⟩
  · intro T _
    rw [map_prod]
    simp only [rename_X]
    have hcompl : Tᶜ.map emb = (insert e (T.map emb))ᶜ := by
      ext x
      simp only [emb, Finset.mem_map, Finset.mem_compl, Finset.mem_insert,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x = e <;> simp [hx]
    rw [← hcompl, Finset.prod_map]
    rfl

/-- For a non-self-loop internal edge, the first Symanzik polynomial of a Feynman graph is the
first Symanzik polynomial of the contracted graph plus the Feynman parameter of that edge times
the first Symanzik polynomial of the graph with that edge deleted. -/
lemma firstSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge
    [Finite V] [Fintype E] {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : ¬ (G.ends e).IsDiag) :
    G.firstSymanzikPolynomial =
      MvPolynomial.rename Subtype.val (G.contractEdge e).firstSymanzikPolynomial +
        X e * MvPolynomial.rename Subtype.val (G.deleteEdge e).firstSymanzikPolynomial := by
  classical
  rw [firstSymanzikPolynomial_eq_sum]
  let trees : Finset (Finset E) := Finset.univ.filter fun T => G.IsSpanningTree (T : Set E)
  rw [← Finset.sum_filter_add_sum_filter_not trees (fun T => e ∈ T),
    sum_filter_mem_isSpanningTree_eq_rename_contractEdge hdiag,
    sum_filter_notMem_isSpanningTree_eq_X_mul_rename_deleteEdge e]

end FeynmanGraph
