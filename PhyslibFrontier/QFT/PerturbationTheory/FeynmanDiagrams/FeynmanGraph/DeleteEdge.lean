/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.FirstSymanzikPolynomial
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTwoForest
/-!

# Deleting an internal edge of a Feynman graph

## i. Overview

Removing a propagator from a Feynman diagram gives a Feynman graph on the same vertices with
one fewer internal edge. Together with edge contraction, edge deletion gives the
deletion-contraction recurrence for the first Symanzik polynomial.

In this module we define the Feynman graph obtained by deleting an internal edge. We relate its
simple graph, spanning trees, and spanning 2-forests to those of the original Feynman graph. A
self-loop starts and ends at the same vertex. Deleting a self-loop preserves connectedness and
reduces the loop number by one. It also factors the Feynman parameter of the self-loop out of the
first Symanzik polynomial.

## ii. Key results

- `FeynmanGraph.deleteEdge` : the Feynman graph obtained by deleting an internal edge.
- `FeynmanGraph.isSpanningTree_deleteEdge_iff` : a set of remaining internal edges is a spanning
  tree of the graph with that edge deleted exactly when it is a spanning tree of the original
  graph.
- `FeynmanGraph.isSpanningTwoForest_deleteEdge_iff` : a set of remaining internal edges is a
  spanning 2-forest of the graph with that edge deleted exactly when it is a spanning 2-forest of
  the original graph.
- `FeynmanGraph.isConnected_deleteEdge_iff_of_isDiag` : deleting a self-loop preserves
  connectedness.
- `FeynmanGraph.loopNumber_deleteEdge_add_one_of_isDiag` : deleting a self-loop reduces the loop
  number by one.
- `FeynmanGraph.firstSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag` : the first
  Symanzik polynomial of a graph with a self-loop is the Feynman parameter of the self-loop
  times the first Symanzik polynomial of the graph with that self-loop deleted.

## iii. Table of contents

- A. Deleting an internal edge
- B. Simple graph, spanning trees and spanning 2-forests
- C. Deleting a self-loop

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, deletion of an internal edge and
  the factorisation of a tadpole edge from the first Symanzik polynomial.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S6>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Deleting an internal edge

-/

variable (G) in
/-- The Feynman graph obtained by deleting an internal edge, keeping the same vertices and all
remaining internal edges. -/
def deleteEdge (e : E) : FeynmanGraph V {e' : E // e' ≠ e} where
  ends e' := G.ends e'.1

/-- The endpoints of a remaining internal edge are unchanged when another internal edge is
deleted. -/
@[simp]
lemma deleteEdge_ends (e : E) (e' : {e' : E // e' ≠ e}) :
    (G.deleteEdge e).ends e' = G.ends e'.1 := rfl

/-!

## B. Simple graph, spanning trees and spanning 2-forests

-/

/-- The simple graph formed by a set of remaining internal edges after deleting an internal edge
agrees with the simple graph formed by those same edges in the original Feynman graph. -/
lemma toSimpleGraph_deleteEdge (e : E) (T : Set {e' : E // e' ≠ e}) :
    (G.deleteEdge e).toSimpleGraph T = G.toSimpleGraph (Subtype.val '' T) := by
  apply SimpleGraph.edgeSet_inj.mp
  rw [edgeSet_toSimpleGraph, edgeSet_toSimpleGraph, Set.image_image]
  rfl

/-- A set of remaining internal edges is a spanning tree after deleting an internal edge exactly
when those edges form a spanning tree of the original Feynman graph. -/
lemma isSpanningTree_deleteEdge_iff (e : E) (T : Set {e' : E // e' ≠ e}) :
    (G.deleteEdge e).IsSpanningTree T ↔ G.IsSpanningTree (Subtype.val '' T) := by
  constructor
  · intro hT
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨e', he', rfl⟩
      exact hT.not_isDiag_ends e' he'
    · rintro _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ heq
      exact congrArg Subtype.val (hT.injOn_ends h₁ h₂ heq)
    · rw [← toSimpleGraph_deleteEdge]
      exact hT.isTree
  · intro hT
    refine ⟨?_, ?_, ?_⟩
    · intro e' he'
      exact hT.not_isDiag_ends e'.1 ⟨e', he', rfl⟩
    · intro e₁ h₁ e₂ h₂ heq
      exact Subtype.ext (hT.injOn_ends ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩ heq)
    · rw [toSimpleGraph_deleteEdge]
      exact hT.isTree

/-- A set of remaining internal edges is a spanning 2-forest after deleting an internal edge
exactly when those edges form a spanning 2-forest of the original Feynman graph. -/
lemma isSpanningTwoForest_deleteEdge_iff (e : E) (F : Set {e' : E // e' ≠ e}) :
    (G.deleteEdge e).IsSpanningTwoForest F ↔ G.IsSpanningTwoForest (Subtype.val '' F) := by
  constructor
  · intro hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨e', he', rfl⟩
      exact hF.not_isDiag_ends e' he'
    · rintro _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ heq
      exact congrArg Subtype.val (hF.injOn_ends h₁ h₂ heq)
    · rw [← toSimpleGraph_deleteEdge]
      exact hF.isAcyclic
    · rw [← toSimpleGraph_deleteEdge]
      exact hF.card_connectedComponent
  · intro hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e' he'
      exact hF.not_isDiag_ends e'.1 ⟨e', he', rfl⟩
    · intro e₁ h₁ e₂ h₂ heq
      exact Subtype.ext (hF.injOn_ends ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩ heq)
    · rw [toSimpleGraph_deleteEdge]
      exact hF.isAcyclic
    · rw [toSimpleGraph_deleteEdge]
      exact hF.card_connectedComponent

/-!

## C. Deleting a self-loop

-/

/-- Deleting a self-loop does not change the underlying simple graph of a Feynman graph. -/
lemma toSimpleGraph_deleteEdge_univ_of_isDiag {e : E} (hdiag : (G.ends e).IsDiag) :
    (G.deleteEdge e).toSimpleGraph Set.univ = G.toSimpleGraph Set.univ := by
  rw [toSimpleGraph_deleteEdge]
  apply SimpleGraph.edgeSet_inj.mp
  rw [edgeSet_toSimpleGraph, edgeSet_toSimpleGraph]
  ext a
  simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists, exists_prop,
    exists_eq_right]
  refine and_congr_left fun ha => ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, ?_, hx⟩⟩
  rintro rfl
  exact ha (hx ▸ hdiag)

/-- Deleting a self-loop preserves connectedness of a Feynman graph. -/
lemma isConnected_deleteEdge_iff_of_isDiag {e : E} (hdiag : (G.ends e).IsDiag) :
    (G.deleteEdge e).IsConnected ↔ G.IsConnected := by
  rw [isConnected_iff, isConnected_iff, toSimpleGraph_deleteEdge_univ_of_isDiag hdiag]

/-- Deleting a self-loop reduces the loop number of a Feynman graph by one. -/
lemma loopNumber_deleteEdge_add_one_of_isDiag [Fintype V] [Fintype E] [DecidableEq E]
    {e : E} (hdiag : (G.ends e).IsDiag) :
    (G.deleteEdge e).loopNumber + 1 = G.loopNumber := by
  have h1 := (G.deleteEdge e).loopNumber_add_card
  have h2 := G.loopNumber_add_card
  rw [toSimpleGraph_deleteEdge_univ_of_isDiag hdiag, Fintype.card_subtype_compl,
    Fintype.card_unique (α := {x // x = e})] at h1
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

/-- Every spanning tree of a Feynman graph not containing a given internal edge comes from a
spanning tree of the graph with that edge deleted. -/
lemma IsSpanningTree.exists_deleteEdge_of_notMem {e : E} {T : Finset E}
    (hT : G.IsSpanningTree (T : Set E)) (hnot : e ∉ T) :
    ∃ T' : Finset {e' : E // e' ≠ e},
      (G.deleteEdge e).IsSpanningTree (T' : Set {e' : E // e' ≠ e}) ∧
      T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
  classical
  let T' : Finset {e' : E // e' ≠ e} := T.subtype fun e' => e' ≠ e
  have hmap : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext x
    simp only [T', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨fun h => hnot (h ▸ hx), hx⟩⟩
  refine ⟨T', ?_, hmap⟩
  rw [isSpanningTree_deleteEdge_iff]
  have hset : Subtype.val '' (T' : Set {e' : E // e' ≠ e}) = (T : Set E) := by
    simpa [Finset.coe_map] using congrArg (fun s : Finset E => (s : Set E)) hmap
  exact hset.symm ▸ hT

/-- Every spanning 2-forest of a Feynman graph not containing a given internal edge comes from a
spanning 2-forest of the graph with that edge deleted. -/
lemma IsSpanningTwoForest.exists_deleteEdge_of_notMem {e : E} {F : Finset E}
    (hF : G.IsSpanningTwoForest (F : Set E)) (hnot : e ∉ F) :
    ∃ F' : Finset {e' : E // e' ≠ e},
      (G.deleteEdge e).IsSpanningTwoForest (F' : Set {e' : E // e' ≠ e}) ∧
      F'.map ⟨Subtype.val, Subtype.val_injective⟩ = F := by
  classical
  have hmap : (F.subtype fun e' => e' ≠ e).map ⟨Subtype.val, Subtype.val_injective⟩ = F :=
    Finset.subtype_map_of_mem fun x hx h => hnot (h ▸ hx)
  refine ⟨F.subtype fun e' => e' ≠ e, (isSpanningTwoForest_deleteEdge_iff e _).mpr ?_, hmap⟩
  have hset : Subtype.val '' ((F.subtype fun e' => e' ≠ e) : Set {e' : E // e' ≠ e}) =
      (F : Set E) := by
    simpa [Finset.coe_map] using congrArg (fun s : Finset E => (s : Set E)) hmap
  exact hset.symm ▸ hF

/-- Every spanning tree of a Feynman graph with a self-loop comes from a spanning tree of the
graph with that self-loop deleted. -/
lemma IsSpanningTree.exists_deleteEdge_of_isDiag {e : E} (hdiag : (G.ends e).IsDiag)
    {T : Finset E} (hT : G.IsSpanningTree (T : Set E)) :
    ∃ T' : Finset {e' : E // e' ≠ e},
      (G.deleteEdge e).IsSpanningTree (T' : Set {e' : E // e' ≠ e}) ∧
      T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T :=
  hT.exists_deleteEdge_of_notMem (hT.notMem_of_isDiag hdiag)

/-- The sum over spanning trees not containing a given internal edge of the product of the
Feynman parameters of the internal edges outside each tree equals the Feynman parameter of that
edge times the first Symanzik polynomial of the graph with that edge deleted. -/
lemma sum_filter_notMem_isSpanningTree_eq_X_mul_rename_deleteEdge [Fintype E] [DecidableEq E]
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)] (e : E)
    [Fintype {e' : E // e' ≠ e}] :
    ∑ T ∈ (Finset.univ.filter fun T : Finset E => G.IsSpanningTree (T : Set E)).filter
        (fun T => e ∉ T), ∏ x ∈ Tᶜ, (X x : MvPolynomial E ℝ) =
      X e * MvPolynomial.rename Subtype.val (G.deleteEdge e).firstSymanzikPolynomial := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, map_sum, Finset.mul_sum]
  symm
  let emb : {e' : E // e' ≠ e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_nbij (fun T : Finset {e' : E // e' ≠ e} => T.map emb) ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [emb]⟩
    rw [Finset.coe_map]
    exact (isSpanningTree_deleteEdge_iff e T).mp (Finset.mem_filter.mp hT).2
  · intro T₁ _ T₂ _ heq
    exact Finset.map_injective emb heq
  · intro T hT
    obtain ⟨hT', hnot⟩ := Finset.mem_filter.mp hT
    obtain ⟨T', hT'', hmap⟩ := (Finset.mem_filter.mp hT').2.exists_deleteEdge_of_notMem hnot
    exact ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT''⟩, hmap⟩
  · intro T _
    rw [map_prod]
    simp only [rename_X]
    have hnot : e ∉ Tᶜ.map emb := by simp [emb]
    have hcompl : insert e (Tᶜ.map emb) = (T.map emb)ᶜ := by
      ext x
      simp only [emb, Finset.mem_insert, Finset.mem_map, Finset.mem_compl,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x = e <;> simp [hx]
    rw [← hcompl, Finset.prod_insert hnot, Finset.prod_map]
    rfl

/-- The first Symanzik polynomial of a graph with a self-loop is the Feynman parameter of the
self-loop times the first Symanzik polynomial of the graph with that self-loop deleted. -/
lemma firstSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag [Fintype E]
    {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : (G.ends e).IsDiag) :
    G.firstSymanzikPolynomial =
      X e * MvPolynomial.rename Subtype.val (G.deleteEdge e).firstSymanzikPolynomial := by
  classical
  rw [← sum_filter_notMem_isSpanningTree_eq_X_mul_rename_deleteEdge e,
    firstSymanzikPolynomial_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hT => ⟨hT, hT.notMem_of_isDiag hdiag⟩, fun ⟨hT, _⟩ => hT⟩

end FeynmanGraph
