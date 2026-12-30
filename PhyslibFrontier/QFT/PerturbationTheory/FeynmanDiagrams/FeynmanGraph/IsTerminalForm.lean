/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.DeleteEdge
/-!

# Terminal forms of Feynman graphs

## i. Overview

Deletion and contraction of regular edges reduce a connected graph to terminal forms.
Each terminal form consists of a tree with any number of self-loops attached. The tree
edges are bridges. Cutting one bridge gives a spanning 2-forest, and every spanning
2-forest arises this way. The self-loops give a common monomial in the Symanzik polynomials.

## ii. Key results

- `FeynmanGraph.IsTerminalForm` : a tree with self-loops attached.
- `FeynmanGraph.IsTerminalForm.isSpanningTwoForest_iff` : the single cuts of the tree
  are exactly the spanning 2-forests.
- `FeynmanGraph.IsTerminalForm.firstSymanzikPolynomial_eq_prod` : the first Symanzik
  polynomial is the product of the self-loop parameters.

## iii. Table of contents

- A. Terminal forms and their spanning trees
- B. Single cuts
- C. The first Symanzik polynomial

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, terminal forms after eq. (65).
  <https://arxiv.org/pdf/1002.3458#page=20>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E : Type*} {G : FeynmanGraph V E}

/-!

## A. Terminal forms and their spanning trees

-/

/-- A Feynman graph in terminal form consists of a spanning tree with only self-loops
outside the tree. The set `T` records the internal edges of the tree. -/
structure IsTerminalForm (G : FeynmanGraph V E) (T : Set E) : Prop where
  isSpanningTree : G.IsSpanningTree T
  isDiag_of_notMem : ∀ e ∉ T, (G.ends e).IsDiag

/-- A connected tree-level graph is already in terminal form with no self-loops. -/
lemma IsConnected.isTerminalForm_univ_of_loopNumber_eq_zero [Fintype V] [Fintype E]
    (hG : G.IsConnected) (hL : G.loopNumber = 0) : G.IsTerminalForm Set.univ := by
  classical
  obtain ⟨T, hT⟩ := hG.exists_isSpanningTree
  have ht : G.IsSpanningTree (T.toFinset : Set E) := by simpa using hT
  rw [ht.eq_univ_of_loopNumber_eq_zero hL, Finset.coe_univ] at ht
  exact ⟨ht, by simp⟩

/-- The edges outside the tree of a terminal form are precisely the self-loops. -/
lemma IsTerminalForm.notMem_iff_isDiag {T : Set E} (h : G.IsTerminalForm T) (e : E) :
    e ∉ T ↔ (G.ends e).IsDiag :=
  ⟨h.isDiag_of_notMem e, h.isSpanningTree.notMem_of_isDiag⟩

variable [Fintype V] {T : Finset E}

/-- A terminal form has only one spanning tree. -/
lemma IsTerminalForm.isSpanningTree_iff (h : G.IsTerminalForm T) {S : Finset E} :
    G.IsSpanningTree S ↔ S = T := by
  refine ⟨fun hs => Finset.eq_of_subset_of_card_le ?_ ?_, fun he => he ▸ h.isSpanningTree⟩
  · intro e he
    exact by_contra fun hn => hs.notMem_of_isDiag (h.isDiag_of_notMem e hn) he
  · exact le_of_eq (Nat.add_right_cancel (h.isSpanningTree.card_add_one.trans hs.card_add_one.symm))

lemma IsTerminalForm.eq_of_isSpanningTree [Fintype E] {S F : Set E} (h : G.IsTerminalForm S)
    (hf : G.IsSpanningTree F) : F = S := by
  classical
  have hs : G.IsTerminalForm (S.toFinset : Set E) := by simpa using h
  have heq : F.toFinset = S.toFinset := hs.isSpanningTree_iff.mp (by simpa using hf)
  simpa using congrArg (fun t : Finset E => (t : Set E)) heq

/-- In a terminal form deleting an edge disconnects the graph exactly when the edge
belongs to the tree. -/
lemma IsTerminalForm.not_isConnected_deleteEdge_iff [Fintype E] {S : Set E}
    (h : G.IsTerminalForm S) (e : E) : ¬ (G.deleteEdge e).IsConnected ↔ e ∈ S := by
  constructor
  · intro hn
    by_contra he
    exact hn ((isConnected_deleteEdge_iff_of_isDiag (h.isDiag_of_notMem e he)).mpr
      h.isSpanningTree.isConnected)
  · intro he hc
    obtain ⟨F, hf⟩ := hc.exists_isSpanningTree
    rw [← h.eq_of_isSpanningTree ((G.isSpanningTree_deleteEdge_iff e F).mp hf)] at he
    obtain ⟨f, _, hfe⟩ := he
    exact f.property hfe

/-!

## B. Single cuts

-/

/-- The spanning 2-forests of a terminal form are exactly the single cuts of its tree. -/
lemma IsTerminalForm.isSpanningTwoForest_iff {S F : Set E} (h : G.IsTerminalForm S)
    [Fintype E] : G.IsSpanningTwoForest F ↔ ∃ e ∈ S, F = S \ {e} := by
  constructor
  · intro hf
    obtain ⟨e, he, ht⟩ := hf.exists_isSpanningTree_insert h.isSpanningTree.isConnected
    have hin := h.eq_of_isSpanningTree ht
    exact ⟨e, hin ▸ Set.mem_insert e F, by rw [← hin]; ext; simp; grind⟩
  · rintro ⟨e, he, rfl⟩
    exact h.isSpanningTree.isSpanningTwoForest_diff_singleton he

variable [DecidableEq E]

/-- Cutting a tree edge in a terminal form gives a spanning 2-forest. -/
lemma IsTerminalForm.isSpanningTwoForest_erase (h : G.IsTerminalForm T) {e : E} (he : e ∈ T) :
    G.IsSpanningTwoForest (T.erase e) := by
  rw [Finset.coe_erase]
  exact h.isSpanningTree.isSpanningTwoForest_diff_singleton he

variable [Fintype E]

lemma IsTerminalForm.exists_erase (h : G.IsTerminalForm T) {F : Finset E}
    (hf : G.IsSpanningTwoForest F) : ∃ e ∈ T, T.erase e = F := by
  obtain ⟨e, he, heq⟩ := h.isSpanningTwoForest_iff.mp hf
  exact ⟨e, he, Finset.coe_injective (by rw [Finset.coe_erase, heq])⟩

/-!

## C. The first Symanzik polynomial

-/

/-- In terminal form the first Symanzik polynomial is the product of the Feynman
parameters of the self-loops. -/
lemma IsTerminalForm.firstSymanzikPolynomial_eq_prod (h : G.IsTerminalForm T) :
    G.firstSymanzikPolynomial = ∏ e ∈ Tᶜ, X e := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, Finset.sum_eq_single_of_mem T]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isSpanningTree⟩
  · intro S hs hne
    exact (hne (h.isSpanningTree_iff.mp (Finset.mem_filter.mp hs).2)).elim

end FeynmanGraph
