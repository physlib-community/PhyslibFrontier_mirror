/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.FirstSymanzikPolynomial
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTwoForest
public import Mathlib.Algebra.Group.Fin.Basic
/-!

# One-loop cycle graphs

## i. Overview

A cycle has one propagator between each vertex and its successor in cyclic order.
The cases of one and two propagators give the tadpole and bubble topologies.
Cutting any propagator opens the loop into a spanning tree. Cutting two distinct
propagators separates the cycle into two trees, possibly including isolated vertices.

## ii. Key results

- `FeynmanGraph.cycle` : the cycle with a positive number of propagators.
- `FeynmanGraph.isSpanningTree_cycle_compl_singleton` : any single cut gives a tree.
- `FeynmanGraph.firstSymanzikPolynomial_cycle` : the sum of all Feynman parameters.
- `FeynmanGraph.isSpanningTwoForest_cycle_iff` : spanning two-forests omit exactly two edges.

## iii. Table of contents

- A. Opening the cycle
- B. Spanning trees and the first Symanzik polynomial
- C. Spanning two-forests

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (27), the spanning tree
  and two-forest expansions applied here to cycles.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

/-!

## A. Opening the cycle

-/

/-- The one-loop graph with `n` propagators in cyclic order, with each edge labelled by
its starting vertex. -/
def cycle (n : ℕ) [NeZero n] : FeynmanGraph (Fin n) (Fin n) where
  ends i := s(i, i + 1)

variable {n : ℕ} [NeZero n]

@[simp]
lemma cycle_ends (i : Fin n) : (cycle n).ends i = s(i, i + 1) := rfl

open scoped Fin.NatCast in
lemma reachable_toSimpleGraph_cycle_compl_singleton (e i : Fin n) :
    ((cycle n).toSimpleGraph {e}ᶜ).Reachable i e := by
  suffices h : ∀ k : ℕ, ∀ j : Fin n, j + (k : Fin n) = e →
      ((cycle n).toSimpleGraph {e}ᶜ).Reachable j e by
    exact h (e - i).val i (by simp)
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [Nat.cast_zero, add_zero] at hj
    subst j
    exact .rfl
  | succ k ih =>
    intro j hj
    by_cases he : j = e
    · subst j
      exact .rfl
    have hnext := ih (j + 1) (by simpa [Nat.cast_succ, add_assoc, add_comm (1 : Fin n)] using hj)
    by_cases h : j = j + 1
    · rwa [← h] at hnext
    have hadj : ((cycle n).toSimpleGraph {e}ᶜ).Adj j (j + 1) :=
      ((cycle n).toSimpleGraph_adj _).mpr ⟨⟨j, he, rfl⟩, h⟩
    exact hadj.reachable.trans hnext

/-- Cutting any one propagator of a cycle leaves all vertices connected. -/
lemma connected_toSimpleGraph_cycle_compl_singleton (e : Fin n) :
    ((cycle n).toSimpleGraph {e}ᶜ).Connected :=
  .mk fun i j => (reachable_toSimpleGraph_cycle_compl_singleton e i).trans
    (reachable_toSimpleGraph_cycle_compl_singleton e j).symm

/-!

## B. Spanning trees and the first Symanzik polynomial

-/

/-- Removing any one propagator from a cycle gives a spanning tree. -/
lemma isSpanningTree_cycle_compl_singleton (e : Fin n) :
    (cycle n).IsSpanningTree {e}ᶜ := by
  apply IsSpanningTree.of_connected_of_ncard_add_one
    (connected_toSimpleGraph_cycle_compl_singleton e)
  simpa [add_comm] using Set.ncard_add_ncard_compl ({e} : Set (Fin n))

variable (n) in
lemma isConnected_cycle : (cycle n).IsConnected :=
  (isSpanningTree_cycle_compl_singleton (0 : Fin n)).isConnected

variable (n) in
/-- A cycle has one independent loop. -/
lemma loopNumber_cycle : (cycle n).loopNumber = 1 := by
  have h := (isConnected_cycle n).loopNumber_add_card
  omega

/-- A set of propagators of a cycle is a spanning tree exactly when it omits one propagator. -/
lemma isSpanningTree_cycle_iff (T : Finset (Fin n)) :
    (cycle n).IsSpanningTree T ↔ Tᶜ.card = 1 := by
  refine ⟨fun h => h.card_compl.trans (loopNumber_cycle n), fun h => ?_⟩
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
  rw [← compl_compl T, he]
  simpa using isSpanningTree_cycle_compl_singleton e

variable (n) in
/-- The first Symanzik polynomial of a cycle is the sum of all Feynman parameters. -/
lemma firstSymanzikPolynomial_cycle :
    (cycle n).firstSymanzikPolynomial = ∑ e : Fin n, X e :=
  firstSymanzikPolynomial_eq_sum_X_of_forall_isSpanningTree_compl (loopNumber_cycle n)
    isSpanningTree_cycle_compl_singleton

/-!

## C. Spanning two-forests

-/

/-- Cutting two distinct propagators of a cycle gives a spanning two-forest. -/
lemma isSpanningTwoForest_cycle_compl_pair {e f : Fin n} (h : e ≠ f) :
    (cycle n).IsSpanningTwoForest {e, f}ᶜ := by
  have hf := (isSpanningTree_cycle_compl_singleton e).isSpanningTwoForest_diff_singleton
    (e := f) h.symm
  convert hf using 1
  ext i
  simp [not_or]

/-- A set of propagators of a cycle is a spanning two-forest exactly when it omits two
propagators. -/
lemma isSpanningTwoForest_cycle_iff (F : Finset (Fin n)) :
    (cycle n).IsSpanningTwoForest F ↔ Fᶜ.card = 2 := by
  constructor
  · intro h
    rw [h.card_compl (isConnected_cycle n), loopNumber_cycle]
  · intro h
    obtain ⟨e, f, hef, heq⟩ := Finset.card_eq_two.mp h
    rw [← compl_compl F, heq]
    simp only [Finset.coe_compl, Finset.coe_insert, Finset.coe_singleton]
    exact isSpanningTwoForest_cycle_compl_pair hef

end FeynmanGraph
