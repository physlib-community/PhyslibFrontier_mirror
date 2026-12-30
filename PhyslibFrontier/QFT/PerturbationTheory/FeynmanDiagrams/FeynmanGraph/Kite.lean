/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.FirstSymanzikPolynomial
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTwoForest
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
/-!

# The kite

## i. Overview

The kite is the two-loop two-point graph of Bogner and Weinzierl's Fig. 4. It has four vertices
joined in a square by four propagators, and a fifth propagator along one diagonal. The external
momentum enters and leaves at the two vertices not joined by the diagonal.

Here the vertices are `0, 1, 2, 3` in cyclic order around the square. The propagator `i`, for
`i < 4`, joins vertex `i` to vertex `i + 1` modulo four, and the propagator `4` is the diagonal
joining the vertices `1` and `3`. Bogner and Weinzierl number the vertices and the propagators
from one, so their `x₁, …, x₅` are our `X 0, …, X 4`.

The kite has eight spanning trees and ten spanning 2-forests, and its first Symanzik polynomial
is the one given in eq. (32) of Bogner and Weinzierl. Its second Symanzik polynomial is computed
in the modules on the kinematics of Feynman graphs.

## ii. Key results

- `FeynmanGraph.kite` : the two-loop two-point graph of Fig. 4 of Bogner and Weinzierl.
- `FeynmanGraph.loopNumber_kite` : the kite has two loops.
- `FeynmanGraph.isSpanningTree_kite_iff` : the spanning trees of the kite are its sets of three
  propagators other than the two triangles.
- `FeynmanGraph.firstSymanzikPolynomial_kite` : the first Symanzik polynomial of the kite.
- `FeynmanGraph.isSpanningTwoForest_kite_iff` : the spanning 2-forests of the kite are its sets
  of two propagators.
- `FeynmanGraph.reachable_toSimpleGraph_kite_zero_two_iff` : the spanning 2-forests of the kite
  connecting the two vertices not joined by the diagonal.

## iii. Table of contents

- A. The kite
- B. Spanning trees and the first Symanzik polynomial
- C. Spanning 2-forests

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, Fig. 4 and eq. (32), the two-loop
  two-point graph and its graph polynomials.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

/-!

## A. The kite

-/

/-- The kite, the two-loop two-point graph with four vertices `0, 1, 2, 3` around a square, a
propagator along each side of the square, and a fifth propagator along the diagonal joining the
vertices `1` and `3`. -/
def kite : FeynmanGraph (Fin 4) (Fin 5) where
  ends := ![s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)]

lemma kite_ends : kite.ends = ![s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)] := rfl

/-- Whether two vertices are adjacent in the simple graph formed by a finite set of propagators
of the kite is decided by checking the propagators of the set. -/
instance (T : Finset (Fin 5)) : DecidableRel (kite.toSimpleGraph T).Adj := fun u v =>
  decidable_of_iff ((∃ e ∈ T, kite.ends e = s(u, v)) ∧ u ≠ v) (by
    rw [toSimpleGraph_adj]
    simp)

/-!

## B. Spanning trees and the first Symanzik polynomial

-/

/-- A set of propagators of the kite is a spanning tree exactly when it joins all four vertices
with three propagators. -/
lemma isSpanningTree_kite_iff_connected (T : Finset (Fin 5)) :
    kite.IsSpanningTree T ↔ (kite.toSimpleGraph T).Connected ∧ T.card = 3 := by
  refine ⟨fun h => ⟨h.isTree.connected, by simpa using h.card_add_one⟩, fun ⟨hconn, hcard⟩ => ?_⟩
  exact IsSpanningTree.of_connected_of_ncard_add_one hconn (by simp [hcard])

/-- A set of propagators of the kite is a spanning tree exactly when it has three propagators
and is not one of the two triangles. -/
lemma isSpanningTree_kite_iff (T : Finset (Fin 5)) :
    kite.IsSpanningTree T ↔ T.card = 3 ∧ T ≠ {0, 3, 4} ∧ T ≠ {1, 2, 4} := by
  rw [isSpanningTree_kite_iff_connected]
  revert T
  decide

/-- The kite is a connected Feynman graph. -/
lemma isConnected_kite : kite.IsConnected :=
  ((isSpanningTree_kite_iff {0, 1, 2}).mpr (by decide)).isConnected

/-- The kite has two independent loops. -/
lemma loopNumber_kite : kite.loopNumber = 2 := by
  have h := isConnected_kite.loopNumber_add_card
  simp only [Fintype.card_fin] at h
  omega

/-- The first Symanzik polynomial of the kite is the quadratic polynomial in its five Feynman
parameters given in eq. (32) of Bogner and Weinzierl. -/
lemma firstSymanzikPolynomial_kite :
    kite.firstSymanzikPolynomial =
      (X 0 + X 3) * (X 1 + X 2) + (X 0 + X 1 + X 2 + X 3) * X 4 := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, Finset.filter_congr fun T _ => isSpanningTree_kite_iff T]
  refine (Finset.sum_map _ ⟨compl, compl_injective⟩ fun S => ∏ e ∈ S, X e).symm.trans ?_
  rw [show (({T : Finset (Fin 5) | T.card = 3 ∧ T ≠ {0, 3, 4} ∧ T ≠ {1, 2, 4}} :
      Finset (Finset (Fin 5))).map ⟨compl, compl_injective⟩) = {{3, 4}, {2, 4}, {1, 4}, {0, 4},
        {2, 3}, {1, 3}, {0, 2}, {0, 1}} by decide]
  simp +decide [Finset.sum_insert, Finset.prod_insert]
  ring

/-!

## C. Spanning 2-forests

-/

/-- A set of propagators of the kite is a spanning 2-forest exactly when it has two
propagators. -/
lemma isSpanningTwoForest_kite_iff (F : Finset (Fin 5)) :
    kite.IsSpanningTwoForest F ↔ F.card = 2 := by
  refine ⟨fun h => by simpa using h.card_add_two, fun h => ?_⟩
  obtain ⟨c, hc, hT⟩ : ∃ c ∉ F, kite.IsSpanningTree (insert c F : Finset (Fin 5)) := by
    simp only [isSpanningTree_kite_iff_connected]
    revert F
    decide
  simpa [hc] using hT.isSpanningTwoForest_diff_singleton (e := c) (by simp)

/-- In a spanning 2-forest of the kite, the two vertices not joined by the diagonal are
connected exactly when the spanning 2-forest is one of the two paths between them around the
square. -/
lemma reachable_toSimpleGraph_kite_zero_two_iff {F : Finset (Fin 5)}
    (hF : kite.IsSpanningTwoForest F) :
    (kite.toSimpleGraph F).Reachable 0 2 ↔ F = {0, 1} ∨ F = {2, 3} := by
  rw [isSpanningTwoForest_kite_iff] at hF
  revert F
  decide

end FeynmanGraph
