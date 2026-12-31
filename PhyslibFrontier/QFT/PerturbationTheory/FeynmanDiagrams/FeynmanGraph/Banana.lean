/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.FirstSymanzikPolynomial
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTwoForest
/-!

# Banana graphs

## i. Overview

Two vertices joined by parallel propagators give the banana family of two-point diagrams.
The bubble has two propagators and the sunrise has three. Each spanning tree keeps just
one propagator, whereas a spanning 2-forest must cut all of them. We label propagators by
an arbitrary finite type so that no ordering enters the polynomial formulas.

## ii. Key results

- `FeynmanGraph.loopNumber_banana` : the loop number counts all but one propagator.
- `FeynmanGraph.firstSymanzikPolynomial_banana` : the sum of products omitting one parameter.
- `FeynmanGraph.firstSymanzikPolynomial_banana_three` : the sunrise quadratic.

## iii. Table of contents

- A. Parallel propagators and spanning trees
- B. Two-forests and loop number
- C. The first Symanzik polynomial

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (27), spanning tree
  and spanning forest expansions. <https://arxiv.org/pdf/1002.3458#page=10>.
  [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

/-!

## A. Parallel propagators and spanning trees

-/

/-- The banana graph with two vertices and one parallel propagator for each label in `E`. -/
def banana (E : Type*) : FeynmanGraph (Fin 2) E where
  ends _ := s(0, 1)

variable {E : Type*}

lemma banana_ends (e : E) : (banana E).ends e = s(0, 1) := rfl

/-- Any nonempty set of banana propagators connects the two vertices. -/
lemma connected_toSimpleGraph_banana {T : Set E} (h : T.Nonempty) :
    ((banana E).toSimpleGraph T).Connected := by
  obtain ⟨e, he⟩ := h
  have ha : ((banana E).toSimpleGraph T).Adj 0 1 :=
    (toSimpleGraph_adj _ _).mpr ⟨⟨e, he, rfl⟩, by decide⟩
  constructor
  intro i j
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.rfl
  · exact ha.reachable
  · exact ha.symm.reachable
  · exact SimpleGraph.Reachable.rfl

/-- A banana graph with at least one propagator is connected. -/
lemma isConnected_banana [Nonempty E] : (banana E).IsConnected :=
  connected_toSimpleGraph_banana Set.univ_nonempty

variable [Fintype E]

/-- Each spanning tree of a banana graph consists of a single propagator. -/
lemma isSpanningTree_banana_iff (T : Finset E) :
    (banana E).IsSpanningTree T ↔ T.card = 1 := by
  constructor
  · intro h
    simpa using h.card_add_one
  intro h
  apply IsSpanningTree.of_connected_of_ncard_add_one
  · exact connected_toSimpleGraph_banana (Finset.coe_nonempty.mpr
      (Finset.card_pos.mp (by omega)))
  · simp [h]

open Classical in
lemma filter_isSpanningTree_banana :
    ({T : Finset E | (banana E).IsSpanningTree (T : Set E)} : Finset (Finset E)) =
      Finset.univ.map ⟨fun e => {e}, fun _ _ h => Finset.singleton_inj.mp h⟩ := by
  ext T
  simp [isSpanningTree_banana_iff, Finset.card_eq_one, eq_comm]
  rfl

/-!

## B. Two-forests and loop number

-/

/-- The unique spanning 2-forest of a banana graph cuts every propagator. -/
lemma isSpanningTwoForest_banana_iff [Nonempty E] (F : Finset E) :
    (banana E).IsSpanningTwoForest F ↔ F = ∅ := by
  constructor
  · intro h
    simpa using h.card_add_two
  rintro rfl
  obtain ⟨S, hS⟩ := (isConnected_banana (E := E)).exists_isSpanningTwoForest
  have hs : S.ncard = 0 := by simpa using hS.ncard_add_two
  simpa [(Set.ncard_eq_zero S.toFinite).mp hs] using hS

/-- A banana graph has one fewer loop than propagators. -/
lemma loopNumber_banana [Nonempty E] : (banana E).loopNumber = Fintype.card E - 1 := by
  have h := (isConnected_banana (E := E)).loopNumber_add_card
  rw [Fintype.card_fin] at h
  omega

/-- The sunrise graph has two loops. -/
lemma loopNumber_banana_three : (banana (Fin 3)).loopNumber = 2 := by
  simp [loopNumber_banana]

/-!

## C. The first Symanzik polynomial

-/

/-- Each term of the first Symanzik polynomial of a banana graph omits one parameter. -/
lemma firstSymanzikPolynomial_banana [DecidableEq E] :
    (banana E).firstSymanzikPolynomial = ∑ e : E, ∏ f ∈ ({e} : Finset E)ᶜ, X f := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, filter_isSpanningTree_banana, Finset.sum_map]
  rfl

/-- The first Symanzik polynomial of the sunrise is the sum of all pairwise products
of the three Feynman parameters. -/
lemma firstSymanzikPolynomial_banana_three :
    (banana (Fin 3)).firstSymanzikPolynomial = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
  rw [firstSymanzikPolynomial_banana, Fin.sum_univ_three,
    show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide,
    show ({1} : Finset (Fin 3))ᶜ = {0, 2} by decide,
    show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide]
  simp +decide [Finset.prod_insert]
  ring

/-- The first Symanzik polynomial of a banana graph evaluates to the product of the
Feynman parameters times the sum of their reciprocals. -/
lemma eval_firstSymanzikPolynomial_banana {x : E → ℝ} (hx : ∀ e, x e ≠ 0) :
    eval x (banana E).firstSymanzikPolynomial = (∏ e, x e) * ∑ e, (x e)⁻¹ := by
  classical
  rw [firstSymanzikPolynomial_banana, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [map_prod, eval_X]
  rw [← Finset.prod_mul_prod_compl ({e} : Finset E) x, Finset.prod_singleton,
    mul_comm (x e), mul_assoc, mul_inv_cancel₀ (hx e), mul_one]

end FeynmanGraph
