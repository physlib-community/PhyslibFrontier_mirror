/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Banana
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kite
/-!

# The Kirchhoff polynomial of a Feynman graph

## i. Overview

The Kirchhoff polynomial weights each spanning tree by the product of its edge parameters.
The first Symanzik polynomial uses the complementary edges instead. Inverting all parameters
and multiplying by their product exchanges the two polynomials. This relates the polynomial
in the matrix-tree theorem to the one in the parametric Feynman integral.

## ii. Key results

- `FeynmanGraph.kirchhoffPolynomial` : the generating polynomial for spanning trees.
- `FeynmanGraph.eval_firstSymanzikPolynomial_eq_prod_mul_eval_kirchhoffPolynomial` : the
  reciprocal substitution for nonzero parameters.
- `FeynmanGraph.kirchhoffPolynomial_kite` : the cubic for the two-loop kite.

## iii. Table of contents

- A. Spanning tree expansion
- B. Reciprocal substitution
- C. The kite
- D. Banana graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 5, eqs. (33)–(34).
  <https://arxiv.org/pdf/1002.3458#page=12>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E : Type*} [Fintype E] {G : FeynmanGraph V E}

/-!

## A. Spanning tree expansion

-/

variable (G) in
open Classical in
/-- The Kirchhoff polynomial of a Feynman graph, the sum over spanning trees of the product
of the Feynman parameters on each tree. -/
noncomputable def kirchhoffPolynomial : MvPolynomial E ℝ :=
  ∑ T ∈ {T : Finset E | G.IsSpanningTree T}, ∏ e ∈ T, X e

lemma kirchhoffPolynomial_eq_sum
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)] :
    G.kirchhoffPolynomial =
      ∑ T ∈ {T : Finset E | G.IsSpanningTree (T : Set E)}, ∏ e ∈ T, X e := by
  classical
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl

/-- The Kirchhoff polynomial is homogeneous of degree one less than the number of vertices. -/
lemma kirchhoffPolynomial_isHomogeneous [Fintype V] :
    G.kirchhoffPolynomial.IsHomogeneous (Fintype.card V - 1) := by
  classical
  refine IsHomogeneous.sum _ _ _ fun T hT => ?_
  rw [← (Finset.mem_filter.mp hT).2.card_add_one, Nat.add_sub_cancel, Finset.card_eq_sum_ones]
  exact IsHomogeneous.prod _ _ _ fun e _ => isHomogeneous_X ℝ e

/-- Each Feynman parameter occurs at most linearly in the Kirchhoff polynomial. -/
lemma degreeOf_kirchhoffPolynomial_le_one (e : E) :
    G.kirchhoffPolynomial.degreeOf e ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ => ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [degreeOf_X, Finset.sum_ite_eq]
  split_ifs <;> simp

/-!

## B. Reciprocal substitution

-/

/-- Inverting edge parameters in the Kirchhoff polynomial and multiplying by their
original product gives the first Symanzik polynomial. -/
lemma eval_firstSymanzikPolynomial_eq_prod_mul_eval_kirchhoffPolynomial {x : E → ℝ}
    (hx : ∀ e, x e ≠ 0) :
    eval x G.firstSymanzikPolynomial =
      (∏ e, x e) * eval (fun e => (x e)⁻¹) G.kirchhoffPolynomial := by
  classical
  rw [firstSymanzikPolynomial_eq_sum, kirchhoffPolynomial_eq_sum, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_prod, eval_X, Finset.prod_inv_distrib]
  rw [← Finset.prod_compl_mul_prod T x, mul_assoc,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun e _ => hx e), mul_one]

/-- Inverting edge parameters in the first Symanzik polynomial and multiplying by
their original product gives the Kirchhoff polynomial. -/
lemma eval_kirchhoffPolynomial_eq_prod_mul_eval_firstSymanzikPolynomial {x : E → ℝ}
    (hx : ∀ e, x e ≠ 0) :
    eval x G.kirchhoffPolynomial =
      (∏ e, x e) * eval (fun e => (x e)⁻¹) G.firstSymanzikPolynomial := by
  rw [eval_firstSymanzikPolynomial_eq_prod_mul_eval_kirchhoffPolynomial
    (fun e => inv_ne_zero (hx e)), Finset.prod_inv_distrib, ← mul_assoc,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun e _ => hx e), one_mul]
  simp

/-- At unit edge weights the Kirchhoff polynomial counts spanning trees. -/
lemma eval_one_kirchhoffPolynomial
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)] :
    eval (fun _ => 1) G.kirchhoffPolynomial =
      ((Finset.univ.filter fun T : Finset E => G.IsSpanningTree (T : Set E)).card : ℝ) := by
  rw [eval_kirchhoffPolynomial_eq_prod_mul_eval_firstSymanzikPolynomial (fun _ => one_ne_zero)]
  simpa using (eval_one_firstSymanzikPolynomial (G := G))

/-!

## C. The kite

-/

/-- The Kirchhoff polynomial of the kite splits into contributions from spanning trees
with and without the diagonal propagator. -/
lemma kirchhoffPolynomial_kite :
    kite.kirchhoffPolynomial =
      X 4 * (X 0 + X 3) * (X 1 + X 2) +
      X 0 * X 3 * (X 1 + X 2) + X 1 * X 2 * (X 0 + X 3) := by
  classical
  rw [kirchhoffPolynomial_eq_sum, Finset.filter_congr fun T _ => isSpanningTree_kite_iff T]
  rw [show ({T : Finset (Fin 5) | T.card = 3 ∧ T ≠ {0, 3, 4} ∧ T ≠ {1, 2, 4}} :
      Finset (Finset (Fin 5))) = {{0, 1, 4}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4},
        {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} by decide]
  simp +decide [Finset.sum_insert, Finset.prod_insert]
  ring

/-!

## D. Banana graphs

-/

/-- The Kirchhoff polynomial of a banana graph is the sum of all its parameters. -/
lemma kirchhoffPolynomial_banana : (banana E).kirchhoffPolynomial = ∑ e : E, X e := by
  classical
  rw [kirchhoffPolynomial_eq_sum, filter_isSpanningTree_banana, Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ => Finset.prod_singleton (f := fun f => X f) e

end FeynmanGraph
