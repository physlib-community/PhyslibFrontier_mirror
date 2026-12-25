/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
/-!

# The first Symanzik polynomial

## i. Overview

After Feynman parametrisation, each propagator of a Feynman integral carries a Feynman
parameter. The integrand then depends on the Feynman graph through two polynomials in the
Feynman parameters, the first and second Symanzik polynomials.

In this module we define the first Symanzik polynomial. It is the sum over the spanning trees of
the Feynman graph of the product of the Feynman parameters of the internal edges outside the
spanning tree. We show the properties used in evaluating Feynman integrals. It is homogeneous of
degree the loop number, and it is linear in each Feynman parameter. For a connected Feynman
graph, it is positive when all the Feynman parameters are positive. For a Feynman graph which
is not connected, it is zero.

## ii. Key results

- `FeynmanGraph.firstSymanzikPolynomial` : the first Symanzik polynomial of a Feynman graph.
- `FeynmanGraph.firstSymanzikPolynomial_isHomogeneous` : it is homogeneous of degree the loop
  number.
- `FeynmanGraph.degreeOf_firstSymanzikPolynomial_le_one` : it is linear in each Feynman
  parameter.
- `FeynmanGraph.IsConnected.eval_firstSymanzikPolynomial_pos` : for a connected Feynman graph,
  it is positive for positive Feynman parameters.
- `FeynmanGraph.firstSymanzikPolynomial_ne_zero_iff` : it is nonzero exactly for connected
  Feynman graphs.

## iii. Table of contents

- A. The first Symanzik polynomial
- B. Degrees in the Feynman parameters
- C. Positivity

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (27), the first Symanzik
  polynomial as a sum over spanning trees, with its degrees in the Feynman parameters.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 3, the positivity of the first
  Symanzik polynomial inside the integration region.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S3>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E : Type*} [Fintype E] {G : FeynmanGraph V E}

/-!

## A. The first Symanzik polynomial

-/

variable (G) in
open Classical in
/-- The first Symanzik polynomial of a Feynman graph, a polynomial in the Feynman parameters
of the internal edges. It is the sum over the spanning trees of the product of the Feynman
parameters of the internal edges outside the spanning tree. -/
noncomputable def firstSymanzikPolynomial : MvPolynomial E ℝ :=
  ∑ T ∈ {T : Finset E | G.IsSpanningTree T}, ∏ e ∈ Tᶜ, X e

/-!

## B. Degrees in the Feynman parameters

-/

/-- The first Symanzik polynomial is homogeneous in the Feynman parameters, of degree the loop
number. -/
lemma firstSymanzikPolynomial_isHomogeneous [Fintype V] :
    G.firstSymanzikPolynomial.IsHomogeneous G.loopNumber := by
  classical
  refine IsHomogeneous.sum _ _ _ fun T hT => ?_
  rw [← (Finset.mem_filter.mp hT).2.card_compl, Finset.card_eq_sum_ones]
  exact IsHomogeneous.prod _ _ _ fun e _ => isHomogeneous_X ℝ e

/-- The first Symanzik polynomial is linear in each Feynman parameter. -/
lemma degreeOf_firstSymanzikPolynomial_le_one (e : E) :
    G.firstSymanzikPolynomial.degreeOf e ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ => ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [degreeOf_X, Finset.sum_ite_eq]
  split_ifs <;> simp

/-!

## C. Positivity

-/

/-- The first Symanzik polynomial of a connected Feynman graph is positive when all the Feynman
parameters are positive. -/
lemma IsConnected.eval_firstSymanzikPolynomial_pos (hG : G.IsConnected) {x : E → ℝ}
    (hx : ∀ e, 0 < x e) : 0 < eval x G.firstSymanzikPolynomial := by
  classical
  obtain ⟨T, hT⟩ := hG.exists_isSpanningTree
  rw [firstSymanzikPolynomial, map_sum]
  simp only [map_prod, eval_X]
  exact Finset.sum_pos' (fun S _ => Finset.prod_nonneg fun e _ => (hx e).le)
    ⟨T.toFinset, by simpa using hT, Finset.prod_pos fun e _ => hx e⟩

/-- The first Symanzik polynomial is nonzero exactly when the Feynman graph is connected. -/
lemma firstSymanzikPolynomial_ne_zero_iff : G.firstSymanzikPolynomial ≠ 0 ↔ G.IsConnected := by
  classical
  refine ⟨fun h => ?_, fun hG h => ?_⟩
  · obtain ⟨T, hT, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (Finset.mem_filter.mp hT).2.isConnected
  · have hpos := hG.eval_firstSymanzikPolynomial_pos (x := fun _ => 1) fun _ => one_pos
    simp [h] at hpos

end FeynmanGraph
