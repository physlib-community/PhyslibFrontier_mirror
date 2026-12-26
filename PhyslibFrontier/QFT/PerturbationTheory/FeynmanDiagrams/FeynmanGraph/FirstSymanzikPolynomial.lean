/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.IsSpanningTree
public import Mathlib.Algebra.MvPolynomial.Basic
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
is not connected, it is zero. Every monomial has coefficient one. Setting all Feynman parameters
to one counts the spanning trees. For a connected tree-level Feynman graph it is one. For a
one-loop Feynman graph it is the sum of the Feynman parameters of the internal edges whose
removal leaves a spanning tree.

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
- `FeynmanGraph.coeff_firstSymanzikPolynomial_eq_zero_or_one` : every coefficient is zero or one.
- `FeynmanGraph.eval_one_firstSymanzikPolynomial` : evaluating at all Feynman parameters equal
  to one counts the spanning trees.
- `FeynmanGraph.IsConnected.firstSymanzikPolynomial_eq_one_of_loopNumber_eq_zero` : for a
  connected tree-level Feynman graph, the first Symanzik polynomial is one.
- `FeynmanGraph.firstSymanzikPolynomial_eq_sum_X_of_loopNumber_eq_one` : for a one-loop Feynman
  graph, it is the sum of the Feynman parameters of the internal edges whose removal leaves a
  spanning tree.

## iii. Table of contents

- A. The first Symanzik polynomial
- B. Degrees in the Feynman parameters
- C. Positivity
- D. Coefficients and spanning-tree count
- E. Tree-level and one-loop Feynman graphs

## iv. References

* K. Symanzik, Dispersion relations and vertex properties in perturbation theory, Prog. Theor.
  Phys. 20 (1958), 690–702, section 2, parametric representation of Feynman integrals and the
  first Symanzik polynomial. <https://doi.org/10.1143/PTP.20.690>. [ref: symanzik_1958]
* N. Nakanishi, Graph Theory and Feynman Integrals, Gordon and Breach (1971), chapter 2,
  section 7, spanning-tree formulation of the first Symanzik polynomial. [ref: nakanishi_1971]
* Bogner and Weinzierl, Feynman graph polynomials, section 2, each monomial of the first Symanzik
  polynomial has coefficient `+1`.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S2>. [ref: bogner_weinzierl_2010]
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
of the internal edges (Symanzik 1958; Nakanishi 1971). It is the sum over the spanning trees of
the product of the Feynman parameters of the internal edges outside the spanning tree. -/
noncomputable def firstSymanzikPolynomial : MvPolynomial E ℝ :=
  ∑ T ∈ {T : Finset E | G.IsSpanningTree T}, ∏ e ∈ Tᶜ, X e

/-- The first Symanzik polynomial is the sum over spanning trees of the product of Feynman
parameters of the internal edges outside each spanning tree. -/
lemma firstSymanzikPolynomial_eq_sum [DecidableEq E]
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)] :
    G.firstSymanzikPolynomial =
      ∑ T ∈ {T : Finset E | G.IsSpanningTree (T : Set E)}, ∏ e ∈ Tᶜ, X e := by
  classical
  rw [firstSymanzikPolynomial]
  refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun T _ => ?_
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext e
  simp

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

/-- The first Symanzik polynomial is nonnegative when all the Feynman parameters are
nonnegative. -/
lemma eval_firstSymanzikPolynomial_nonneg {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ eval x G.firstSymanzikPolynomial := by
  classical
  rw [firstSymanzikPolynomial, map_sum]
  exact Finset.sum_nonneg fun S _ => by
    rw [map_prod]
    exact Finset.prod_nonneg fun e _ => by simpa using hx e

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

/-- The first Symanzik polynomial of a disconnected Feynman graph vanishes. -/
lemma firstSymanzikPolynomial_eq_zero_of_not_isConnected (hG : ¬ G.IsConnected) :
    G.firstSymanzikPolynomial = 0 :=
  not_ne_iff.mp (mt firstSymanzikPolynomial_ne_zero_iff.mp hG)

/-!

## D. Coefficients and spanning-tree count

-/

private lemma coeff_firstSymanzikPolynomial_eq_ite (d : E →₀ ℕ) :
    open Classical in
    G.firstSymanzikPolynomial.coeff d =
      if G.IsSpanningTree {e : E | d e = 0} ∧ ∀ e, d e ≤ 1 then 1 else 0 := by
  classical
  have hprod (S : Finset E) :
      ∏ e ∈ S, (X e : MvPolynomial E ℝ) = monomial (∑ e ∈ S, Finsupp.single e 1) 1 :=
    (monomial_sum_one S fun e => Finsupp.single e 1).symm
  have hchar (T : Finset E) :
      d = ∑ e ∈ Tᶜ, Finsupp.single e 1 ↔ (T : Set E) = {e : E | d e = 0} ∧ ∀ e, d e ≤ 1 := by
    have heval (e : E) : (∑ i ∈ Tᶜ, Finsupp.single i 1) e = if e ∉ T then 1 else 0 := by
      simp [Finset.mem_compl, Finsupp.single_apply]
    simp only [Finsupp.ext_iff, Set.ext_iff, Finset.mem_coe, Set.mem_ofPred_eq, heval]
    exact ⟨fun h => ⟨fun e => by by_cases he : e ∈ T <;> simp [h e, he],
      fun e => by rw [h e]; split_ifs <;> omega⟩,
      fun ⟨hT, hle⟩ e => by
        have h1 := hT e
        have h2 := hle e
        by_cases he : e ∈ T
        · simp [he, h1.mp he]
        · simp only [he, not_false_eq_true, ↓reduceIte]
          have hne : d e ≠ 0 := mt h1.mpr he
          omega⟩
  rw [firstSymanzikPolynomial, coeff_sum]
  simp_rw [hprod, coeff_monomial, hchar]
  split_ifs with h
  · obtain ⟨htree, hle⟩ := h
    let T₀ : Finset E := Finset.univ.filter fun e => d e = 0
    have hT₀ : (T₀ : Set E) = {e : E | d e = 0} := by ext e; simp [T₀]
    rw [Finset.sum_eq_single T₀]
    · simp [hT₀, hle]
    · intro S _ hST
      exact ite_eq_right fun hS => hST (Finset.coe_injective (hS.1.trans hT₀.symm))
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀.symm ▸ htree⟩) hnot
  · exact Finset.sum_eq_zero fun T hT => ite_eq_right fun ⟨hTeq, hle⟩ =>
      h ⟨hTeq ▸ (Finset.mem_filter.mp hT).2, hle⟩

/-- A monomial has coefficient one in the first Symanzik polynomial exactly when each Feynman
parameter appears with exponent at most one and the edges with exponent zero form a spanning
tree. -/
lemma coeff_firstSymanzikPolynomial_eq_one_iff (d : E →₀ ℕ) :
    G.firstSymanzikPolynomial.coeff d = 1 ↔
      G.IsSpanningTree {e : E | d e = 0} ∧ ∀ e, d e ≤ 1 := by
  classical
  rw [coeff_firstSymanzikPolynomial_eq_ite]
  split_ifs with h <;> simp [h]

/-- Every coefficient of the first Symanzik polynomial is either zero or one. -/
lemma coeff_firstSymanzikPolynomial_eq_zero_or_one (d : E →₀ ℕ) :
    G.firstSymanzikPolynomial.coeff d = 0 ∨ G.firstSymanzikPolynomial.coeff d = 1 := by
  classical
  rw [coeff_firstSymanzikPolynomial_eq_ite]
  split_ifs <;> simp

/-- Evaluating the first Symanzik polynomial with all Feynman parameters equal to one counts the
spanning trees of the Feynman graph. -/
lemma eval_one_firstSymanzikPolynomial
    [DecidablePred fun T : Finset E => G.IsSpanningTree (T : Set E)] :
    eval (fun _ => 1) G.firstSymanzikPolynomial =
      ((Finset.univ.filter fun T : Finset E => G.IsSpanningTree (T : Set E)).card : ℝ) := by
  classical
  rw [firstSymanzikPolynomial, map_sum]
  simp only [map_prod, eval_X, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-!

## E. Tree-level and one-loop Feynman graphs

-/

/-- The first Symanzik polynomial of a connected tree-level Feynman graph is one. -/
lemma IsConnected.firstSymanzikPolynomial_eq_one_of_loopNumber_eq_zero [Fintype V]
    (hG : G.IsConnected) (hL : G.loopNumber = 0) : G.firstSymanzikPolynomial = 1 := by
  classical
  obtain ⟨T₀, hT₀⟩ := hG.exists_isSpanningTree
  have hT₀' : G.IsSpanningTree (T₀.toFinset : Set E) := by simpa using hT₀
  have huniv : G.IsSpanningTree ((Finset.univ : Finset E) : Set E) :=
    hT₀'.eq_univ_of_loopNumber_eq_zero hL ▸ hT₀'
  rw [firstSymanzikPolynomial, Finset.sum_eq_single Finset.univ]
  · simp
  · intro T hT hne
    exact absurd ((Finset.mem_filter.mp hT).2.eq_univ_of_loopNumber_eq_zero hL) hne
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Finset.univ : Finset E), huniv⟩) hnot

/-- The first Symanzik polynomial of a one-loop Feynman graph is the sum of the Feynman
parameters of the internal edges whose removal leaves a spanning tree. -/
lemma firstSymanzikPolynomial_eq_sum_X_of_loopNumber_eq_one [Fintype V]
    [DecidablePred fun e : E => G.IsSpanningTree ({e}ᶜ : Set E)] (hL : G.loopNumber = 1) :
    G.firstSymanzikPolynomial =
      ∑ e ∈ {e : E | G.IsSpanningTree ({e}ᶜ : Set E)}, X e := by
  classical
  rw [firstSymanzikPolynomial]
  symm
  refine Finset.sum_nbij (fun e : E => ({e}ᶜ : Finset E)) ?_ ?_ ?_ ?_
  · intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa using (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ heq
    exact Finset.singleton_injective (compl_injective heq)
  · intro T hT
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hT).2.exists_compl_eq_singleton_of_loopNumber_eq_one hL
    have hTeq : T = {e}ᶜ := by rw [← compl_compl T, he]
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, hTeq.symm⟩
    have htree := (Finset.mem_filter.mp hT).2
    simpa [hTeq] using htree
  · intro e _
    rw [compl_compl, Finset.prod_singleton]

/-- When removing any internal edge of a one-loop Feynman graph leaves a spanning tree, the first
Symanzik polynomial is the sum of all Feynman parameters. -/
lemma firstSymanzikPolynomial_eq_sum_X_of_forall_isSpanningTree_compl [Fintype V]
    (hL : G.loopNumber = 1) (h : ∀ e : E, G.IsSpanningTree ({e}ᶜ : Set E)) :
    G.firstSymanzikPolynomial = ∑ e : E, X e := by
  classical
  rw [firstSymanzikPolynomial_eq_sum_X_of_loopNumber_eq_one hL]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp [h e]

end FeynmanGraph
