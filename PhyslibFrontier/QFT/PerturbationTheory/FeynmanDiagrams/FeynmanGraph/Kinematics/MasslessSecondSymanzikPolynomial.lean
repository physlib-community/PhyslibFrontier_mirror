/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.IsEuclidean
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Banana
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kite
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!

# The massless second Symanzik polynomial

## i. Overview

For a Feynman graph whose internal propagators are all massless, the second Symanzik polynomial
depends only on the external momenta flowing into the vertices. It is a sum over the spanning
2-forests of the graph. Each spanning 2-forest contributes minus its cut momentum squared times
the product of the Feynman parameters of the internal edges outside the spanning 2-forest.
Following Bogner and Weinzierl, we work in units where the arbitrary mass scale is one.

In this module we define `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial`. We prove that
it vanishes for zero external momenta and for graphs with at most one vertex, and that it is
invariant under simultaneous Lorentz transformations of the external momenta. We also show that
it is homogeneous of degree the loop number plus one for a connected Feynman graph, linear in
each Feynman parameter, and nonnegative in the Euclidean region. Finally we compute it for
one-loop cycles and for the two-loop kite, the two-loop two-point graph of Bogner and
Weinzierl's Fig. 4.

## ii. Key results

- `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial` : the massless second Symanzik
  polynomial of a Feynman graph.
- `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial_lorentz_smul` : the massless second
  Symanzik polynomial is invariant under simultaneous Lorentz transformations of all external
  momenta.
- `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial_isHomogeneous` : for a connected
  Feynman graph, the massless second Symanzik polynomial is homogeneous of degree the loop number
  plus one.
- `FeynmanGraph.Kinematics.degreeOf_masslessSecondSymanzikPolynomial_le_one` : the massless second
  Symanzik polynomial is linear in each Feynman parameter.
- `FeynmanGraph.Kinematics.eval_masslessSecondSymanzikPolynomial_nonneg` : in the Euclidean
  region, the massless second Symanzik polynomial is nonnegative for nonnegative Feynman
  parameters.
- `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial_of_kite` : the massless second
  Symanzik polynomial of the two-loop kite, with external momentum at two opposite vertices.

## iii. Table of contents

- A. The massless second Symanzik polynomial
- B. Degrees in the Feynman parameters
- C. Nonnegativity in the Euclidean region
- D. Terminal forms and tree-level graphs
- E. One-loop cycles and the bubble
- F. The kite
- G. Banana graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, terminal forms after eq. (65).
  <https://arxiv.org/pdf/1002.3458#page=20>. [ref: bogner_weinzierl_2010]
* K. Symanzik, Dispersion relations and vertex properties in perturbation theory, Prog. Theor.
  Phys. 20 (1958), 690–702, section 2, parametric representation of Feynman integrals and the
  Symanzik polynomials. <https://doi.org/10.1143/PTP.20.690>. [ref: symanzik_1958]
* N. Nakanishi, Graph Theory and Feynman Integrals, Gordon and Breach (1971), chapter 2,
  section 7-2, spanning 2-forest formulation of the second Symanzik polynomial.
  [ref: nakanishi_1971]
* Bogner and Weinzierl, Feynman graph polynomials, section 3, positivity of the second Symanzik
  polynomial in the Euclidean region.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S3>. [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (31), the massless second
  Symanzik polynomial as a sum over spanning 2-forests and its degrees in the Feynman parameters.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 4, Fig. 4 and eq. (32), the massless
  second Symanzik polynomial of the two-loop two-point graph.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. The massless second Symanzik polynomial

-/

variable (K) in
open Classical in
/-- The massless second Symanzik polynomial of a Feynman graph, a polynomial in the Feynman
parameters of the internal edges (Symanzik 1958; Nakanishi 1971). It is the sum over spanning
2-forests of minus the cut momentum squared times the product of the Feynman parameters of the
internal edges outside the spanning 2-forest. We work in units where the mass scale is one. -/
noncomputable def masslessSecondSymanzikPolynomial [Fintype V] [Fintype E] :
    MvPolynomial E ℝ :=
  ∑ F ∈ {F : Finset E | K.IsSpanningTwoForest F},
    C (-K.twoForestMomentumSquared F) * ∏ e ∈ Fᶜ, X e

/-- The massless second Symanzik polynomial written as a sum over the spanning 2-forests of the
Feynman graph. -/
lemma masslessSecondSymanzikPolynomial_eq_sum [Fintype V] [Fintype E] [DecidableEq E]
    [DecidablePred fun F : Finset E => K.IsSpanningTwoForest (F : Set E)] :
    K.masslessSecondSymanzikPolynomial =
      ∑ F ∈ {F : Finset E | K.IsSpanningTwoForest (F : Set E)},
        C (-K.twoForestMomentumSquared F) * ∏ e ∈ Fᶜ, X e := by
  classical
  rw [masslessSecondSymanzikPolynomial]
  refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun F _ => ?_
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext e
  simp

/-- When all external momenta vanish, the massless second Symanzik polynomial vanishes. -/
lemma masslessSecondSymanzikPolynomial_eq_zero_of_externalMomentum_eq_zero [Fintype V] [Fintype E]
    (hp : K.externalMomentum = 0) :
    K.masslessSecondSymanzikPolynomial = 0 := by
  classical
  simp [masslessSecondSymanzikPolynomial,
    K.twoForestMomentumSquared_eq_zero_of_externalMomentum_eq_zero _ hp]

/-- For a Feynman graph with at most one vertex, the massless second Symanzik polynomial
vanishes. -/
lemma masslessSecondSymanzikPolynomial_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    [Fintype E] :
    K.masslessSecondSymanzikPolynomial = 0 := by
  classical
  rw [masslessSecondSymanzikPolynomial]
  refine Finset.sum_eq_zero fun F hF => ?_
  exact absurd (Finset.mem_filter.mp hF).2.nontrivial (not_nontrivial _)

/-- The massless second Symanzik polynomial is invariant under simultaneous Lorentz
transformations of all external momenta. -/
lemma masslessSecondSymanzikPolynomial_lorentz_smul [Fintype V] [Fintype E]
    (Λ : LorentzGroup d) :
    masslessSecondSymanzikPolynomial
        { K with externalMomentum := fun v => Λ • K.externalMomentum v } =
      K.masslessSecondSymanzikPolynomial := by
  classical
  simp only [masslessSecondSymanzikPolynomial, twoForestMomentumSquared_lorentz_smul]

/-!

## B. Degrees in the Feynman parameters

-/

/-- For a connected Feynman graph, the massless second Symanzik polynomial is homogeneous in the
Feynman parameters, of degree the loop number plus one. -/
lemma masslessSecondSymanzikPolynomial_isHomogeneous [Fintype V] [Fintype E]
    (hK : K.IsConnected) :
    K.masslessSecondSymanzikPolynomial.IsHomogeneous (K.loopNumber + 1) := by
  classical
  refine IsHomogeneous.sum _ _ _ fun F hF => ?_
  simpa using (isHomogeneous_C E (-K.twoForestMomentumSquared F)).mul
    (by
      rw [← (Finset.mem_filter.mp hF).2.card_compl hK, Finset.card_eq_sum_ones]
      exact IsHomogeneous.prod _ _ _ fun e _ => isHomogeneous_X ℝ e)

/-- The massless second Symanzik polynomial is linear in each Feynman parameter. -/
lemma degreeOf_masslessSecondSymanzikPolynomial_le_one [Fintype V] [Fintype E] (e : E) :
    K.masslessSecondSymanzikPolynomial.degreeOf e ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun F _ => ?_)
  refine (degreeOf_mul_le e _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [degreeOf_X, Finset.sum_ite_eq]
  split_ifs <;> simp

/-!

## C. Nonnegativity in the Euclidean region

-/

/-- In the Euclidean region, the massless second Symanzik polynomial is nonnegative for nonnegative
Feynman parameters. -/
lemma eval_masslessSecondSymanzikPolynomial_nonneg [Fintype V] [Fintype E]
    (hK : K.IsEuclidean) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ eval x K.masslessSecondSymanzikPolynomial := by
  classical
  rw [masslessSecondSymanzikPolynomial, map_sum]
  refine Finset.sum_nonneg fun F hF => ?_
  rw [map_mul, eval_C, map_prod]
  refine mul_nonneg (neg_nonneg.mpr (hK F (Finset.mem_filter.mp hF).2)) ?_
  exact Finset.prod_nonneg fun e _ => by simpa using hx e

/-!

## D. Terminal forms and tree-level graphs

-/

/-- In terminal form the massless second Symanzik polynomial is the product of the
self-loop parameters times the sum of the single-cut contributions from the tree. -/
lemma masslessSecondSymanzikPolynomial_of_isTerminalForm [Fintype V] [Fintype E]
    [DecidableEq E] {T : Finset E} (h : K.IsTerminalForm T) :
    K.masslessSecondSymanzikPolynomial =
      (∏ f ∈ Tᶜ, X f) * ∑ e ∈ T, C (-K.twoForestMomentumSquared (T.erase e)) * X e := by
  classical
  rw [masslessSecondSymanzikPolynomial_eq_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun e _ => T.erase e) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.isSpanningTwoForest_erase he⟩
  · intro e he f _ hef
    by_contra hne
    have hmem : e ∈ T.erase f := Finset.mem_erase.mpr ⟨hne, he⟩
    rw [← hef] at hmem
    exact Finset.notMem_erase _ _ hmem
  · intro F hf
    obtain ⟨e, he, rfl⟩ := h.exists_erase (Finset.mem_filter.mp hf).2
    exact ⟨e, he, rfl⟩
  · intro e he
    have hc : (T.erase e)ᶜ = insert e Tᶜ := by
      ext f
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    rw [hc, Finset.prod_insert (by simpa using he)]
    ac_rfl

/-- At tree level each edge contributes minus its cut momentum squared times its
Feynman parameter to the massless second Symanzik polynomial. -/
lemma masslessSecondSymanzikPolynomial_of_loopNumber_eq_zero [Fintype V] [Fintype E]
    (hG : K.IsConnected) (hL : K.loopNumber = 0) :
    K.masslessSecondSymanzikPolynomial =
      ∑ e : E, C (-K.twoForestMomentumSquared ({e}ᶜ : Set E)) * X e := by
  classical
  have h : K.IsTerminalForm (↑(Finset.univ : Finset E)) := by
    rw [Finset.coe_univ]
    exact hG.isTerminalForm_univ_of_loopNumber_eq_zero hL
  rw [masslessSecondSymanzikPolynomial_of_isTerminalForm h]
  simp [Finset.coe_erase, Set.compl_eq_univ_sdiff]

/-!

## E. One-loop cycles and the bubble

-/

open scoped Lorentz.Vector

variable {n : ℕ} [NeZero n] {K : Kinematics (Fin n) (Fin n) d}

/-- The massless second Symanzik polynomial of a cycle sums the products of pairs of
Feynman parameters weighted by minus the squared momentum across each cut. -/
lemma masslessSecondSymanzikPolynomial_of_cycle (h : K.toFeynmanGraph = cycle n) :
    K.masslessSecondSymanzikPolynomial =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        C (-K.twoForestMomentumSquared (Sᶜ : Finset (Fin n))) * ∏ e ∈ S, X e := by
  classical
  rw [masslessSecondSymanzikPolynomial_eq_sum]
  refine Finset.sum_nbij (fun F => Fᶜ) ?_ ?_ ?_ ?_
  · intro F hF
    have ht := (Finset.mem_filter.mp hF).2
    rw [h, isSpanningTwoForest_cycle_iff] at ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
  · exact compl_injective.injOn
  · intro S hS
    refine ⟨Sᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, compl_compl S⟩
    rw [h, isSpanningTwoForest_cycle_iff, compl_compl]
    exact (Finset.mem_powersetCard.mp hS).2
  · intro F _
    rw [compl_compl]

variable {B : Kinematics (Fin 2) (Fin 2) d}

/-- The massless second Symanzik polynomial of a bubble is the product of both Feynman
parameters and the Minkowski product of the incoming momenta. -/
lemma masslessSecondSymanzikPolynomial_of_cycle_two (h : B.toFeynmanGraph = cycle 2) :
    B.masslessSecondSymanzikPolynomial =
      C ⟪B.externalMomentum 0, B.externalMomentum 1⟫ₘ * (X 0 * X 1) := by
  have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  rw [masslessSecondSymanzikPolynomial_of_cycle h, hp, Finset.sum_singleton]
  simp [twoForestMomentumSquared_empty_of_cycle_two h, Fin.prod_univ_two]

/-!

## F. The kite

-/

variable {K : Kinematics (Fin 4) (Fin 5) d}

/-- The massless second Symanzik polynomial of the kite, with external momentum entering only at
the two vertices not joined by the diagonal, is the Minkowski product of their momenta times a
cubic polynomial in the Feynman parameters. -/
lemma masslessSecondSymanzikPolynomial_of_kite (h : K.toFeynmanGraph = kite)
    (h1 : K.externalMomentum 1 = 0) (h3 : K.externalMomentum 3 = 0) :
    K.masslessSecondSymanzikPolynomial =
      C ⟪K.externalMomentum 0, K.externalMomentum 2⟫ₘ *
        ((X 0 + X 1) * (X 2 + X 3) * X 4 + X 0 * X 3 * (X 1 + X 2) + X 1 * X 2 * (X 0 + X 3)) := by
  classical
  have hp : ∀ v : Fin 4, v ≠ 0 → v ≠ 2 → K.externalMomentum v = 0 := by
    intro v h0 h2
    fin_cases v <;> simp_all
  have hterm : ∀ F ∈ ({F : Finset (Fin 5) | K.IsSpanningTwoForest (F : Set (Fin 5))} :
      Finset (Finset (Fin 5))), C (-K.twoForestMomentumSquared F) * ∏ e ∈ Fᶜ, X e =
        C ⟪K.externalMomentum 0, K.externalMomentum 2⟫ₘ *
          if F ≠ {0, 1} ∧ F ≠ {2, 3} then ∏ e ∈ Fᶜ, X e else 0 := by
    intro F hF
    have hF := (Finset.mem_filter.mp hF).2
    have hr := reachable_toSimpleGraph_kite_zero_two_iff (h ▸ hF)
    rw [← h] at hr
    rw [K.twoForestMomentumSquared_eq_ite_reachable hF (by decide) hp]
    by_cases hc : F = {0, 1} ∨ F = {2, 3}
    · have hc' : ¬ (F ≠ {0, 1} ∧ F ≠ {2, 3}) := by tauto
      simp [hr.mpr hc, hc']
    · simp [hr, not_or.mp hc]
  rw [masslessSecondSymanzikPolynomial_eq_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.filter_filter]
  congr 1
  rw [Finset.filter_congr fun F _ => and_congr_left' (h ▸ isSpanningTwoForest_kite_iff F)]
  refine (Finset.sum_map _ ⟨compl, compl_injective⟩ fun S => ∏ e ∈ S, X e).symm.trans ?_
  rw [show (({F : Finset (Fin 5) | F.card = 2 ∧ F ≠ {0, 1} ∧ F ≠ {2, 3}} :
      Finset (Finset (Fin 5))).map ⟨compl, compl_injective⟩) = {{1, 2, 3}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2}, {1, 3, 4}, {1, 2, 4}, {0, 3, 4}, {0, 2, 4}} by decide]
  simp +decide [Finset.sum_insert, Finset.prod_insert]
  ring

/-- The massless second Symanzik polynomial of the kite, with a momentum entering at one
vertex not joined by the diagonal and leaving at the other, is minus the Minkowski square of
that momentum times a cubic polynomial in the Feynman parameters. -/
lemma masslessSecondSymanzikPolynomial_of_kite_of_sum_eq_zero (h : K.toFeynmanGraph = kite)
    (h1 : K.externalMomentum 1 = 0) (h3 : K.externalMomentum 3 = 0)
    (hsum : ∑ v, K.externalMomentum v = 0) :
    K.masslessSecondSymanzikPolynomial =
      C (-⟪K.externalMomentum 0, K.externalMomentum 0⟫ₘ) *
        ((X 0 + X 1) * (X 2 + X 3) * X 4 + X 0 * X 3 * (X 1 + X 2) + X 1 * X 2 * (X 0 + X 3)) := by
  rw [Fin.sum_univ_four, h1, h3, add_zero, add_zero] at hsum
  rw [masslessSecondSymanzikPolynomial_of_kite h h1 h3, eq_neg_of_add_eq_zero_right hsum, map_neg]

/-!

## G. Banana graphs

-/

variable [Fintype E] [Nonempty E] {K : Kinematics (Fin 2) E d}

/-- The massless second Symanzik polynomial of a banana graph is the Minkowski product
of the incoming momenta times the product of all parameters. -/
lemma masslessSecondSymanzikPolynomial_of_banana (h : K.toFeynmanGraph = banana E) :
    K.masslessSecondSymanzikPolynomial =
      C ⟪K.externalMomentum 0, K.externalMomentum 1⟫ₘ * ∏ e : E, X e := by
  classical
  have hf : K.IsSpanningTwoForest ∅ := by
    simpa [h] using (isSpanningTwoForest_banana_iff (∅ : Finset E)).mpr rfl
  rw [masslessSecondSymanzikPolynomial_eq_sum, Finset.filter_congr fun (F : Finset E) _ =>
    show K.IsSpanningTwoForest (F : Set E) ↔ F = ∅ by rw [h, isSpanningTwoForest_banana_iff]]
  rw [Finset.sum_filter]
  simp [twoForestMomentumSquared_empty hf]

/-- With conserved momentum the massless second Symanzik polynomial of a banana graph
carries minus the squared external momentum as its only coefficient. -/
lemma masslessSecondSymanzikPolynomial_of_banana_of_sum_eq_zero
    (h : K.toFeynmanGraph = banana E) (hsum : ∑ v, K.externalMomentum v = 0) :
    K.masslessSecondSymanzikPolynomial =
      C (-⟪K.externalMomentum 0, K.externalMomentum 0⟫ₘ) * ∏ e : E, X e := by
  rw [Fin.sum_univ_two] at hsum
  rw [masslessSecondSymanzikPolynomial_of_banana h, eq_neg_of_add_eq_zero_right hsum, map_neg]

end FeynmanGraph.Kinematics
