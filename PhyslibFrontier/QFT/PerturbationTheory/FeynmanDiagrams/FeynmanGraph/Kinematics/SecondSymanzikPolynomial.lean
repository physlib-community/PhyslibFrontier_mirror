/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.FirstSymanzikPolynomial
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.MassTerm
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.MasslessSecondSymanzikPolynomial
/-!

# The second Symanzik polynomial

## i. Overview

The second Symanzik polynomial of a Feynman graph encodes how a Feynman integral depends on the
external momenta flowing into the vertices and on the masses of the internal propagators. It is
the sum of the massless second Symanzik polynomial and the product of the first Symanzik
polynomial with the mass term. Following Bogner and Weinzierl, we work in units where the
arbitrary mass scale is one.

In this module we define `FeynmanGraph.Kinematics.secondSymanzikPolynomial`. We prove Lorentz
invariance and the special cases of massless propagators and vanishing external momenta. We also
show that the second Symanzik polynomial is homogeneous of degree the loop number plus one for a
connected Feynman graph, bound its degree in each Feynman parameter, and prove nonnegativity and
positivity in the Euclidean region. Finally we compute it for one-loop cycles and for the
two-loop kite.

## ii. Key results

- `FeynmanGraph.Kinematics.secondSymanzikPolynomial` : the second Symanzik polynomial of a
  Feynman graph.
- `FeynmanGraph.Kinematics.secondSymanzikPolynomial_lorentz_smul` : the second Symanzik
  polynomial is invariant under simultaneous Lorentz transformations of the external momenta.
- `FeynmanGraph.Kinematics.secondSymanzikPolynomial_isHomogeneous` : for a connected Feynman
  graph, the second Symanzik polynomial is homogeneous of degree the loop number plus one.
- `FeynmanGraph.Kinematics.degreeOf_secondSymanzikPolynomial_le_two` : the second Symanzik
  polynomial is at most quadratic in each Feynman parameter.
- `FeynmanGraph.Kinematics.degreeOf_secondSymanzikPolynomial_le_one_of_mass_eq_zero` : the second
  Symanzik polynomial is linear in the Feynman parameter of a massless internal line.
- `FeynmanGraph.Kinematics.eval_secondSymanzikPolynomial_pos` : in the Euclidean region with
  positive Feynman parameters, the second Symanzik polynomial is positive for a connected Feynman
  graph with at least one massive internal line.
- `FeynmanGraph.Kinematics.secondSymanzikPolynomial_of_kite_of_mass_eq_zero` : the second
  Symanzik polynomial of the massless two-loop kite.

## iii. Table of contents

- A. The second Symanzik polynomial
- B. Degrees in the Feynman parameters
- C. Positivity in the Euclidean region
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
* Bogner and Weinzierl, Feynman graph polynomials, section 4, eqs. (27)–(28), the second Symanzik
  polynomial as the sum of its massless and mass parts and its homogeneity degree.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 4, Fig. 4 and eq. (32), the second
  Symanzik polynomial of the massless two-loop two-point graph.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. The second Symanzik polynomial

-/

variable (K) in
/-- The second Symanzik polynomial of a Feynman graph with external momenta and internal
propagator masses (Symanzik 1958; Nakanishi 1971). It is the massless second Symanzik polynomial
plus the product of the first Symanzik polynomial and the mass term. We work in units where the
mass scale is one. -/
noncomputable def secondSymanzikPolynomial [Fintype V] [Fintype E] : MvPolynomial E ℝ :=
  K.masslessSecondSymanzikPolynomial + K.firstSymanzikPolynomial * K.massTerm

/-- When all internal propagators are massless, the second Symanzik polynomial reduces to the
massless second Symanzik polynomial. -/
lemma secondSymanzikPolynomial_eq_masslessSecondSymanzikPolynomial_of_mass_eq_zero
    [Fintype V] [Fintype E] (hm : K.mass = 0) :
    K.secondSymanzikPolynomial = K.masslessSecondSymanzikPolynomial := by
  simp [secondSymanzikPolynomial, K.massTerm_eq_zero_of_mass_eq_zero hm]

/-- When all external momenta vanish, the second Symanzik polynomial reduces to the product of the
first Symanzik polynomial and the mass term. -/
lemma secondSymanzikPolynomial_eq_firstSymanzikPolynomial_mul_massTerm_of_externalMomentum_eq_zero
    [Fintype V] [Fintype E] (hp : K.externalMomentum = 0) :
    K.secondSymanzikPolynomial = K.firstSymanzikPolynomial * K.massTerm := by
  simp [secondSymanzikPolynomial,
    K.masslessSecondSymanzikPolynomial_eq_zero_of_externalMomentum_eq_zero hp]

/-- The second Symanzik polynomial is invariant under simultaneous Lorentz transformations of all
external momenta. -/
lemma secondSymanzikPolynomial_lorentz_smul [Fintype V] [Fintype E] (Λ : LorentzGroup d) :
    ({ K with externalMomentum := fun v => Λ • K.externalMomentum v }).secondSymanzikPolynomial =
      K.secondSymanzikPolynomial := by
  simp only [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_lorentz_smul]
  rfl

/-!

## B. Degrees in the Feynman parameters

-/

/-- For a connected Feynman graph, the second Symanzik polynomial is homogeneous in the Feynman
parameters, of degree the loop number plus one. -/
lemma secondSymanzikPolynomial_isHomogeneous [Fintype V] [Fintype E] (hK : K.IsConnected) :
    K.secondSymanzikPolynomial.IsHomogeneous (K.loopNumber + 1) :=
  (K.masslessSecondSymanzikPolynomial_isHomogeneous hK).add
    (K.firstSymanzikPolynomial_isHomogeneous.mul K.massTerm_isHomogeneous)

/-- The second Symanzik polynomial is at most quadratic in each Feynman parameter. -/
lemma degreeOf_secondSymanzikPolynomial_le_two [Fintype V] [Fintype E] (e : E) :
    K.secondSymanzikPolynomial.degreeOf e ≤ 2 := by
  refine (degreeOf_add_le e _ _).trans (max_le ?_ ?_)
  · exact (K.degreeOf_masslessSecondSymanzikPolynomial_le_one e).trans (by omega)
  · refine (degreeOf_mul_le e _ _).trans ?_
    have h1 := K.degreeOf_firstSymanzikPolynomial_le_one e
    have h2 := K.degreeOf_massTerm_le_one e
    omega

/-- The second Symanzik polynomial is linear in the Feynman parameter of a massless internal
line. -/
lemma degreeOf_secondSymanzikPolynomial_le_one_of_mass_eq_zero [Fintype V] [Fintype E]
    {e : E} (hm : K.mass e = 0) :
    K.secondSymanzikPolynomial.degreeOf e ≤ 1 := by
  refine (degreeOf_add_le e _ _).trans
    (max_le (K.degreeOf_masslessSecondSymanzikPolynomial_le_one e) ?_)
  refine (degreeOf_mul_le e _ _).trans ?_
  have h1 := K.degreeOf_firstSymanzikPolynomial_le_one e
  have h2 := K.degreeOf_massTerm_eq_zero_of_mass_eq_zero hm
  omega

/-!

## C. Positivity in the Euclidean region

-/

/-- In the Euclidean region, the second Symanzik polynomial is nonnegative when all Feynman
parameters are nonnegative. -/
lemma eval_secondSymanzikPolynomial_nonneg [Fintype V] [Fintype E]
    (hK : K.IsEuclidean) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ eval x K.secondSymanzikPolynomial := by
  rw [secondSymanzikPolynomial, map_add, map_mul]
  exact add_nonneg (K.eval_masslessSecondSymanzikPolynomial_nonneg hK hx)
    (mul_nonneg (K.eval_firstSymanzikPolynomial_nonneg hx) (K.eval_massTerm_nonneg hx))

/-- In the Euclidean region, the second Symanzik polynomial of a connected Feynman graph with at
least one massive internal line is strictly positive when all Feynman parameters are positive. -/
lemma eval_secondSymanzikPolynomial_pos [Fintype V] [Fintype E]
    (hconn : K.IsConnected) (hK : K.IsEuclidean) (hm : ∃ e, K.mass e ≠ 0)
    {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    0 < eval x K.secondSymanzikPolynomial := by
  rw [secondSymanzikPolynomial, map_add, map_mul]
  exact add_pos_of_nonneg_of_pos
    (K.eval_masslessSecondSymanzikPolynomial_nonneg hK fun e => (hx e).le)
    (mul_pos (hconn.eval_firstSymanzikPolynomial_pos hx) (K.eval_massTerm_pos hm hx))

/-!

## D. Terminal forms and tree-level graphs

-/

/-- For a terminal form the self-loop parameters multiply
both the sum over tree cuts and the mass term in the second Symanzik polynomial. -/
lemma secondSymanzikPolynomial_of_isTerminalForm [Fintype V] [Fintype E] [DecidableEq E]
    {T : Finset E} (h : K.IsTerminalForm T) :
    K.secondSymanzikPolynomial = (∏ f ∈ Tᶜ, X f) *
      ((∑ e ∈ T, C (-K.twoForestMomentumSquared (T.erase e)) * X e) + K.massTerm) := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_isTerminalForm h,
    h.firstSymanzikPolynomial_eq_prod, mul_add]

/-- At tree level the coefficient of each Feynman parameter in the second Symanzik
polynomial is the mass squared minus the momentum squared across that edge. -/
lemma secondSymanzikPolynomial_of_loopNumber_eq_zero [Fintype V] [Fintype E]
    (hG : K.IsConnected) (hL : K.loopNumber = 0) :
    K.secondSymanzikPolynomial =
      ∑ e : E, C (K.mass e ^ 2 - K.twoForestMomentumSquared ({e}ᶜ : Set E)) * X e := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_loopNumber_eq_zero hG hL,
    hG.firstSymanzikPolynomial_eq_one_of_loopNumber_eq_zero hL, one_mul, massTerm,
    add_comm, ← Finset.sum_add_distrib]
  simp only [sub_eq_add_neg, map_add, add_mul]

/-!

## E. One-loop cycles and the bubble

-/

open scoped Lorentz.Vector

variable {n : ℕ} [NeZero n] {K : Kinematics (Fin n) (Fin n) d}

/-- The mass contribution to the second Symanzik polynomial of a cycle is the mass term
multiplied by the sum of all Feynman parameters. -/
lemma secondSymanzikPolynomial_of_cycle (h : K.toFeynmanGraph = cycle n) :
    K.secondSymanzikPolynomial =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        C (-K.twoForestMomentumSquared (Sᶜ : Finset (Fin n))) * ∏ e ∈ S, X e) +
      (∑ e : Fin n, X e) * K.massTerm := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_cycle h, h,
    firstSymanzikPolynomial_cycle]

variable {B : Kinematics (Fin 2) (Fin 2) d}

/-- The second Symanzik polynomial of a bubble combines the momentum contribution with
both propagator masses. -/
lemma secondSymanzikPolynomial_of_cycle_two (h : B.toFeynmanGraph = cycle 2) :
    B.secondSymanzikPolynomial =
      C ⟪B.externalMomentum 0, B.externalMomentum 1⟫ₘ * (X 0 * X 1) +
      (X 0 + X 1) * (C (B.mass 0 ^ 2) * X 0 + C (B.mass 1 ^ 2) * X 1) := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_cycle_two h, h,
    firstSymanzikPolynomial_cycle, massTerm, Fin.sum_univ_two, Fin.sum_univ_two]

/-!

## F. The kite

-/

variable {K : Kinematics (Fin 4) (Fin 5) d}

/-- The second Symanzik polynomial of the kite, with external momentum entering only at the two
vertices not joined by the diagonal, is its massless part plus its first Symanzik polynomial
times the mass term. -/
lemma secondSymanzikPolynomial_of_kite (h : K.toFeynmanGraph = kite)
    (h1 : K.externalMomentum 1 = 0) (h3 : K.externalMomentum 3 = 0) :
    K.secondSymanzikPolynomial =
      C ⟪K.externalMomentum 0, K.externalMomentum 2⟫ₘ *
        ((X 0 + X 1) * (X 2 + X 3) * X 4 + X 0 * X 3 * (X 1 + X 2) + X 1 * X 2 * (X 0 + X 3)) +
      ((X 0 + X 3) * (X 1 + X 2) + (X 0 + X 1 + X 2 + X 3) * X 4) * K.massTerm := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_kite h h1 h3, h,
    firstSymanzikPolynomial_kite]

/-- The second Symanzik polynomial of the massless kite, with a momentum entering at one vertex
not joined by the diagonal and leaving at the other, is minus the Minkowski square of that
momentum times a cubic polynomial in the Feynman parameters. -/
lemma secondSymanzikPolynomial_of_kite_of_mass_eq_zero (h : K.toFeynmanGraph = kite)
    (h1 : K.externalMomentum 1 = 0) (h3 : K.externalMomentum 3 = 0)
    (hsum : ∑ v, K.externalMomentum v = 0) (hm : K.mass = 0) :
    K.secondSymanzikPolynomial =
      C (-⟪K.externalMomentum 0, K.externalMomentum 0⟫ₘ) *
        ((X 0 + X 1) * (X 2 + X 3) * X 4 + X 0 * X 3 * (X 1 + X 2) + X 1 * X 2 * (X 0 + X 3)) := by
  rw [secondSymanzikPolynomial_eq_masslessSecondSymanzikPolynomial_of_mass_eq_zero hm,
    masslessSecondSymanzikPolynomial_of_kite_of_sum_eq_zero h h1 h3 hsum]

/-!

## G. Banana graphs

-/

/-- For conserved momentum the second Symanzik polynomial of a banana graph combines
an all-propagator cut with the mass term weighted by the first polynomial. -/
lemma secondSymanzikPolynomial_of_banana [Fintype E] [Nonempty E] [DecidableEq E]
    {K : Kinematics (Fin 2) E d} (h : K.toFeynmanGraph = banana E)
    (hsum : ∑ v, K.externalMomentum v = 0) :
    K.secondSymanzikPolynomial =
      C (-⟪K.externalMomentum 0, K.externalMomentum 0⟫ₘ) * (∏ e : E, X e) +
        (∑ e : E, ∏ f ∈ ({e} : Finset E)ᶜ, X f) * K.massTerm := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_banana_of_sum_eq_zero h hsum,
    h, firstSymanzikPolynomial_banana]

/-- The second Symanzik polynomial of the sunrise with conserved momentum is a cubic
in three Feynman parameters with independent propagator masses. -/
lemma secondSymanzikPolynomial_of_banana_three {K : Kinematics (Fin 2) (Fin 3) d}
    (h : K.toFeynmanGraph = banana (Fin 3)) (hsum : ∑ v, K.externalMomentum v = 0) :
    K.secondSymanzikPolynomial =
      C (-⟪K.externalMomentum 0, K.externalMomentum 0⟫ₘ) * (X 0 * X 1 * X 2) +
        (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) *
          (C (K.mass 0 ^ 2) * X 0 + C (K.mass 1 ^ 2) * X 1 + C (K.mass 2 ^ 2) * X 2) := by
  rw [secondSymanzikPolynomial, masslessSecondSymanzikPolynomial_of_banana_of_sum_eq_zero h hsum,
    h, firstSymanzikPolynomial_banana_three, Fin.prod_univ_three, massTerm, Fin.sum_univ_three]

end FeynmanGraph.Kinematics
