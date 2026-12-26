/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!

# The mass term of the second Symanzik polynomial

## i. Overview

In the second Symanzik polynomial of a Feynman graph, the internal propagator masses enter through
a linear polynomial in the Feynman parameters, equal to the sum over internal edges of the squared
mass times the Feynman parameter. Following Bogner and Weinzierl, we work in units where the
arbitrary mass scale is one.

In this module we define `FeynmanGraph.Kinematics.massTerm`. We show that it is homogeneous of
degree one and linear in each Feynman parameter, and that it does not depend on the Feynman
parameter of a massless internal line. We also show that it is nonnegative for nonnegative Feynman
parameters, and positive for positive Feynman parameters when at least one internal line is
massive.

## ii. Key results

- `FeynmanGraph.Kinematics.massTerm` : the sum over internal lines of the squared mass times the
  Feynman parameter.
- `FeynmanGraph.Kinematics.massTerm_isHomogeneous` : the mass term is homogeneous of degree one
  in the Feynman parameters.
- `FeynmanGraph.Kinematics.degreeOf_massTerm_le_one` : the mass term is linear in each Feynman
  parameter.
- `FeynmanGraph.Kinematics.degreeOf_massTerm_eq_zero_of_mass_eq_zero` : the mass term does not
  depend on the Feynman parameter of a massless internal line.
- `FeynmanGraph.Kinematics.eval_massTerm_nonneg` : the mass term is nonnegative when all Feynman
  parameters are nonnegative.
- `FeynmanGraph.Kinematics.eval_massTerm_pos` : the mass term is strictly positive when all
  Feynman parameters are positive and at least one internal line is massive.

## iii. Table of contents

- A. The mass term
- B. Degrees in the Feynman parameters
- C. Positivity

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (28), the mass contribution to
  the second Symanzik polynomial.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S4>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. The mass term

-/

variable (K) in
/-- The linear polynomial in the Feynman parameters carrying the internal propagator masses, equal
to the sum over internal lines of the squared mass times the Feynman parameter. We work in units
where the mass scale is one. -/
noncomputable def massTerm [Fintype E] : MvPolynomial E ℝ :=
  ∑ e : E, C (K.mass e ^ 2) * X e

/-- When all internal propagators are massless, the mass term vanishes. -/
lemma massTerm_eq_zero_of_mass_eq_zero [Fintype E] (hm : K.mass = 0) :
    K.massTerm = 0 := by
  simp [massTerm, hm]

/-!

## B. Degrees in the Feynman parameters

-/

/-- The mass term is homogeneous of degree one in the Feynman parameters. -/
lemma massTerm_isHomogeneous [Fintype E] : K.massTerm.IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun e _ => ?_
  exact zero_add 1 ▸ (isHomogeneous_C E (K.mass e ^ 2)).mul (isHomogeneous_X ℝ e)

/-- The mass term is linear in each Feynman parameter. -/
lemma degreeOf_massTerm_le_one [Fintype E] (e : E) : K.massTerm.degreeOf e ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (degreeOf_mul_le e _ _).trans ?_
  rw [degreeOf_C, zero_add, degreeOf_X]
  split_ifs <;> simp

/-- The mass term does not depend on the Feynman parameter of a massless internal line. -/
lemma degreeOf_massTerm_eq_zero_of_mass_eq_zero [Fintype E] {e : E} (hm : K.mass e = 0) :
    K.massTerm.degreeOf e = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_))
  by_cases hie : i = e
  · subst hie
    simp [hm]
  · refine (degreeOf_mul_le e _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X]
    simp [Ne.symm hie]

/-!

## C. Positivity

-/

/-- The mass term is nonnegative when all Feynman parameters are nonnegative. -/
lemma eval_massTerm_nonneg [Fintype E] {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ eval x K.massTerm := by
  rw [massTerm, map_sum]
  exact Finset.sum_nonneg fun e _ => by
    simpa [map_mul, eval_C, eval_X] using mul_nonneg (sq_nonneg (K.mass e)) (hx e)

/-- The mass term is strictly positive when all Feynman parameters are positive and at least one
internal line is massive. -/
lemma eval_massTerm_pos [Fintype E] (hm : ∃ e, K.mass e ≠ 0) {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    0 < eval x K.massTerm := by
  obtain ⟨e₀, he₀⟩ := hm
  rw [massTerm, map_sum]
  refine Finset.sum_pos' (fun e _ => ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · simpa [map_mul, eval_C, eval_X] using mul_nonneg (sq_nonneg (K.mass e)) (hx e).le
  · simpa [map_mul, eval_C, eval_X] using mul_pos (sq_pos_of_ne_zero he₀) (hx e₀)

end FeynmanGraph.Kinematics
