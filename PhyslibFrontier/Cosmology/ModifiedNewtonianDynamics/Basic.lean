/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
/-!

# Milgrom's modified Newtonian dynamics

## i. Overview

Modified Newtonian dynamics (MOND) was proposed by Milgrom in 1983 to explain the rotation curves of
galaxies without dark matter. The acceleration `a` of a test body is related to the Newtonian
gravitational acceleration `a_N` by Milgrom's law `μ(‖a‖ / a₀) a = a_N`. Here `a₀` is a constant
acceleration and `μ` is the interpolating function. Newtonian dynamics is `μ = 1`. The deep-MOND
regime, of accelerations far below `a₀`, is `μ(x) = x`.

This file defines the dynamics of a test body around a point mass `M`. The position of the body
relative to the point mass is a vector `x`, and `a_N = -(G M / ‖x‖³) x`.

## ii. Key results

- `Cosmology.ModifiedNewtonianDynamics` : the constants `G`, `M`, `a₀` and the interpolating
  function `μ`.
- `ModifiedNewtonianDynamics.MilgromLaw` : Milgrom's law `μ(‖a‖ / a₀) a = a_N`.
- `ModifiedNewtonianDynamics.IsNewtonianRegime` : the regime `μ(‖a‖ / a₀) = 1`.
- `ModifiedNewtonianDynamics.IsDeepMONDRegime` : the regime `μ(‖a‖ / a₀) = ‖a‖ / a₀`.
- `ModifiedNewtonianDynamics.newtonianAcceleration` : the Newtonian acceleration `a_N`.
- `ModifiedNewtonianDynamics.norm_newtonianAcceleration` : its magnitude is `G M / ‖x‖²`.

## iii. Table of contents

- A. The dynamics around a point mass
- B. Milgrom's law and its two regimes
- C. The Newtonian acceleration

## iv. References

* M. Milgrom, A modification of the Newtonian dynamics as a possible alternative to the hidden mass
  hypothesis, Astrophys. J. 270 (1983), 365–370, abstract (the acceleration constant `a₀`, and the
  law `‖a‖² / a₀ ≈ G M / ‖x‖²` at accelerations far below it).
  <https://doi.org/10.1086/161130>. [ref: milgrom_1983]
* B. Famaey and S. McGaugh, Modified Newtonian Dynamics (MOND): Observational Phenomenology and
  Relativistic Extensions, Section 5.1, equation (7) (Milgrom's law with an interpolating function)
  and equation (8) (the two limits of the interpolating function, taken here as exact regimes).
  <https://ar5iv.labs.arxiv.org/html/1112.3960#S5.SS1>. [ref: famaey_mcgaugh_2012]

-/

@[expose] public section

namespace Cosmology

/-!

## A. The dynamics around a point mass

-/

/-- Modified Newtonian dynamics (MOND) of a test body around a point mass. -/
structure ModifiedNewtonianDynamics where
  /-- Newton's gravitational constant `G`. -/
  gravitationalConstant : ℝ
  gravitationalConstant_pos : 0 < gravitationalConstant
  /-- The mass `M` of the central point mass. -/
  centralMass : ℝ
  centralMass_pos : 0 < centralMass
  /-- The acceleration constant `a₀`, below which the dynamics departs from Newton's. -/
  accelerationConstant : ℝ
  accelerationConstant_pos : 0 < accelerationConstant
  /-- The interpolating function `μ`, a function of the acceleration in units of `a₀`. -/
  interpolatingFunction : ℝ → ℝ

namespace ModifiedNewtonianDynamics

variable {E : Type*} [NormedAddCommGroup E] (T : ModifiedNewtonianDynamics)

/-!

## B. Milgrom's law and its two regimes

The law is stated for accelerations in any normed space. For vectors it is the equation of
motion of the test body. For real numbers it relates the magnitudes of the accelerations.

-/

/-- Milgrom's law `μ(‖a‖ / a₀) a = a_N` between the acceleration `a` of a test body and the
  Newtonian acceleration `a_N`. This is equation (7) of Famaey and McGaugh, who credit the law to
  Milgrom (1983). -/
def MilgromLaw [NormedSpace ℝ E] (a a_N : E) : Prop :=
  T.interpolatingFunction (‖a‖ / T.accelerationConstant) • a = a_N

/-- Milgrom's law is `μ(‖a‖ / a₀) a = a_N`, for the acceleration `a` of a test body and the
  Newtonian acceleration `a_N`. -/
lemma milgromLaw_iff [NormedSpace ℝ E] {a a_N : E} :
    T.MilgromLaw a a_N ↔ T.interpolatingFunction (‖a‖ / T.accelerationConstant) • a = a_N :=
  Iff.rfl

/-- For a positive acceleration `a` along a line, Milgrom's law is `μ(a / a₀) a = a_N`. -/
lemma milgromLaw_iff_of_pos {a : ℝ} (ha : 0 < a) (a_N : ℝ) :
    T.MilgromLaw a a_N ↔ T.interpolatingFunction (a / T.accelerationConstant) * a = a_N := by
  rw [milgromLaw_iff, Real.norm_of_nonneg ha.le, smul_eq_mul]

/-- The acceleration `a` is in the Newtonian regime, where the interpolating function is `1`. In
  equation (8) of Famaey and McGaugh this is the limit of accelerations far above `a₀`. -/
def IsNewtonianRegime (a : E) : Prop :=
  T.interpolatingFunction (‖a‖ / T.accelerationConstant) = 1

/-- The acceleration `a` is in the Newtonian regime exactly when `μ(‖a‖ / a₀) = 1`. -/
lemma isNewtonianRegime_iff {a : E} :
    T.IsNewtonianRegime a ↔ T.interpolatingFunction (‖a‖ / T.accelerationConstant) = 1 :=
  Iff.rfl

/-- The acceleration `a` is in the deep-MOND regime, where the interpolating function `μ` takes
  the value `μ(‖a‖ / a₀) = ‖a‖ / a₀`. In equation (8) of Famaey and McGaugh this is the limit of
  accelerations far below `a₀`. -/
def IsDeepMONDRegime (a : E) : Prop :=
  T.interpolatingFunction (‖a‖ / T.accelerationConstant) = ‖a‖ / T.accelerationConstant

/-- The acceleration `a` is in the deep-MOND regime exactly when `μ(‖a‖ / a₀) = ‖a‖ / a₀`. -/
lemma isDeepMONDRegime_iff {a : E} :
    T.IsDeepMONDRegime a ↔
      T.interpolatingFunction (‖a‖ / T.accelerationConstant) = ‖a‖ / T.accelerationConstant :=
  Iff.rfl

/-!

## C. The Newtonian acceleration

-/

/-- The Newtonian gravitational acceleration `-(G M / ‖x‖³) x` of a test body at the position
  `x` relative to the point mass. -/
noncomputable def newtonianAcceleration [NormedSpace ℝ E] (x : E) : E :=
  -(T.gravitationalConstant * T.centralMass / ‖x‖ ^ 3) • x

/-- The Newtonian acceleration at the position `x` relative to the point mass is
  `-(G M / ‖x‖³) x`. -/
lemma newtonianAcceleration_eq [NormedSpace ℝ E] (x : E) :
    T.newtonianAcceleration x = -(T.gravitationalConstant * T.centralMass / ‖x‖ ^ 3) • x :=
  rfl

/-- The magnitude of the Newtonian acceleration follows the inverse-square law in the distance
  `‖x‖` from the point mass. -/
lemma norm_newtonianAcceleration [NormedSpace ℝ E] (x : E) :
    ‖T.newtonianAcceleration x‖ = T.gravitationalConstant * T.centralMass / ‖x‖ ^ 2 := by
  have hG := T.gravitationalConstant_pos
  have hM := T.centralMass_pos
  rw [newtonianAcceleration_eq, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The Newtonian acceleration points towards the point mass. Its inner product with the position
  `x` is `-G M / ‖x‖`. -/
lemma inner_newtonianAcceleration [InnerProductSpace ℝ E] (x : E) :
    inner ℝ x (T.newtonianAcceleration x) =
      -(T.gravitationalConstant * T.centralMass / ‖x‖) := by
  rw [newtonianAcceleration_eq, inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

end ModifiedNewtonianDynamics

end Cosmology
