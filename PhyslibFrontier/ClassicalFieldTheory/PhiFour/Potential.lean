/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Basic
/-!

# The φ⁴ double-well potential

## i. Overview

The quartic potential has two equally deep wells. We keep the coupling and
vacuum amplitude explicit.

## ii. Key results

- `ScalarField.PhiFour.potential_eq_zero_iff` identifies the two vacua.

## iii. Table of contents

- A. The double well

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2.2](https://arxiv.org/pdf/2009.00355#page=5), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

/-!

## A. The double well

-/

namespace ScalarField.PhiFour

variable (P : ScalarField.PhiFour)

/-- The quartic double-well potential energy density at field value `φ`.
Setting the coupling and vacuum amplitude to one gives the potential of
Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]. -/
def potential (φ : ℝ) : ℝ := P.coupling / 4 * (φ ^ 2 - P.vacuumAmplitude ^ 2) ^ 2

lemma potential_nonneg (φ : ℝ) : 0 ≤ P.potential φ :=
  mul_nonneg (div_nonneg P.coupling_pos.le (by norm_num)) (sq_nonneg _)

/-- The two vacuum field values are precisely the zeros of the symmetric quartic
double-well potential
(cf. Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]). -/
lemma potential_eq_zero_iff (φ : ℝ) :
    P.potential φ = 0 ↔ φ = P.vacuumAmplitude ∨ φ = -P.vacuumAmplitude := by
  simp [potential, P.coupling_pos.ne', sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

lemma hasDerivAt_potential (φ : ℝ) :
    HasDerivAt P.potential (P.coupling * φ * (φ ^ 2 - P.vacuumAmplitude ^ 2)) φ := by
  convert ((((hasDerivAt_id' φ).pow 2).sub_const (P.vacuumAmplitude ^ 2)).pow 2).const_mul
    (P.coupling / 4) using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

lemma continuous_potential : Continuous P.potential :=
  continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt_potential x).continuousAt

lemma continuous_sqrt_two_mul_potential :
    Continuous (fun u => Real.sqrt (2 * P.potential u)) :=
  (continuous_const.mul P.continuous_potential).sqrt

lemma deriv_potential (φ : ℝ) :
    deriv P.potential φ = P.coupling * φ * (φ ^ 2 - P.vacuumAmplitude ^ 2) :=
  (P.hasDerivAt_potential φ).deriv

lemma hasDerivAt_deriv_potential (φ : ℝ) :
    HasDerivAt (deriv P.potential) (P.coupling * (3 * φ ^ 2 - P.vacuumAmplitude ^ 2)) φ := by
  rw [show deriv P.potential = _ from funext P.deriv_potential]
  convert ((hasDerivAt_id' φ).const_mul P.coupling).mul
    (((hasDerivAt_id' φ).pow 2).sub_const (P.vacuumAmplitude ^ 2)) using 1
  simp only [Pi.pow_apply]
  ring

end ScalarField.PhiFour
