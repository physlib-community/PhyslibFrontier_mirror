/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
public import PhyslibFrontier.ClassicalFieldTheory.ScalarField.SmearedField
/-!

# Hamiltonian of one oscillator mode

## i. Overview

A canonical pair of linear observables selects one oscillator mode. The labels can be
particle coordinates or test functions for an equal-time scalar field. We use a single
quadratic expression for the mode energy so it can also be quantized in a CCR system.
The field example describes just one collective degree of freedom, not the local energy
of a continuum field.

## ii. Key results

- `HarmonicOscillator.modeHamiltonian` : kinetic and potential energy of one mode.
- `HarmonicOscillator.poissonBracket_smearedField_modeHamiltonian` : Hamiltonian action on
  arbitrary smeared fields.

## iii. Table of contents

- A. Mode energy
- B. Hamiltonian action
- C. Scalar field modes

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Section 40
  (Poisson brackets). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.HarmonicOscillator

open MeasureTheory ScalarField
open scoped SchwartzMap

variable (S : HarmonicOscillator) {V : Type*}

/-!

## A. Mode energy

-/

/-- The quadratic energy for position label `x` and momentum label `y` of an oscillator.
The kinetic term is indexed by `true`. -/
noncomputable def modeHamiltonian (x y : V) : QuadraticObservable V Bool where
  coefficient b := if b then S.m⁻¹ / 2 else S.k / 2
  label b _ := if b then y else x

@[simp]
lemma modeHamiltonian_coefficient_true (x y : V) :
    (S.modeHamiltonian x y).coefficient true = S.m⁻¹ / 2 := rfl

@[simp]
lemma modeHamiltonian_label_true (x y : V) (a : Bool) :
    (S.modeHamiltonian x y).label true a = y := rfl

@[simp]
lemma modeHamiltonian_coefficient_false (x y : V) :
    (S.modeHamiltonian x y).coefficient false = S.k / 2 := rfl

@[simp]
lemma modeHamiltonian_label_false (x y : V) (a : Bool) :
    (S.modeHamiltonian x y).label false a = x := rfl

variable? {X : Type*} [HilbertConfigurationSpace X] =>
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- The energy of an oscillator mode is the sum of its kinetic and elastic energies. -/
lemma evaluate_modeHamiltonian (x y : V) (L : V → X → X → ℝ) (p q : X) :
    (S.modeHamiltonian x y).evaluate L p q =
      L y p q ^ 2 / (2 * S.m) + S.k * L x p q ^ 2 / 2 := by
  rw [QuadraticObservable.evaluate_eq, Fintype.sum_bool]
  simp only [modeHamiltonian_coefficient_true, modeHamiltonian_label_true,
    modeHamiltonian_coefficient_false, modeHamiltonian_label_false, div_eq_mul_inv, mul_inv_rev]
  ring

/-!

## B. Hamiltonian action

-/

/-- The response of a linear observable to the mode Hamiltonian depends only on its
Poisson brackets with the two mode coordinates. -/
lemma poissonBracket_modeHamiltonian (x y z : V) (L : V → X → X → ℝ) (p q : X)
    (hp : ∀ a, DifferentiableAt ℝ (fun r => L a r q) p)
    (hq : ∀ a, DifferentiableAt ℝ (L a p) q) :
    poissonBracket (L z) ((S.modeHamiltonian x y).evaluate L) p q =
      S.m⁻¹ * poissonBracket (L z) (L y) p q * L y p q +
      S.k * poissonBracket (L z) (L x) p q * L x p q := by
  rw [QuadraticObservable.poissonBracket_evaluate_right _ L _ p q hp hq]
  simp only [Fintype.sum_bool,
    modeHamiltonian_coefficient_true, modeHamiltonian_label_true,
    modeHamiltonian_coefficient_false, modeHamiltonian_label_false,
    poissonBracket_mul_right _ (L _) (L _) p q (hp _) (hp _) (hq _) (hq _)]
  ring

/-- A particle oscillator mode acts on linear observables through the canonical
symplectic form. -/
lemma poissonBracket_linearObservable_modeHamiltonian {n : ℕ}
    (x y z : Space n × Space n) (p q : Space n) :
    poissonBracket (linearObservable z) ((S.modeHamiltonian x y).evaluate linearObservable) p q =
      S.m⁻¹ * Space.symplecticForm n z y * linearObservable y p q +
      S.k * Space.symplecticForm n z x * linearObservable x p q := by
  rw [S.poissonBracket_modeHamiltonian x y z linearObservable p q
    (fun a => (hasGradientAt_linearObservable_momentum a p q).differentiableAt)
    (fun a => (hasGradientAt_linearObservable_position a p q).differentiableAt)]
  simp

/-!

## C. Scalar field modes

-/

variable {d : ℕ} (x y z : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ)

/-- A scalar oscillator mode acts on smeared fields through the equal-time symplectic form. -/
lemma poissonBracket_smearedField_modeHamiltonian :
    poissonBracket (smearedField z) ((S.modeHamiltonian x y).evaluate smearedField) π φ =
      S.m⁻¹ * symplecticForm d z y * smearedField y π φ +
      S.k * symplecticForm d z x * smearedField x π φ := by
  rw [S.poissonBracket_modeHamiltonian x y z smearedField π φ]
  · simp
  · intro a
    rw [smearedField_eq_linearObservable]
    exact (hasGradientAt_linearObservable_momentum _ π φ).differentiableAt
  · intro a
    rw [smearedField_eq_linearObservable]
    exact (hasGradientAt_linearObservable_position _ π φ).differentiableAt

/-- The Hamiltonian rate of the field amplitude of a canonical mode is its momentum
divided by its mass. -/
lemma poissonBracket_modeHamiltonian_amplitude (h : symplecticForm d x y = 1) :
    poissonBracket (smearedField x) ((S.modeHamiltonian x y).evaluate smearedField) π φ =
      S.m⁻¹ * smearedField y π φ := by
  rw [S.poissonBracket_smearedField_modeHamiltonian, h, symplecticForm_isAlt d x]
  ring

/-- The Hamiltonian rate of the field momentum of a canonical mode is the restoring force. -/
lemma poissonBracket_modeHamiltonian_momentum (h : symplecticForm d x y = 1) :
    poissonBracket (smearedField y) ((S.modeHamiltonian x y).evaluate smearedField) π φ =
      -S.k * smearedField x π φ := by
  rw [S.poissonBracket_smearedField_modeHamiltonian, symplecticForm_isAlt d y,
    ← (symplecticForm_isAlt d).neg_eq x y, h]
  ring

end ClassicalMechanics.HarmonicOscillator
