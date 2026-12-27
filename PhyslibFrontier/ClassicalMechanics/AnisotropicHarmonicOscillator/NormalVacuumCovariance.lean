/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.NormalCoordinates
public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.PhaseSpaceFlow
public import PhyslibFrontier.SpaceAndTime.Space.VacuumCovariance
/-!

# The ground-state covariance of the anisotropic harmonic oscillator

## i. Overview

In the ground state of a quantum harmonic oscillator, the positions and momenta fluctuate. The mass
and the frequency of each axis set the size of these fluctuations. In the normal coordinates of the
oscillator they are those of oscillators of unit mass and frequency. So the covariance of the ground
state, in units of `ℏ`, is the vacuum covariance `Space.vacuumCovariance` of the normal coordinates.

In normal coordinates the classical flow of the oscillator is a rotation on each axis. So it
preserves this covariance. This expresses that the energy of each axis is conserved.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.normalVacuumCovariance` : the covariance of the
  ground state, the vacuum covariance of the normal coordinates.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.normalVacuumCovariance_phaseSpaceFlow` : the
  classical flow preserves it.

## iii. Table of contents

- A. The covariance of the ground state
- B. The flow preserves the covariance

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., section 23 (linear
  oscillations and their normal coordinates). [ref: arnold_mechanics]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors and their covariance),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open Real Space

variable {d : ℕ} (S : AnisotropicHarmonicOscillator (Fin d))

/-!

## A. The covariance of the ground state

-/

/-- The vacuum covariance of the normal coordinates of the oscillator. For a phase-space vector `x`
and Planck's constant `ℏ`, `|ℏ|/2` times its value at `(x, x)` is the variance in the quantum ground
state of the observable `⟪x.1, q⟫ + ⟪x.2, p⟫` of the position `q` and the momentum `p`. -/
noncomputable def normalVacuumCovariance : LinearMap.BilinForm ℝ (Space d × Space d) :=
  (vacuumCovariance d).compl₁₂ S.normalCoordinates.toLinearMap S.normalCoordinates.toLinearMap

/-- The covariance of the ground state at the phase-space vectors `x` and `y` is the vacuum
covariance of their normal coordinates. -/
lemma normalVacuumCovariance_apply (x y : Space d × Space d) :
    S.normalVacuumCovariance x y =
      vacuumCovariance d (S.normalCoordinates x) (S.normalCoordinates y) := rfl

/-!

## B. The flow preserves the covariance

-/

/-- The classical flow of the oscillator preserves the covariance of its ground state. -/
lemma normalVacuumCovariance_phaseSpaceFlow (t : Time) (x y : Space d × Space d) :
    S.normalVacuumCovariance (S.phaseSpaceFlow t x) (S.phaseSpaceFlow t y) =
      S.normalVacuumCovariance x y := by
  simp only [normalVacuumCovariance_apply, normalCoordinates_phaseSpaceFlow,
    vacuumCovariance_freeEvolution]

end ClassicalMechanics.AnisotropicHarmonicOscillator
