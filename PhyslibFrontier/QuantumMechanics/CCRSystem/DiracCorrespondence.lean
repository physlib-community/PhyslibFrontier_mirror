/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ScalarField.SmearedField
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LinearObservable
public import PhyslibFrontier.QuantumMechanics.CCRSystem.Basic
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# Exact Dirac correspondence for linear observables

## i. Overview

We treat the reduced Planck constant `ℏ` as a real parameter.
For linear observables the classical Poisson bracket is constant on phase space.
Its quantization is just that constant times the identity. The canonical commutation
relations therefore give Dirac's correspondence exactly, without taking a limit.
We keep the factor `iℏ` on the classical side so the identities also show that the
operators commute at `ℏ = 0`.

For a particle the coefficients multiply position and momentum. For a scalar field they
are test functions smearing the field and its canonical momentum at a fixed time.

## ii. Key results

- `CCRSystem.dirac_correspondence_linearObservable` : the particle CCR in Poisson bracket form.
- `CCRSystem.dirac_correspondence_smearedField` : the equal-time CCR in Poisson bracket form.

## iii. Table of contents

- A. Linear observables of a particle
- B. Smeared scalar fields

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21
  (Poisson brackets), pp. 86–87.
  <https://books.google.com/books?id=XehUpGiM6FIC&pg=PA86>
  [ref: dirac_principles_1958]

-/

public section

namespace QuantumMechanics

open Complex ClassicalMechanics

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] {n : ℕ}

/-!

## A. Linear observables of a particle

-/

/-- For any real value of the reduced Planck constant `ℏ`, the commutator of two linear
combinations of position and momentum is `iℏ` times
their classical Poisson bracket times the identity. -/
lemma CCRSystem.dirac_correspondence_linearObservable {ℏ : ℝ}
    (S : CCRSystem (ℏ • Space.symplecticForm n) 𝒜) (x y : Space n × Space n) (p q : Space n) :
    S x * S y - S y * S x =
      (I * ℏ * poissonBracket (linearObservable x) (linearObservable y) p q) • (1 : 𝒜) := by
  rw [S.commutation_relation]
  simp [mul_assoc]

/-!

## B. Smeared scalar fields

-/

open MeasureTheory
open scoped SchwartzMap

/-- For any real value of the reduced Planck constant `ℏ`, the equal-time commutator of two
linear combinations of the smeared scalar field and its
smeared canonical momentum is `iℏ` times their classical Poisson bracket times the identity. -/
lemma CCRSystem.dirac_correspondence_smearedField {d : ℕ} {ℏ : ℝ}
    (S : CCRSystem (ℏ • ScalarField.symplecticForm d) 𝒜)
    (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    S x * S y - S y * S x =
      (I * ℏ * poissonBracket (ScalarField.smearedField x) (ScalarField.smearedField y) π φ) •
        (1 : 𝒜) := by
  rw [S.commutation_relation]
  simp [mul_assoc]

end QuantumMechanics
