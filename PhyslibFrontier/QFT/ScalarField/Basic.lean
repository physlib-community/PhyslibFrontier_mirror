/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ScalarField.SmearedField
public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.Basic
/-!

# The quantum scalar field and its classical limit

## i. Overview

A quantum real scalar field at a fixed time has a field operator `φ(r)` and a canonical momentum
`π(r)` at each point `r` of space. They satisfy the equal-time commutation relations
`[φ(r), π(r')] = iℏδ(r - r')`. For a pair `x = (f, g)` of test functions, the smeared field operator
is `∫ f φ + ∫ g π`. Its exponential `W ℏ x = e^{i(∫ f φ + ∫ g π)}` is a Weyl operator. In terms of
the Weyl operators, the commutation relations are the Weyl relations for the form
`ℏ • ScalarField.symplecticForm d`.

So we describe a quantum scalar field by its Weyl operators `W ℏ x`. Planck's constant `ℏ` is a
parameter. The time evolution of the field is not treated here.

As `ℏ → 0`, the commutators divided by `iℏ` tend to the Poisson brackets of the classical scalar
field. This is Dirac's correspondence between quantum and classical observables. It holds for every
such family of Weyl operators. One example is `WeylSystem.twistedRegularRepresentation` for the form
above at each value of `ℏ`.

The corresponding result for states is in `PhyslibFrontier/QFT/ScalarField/CoherentState.lean`. It
also needs a vacuum with Gaussian fluctuations. The twisted regular representation has no such
vacuum, so it is an example only for the commutators.

## ii. Key results

- `QuantumScalarField` : the Weyl operators of a scalar field, for every value of `ℏ`.
- `QuantumScalarField.equal_time_commutation_relation` : the equal-time commutation relations of the
  Weyl operators of the field and of the momentum.
- `QuantumScalarField.dirac_correspondence_smearedField` : commutators divided by `iℏ` tend to the
  Poisson brackets of the classical field.

## iii. Table of contents

- A. The quantum scalar field
- B. The equal-time commutation relations
- C. Commutators and Poisson brackets

## iv. References

* C. J. Fewster and K. Rejzner, Algebraic Quantum Field Theory -- an introduction, Section 3,
  equation (6) (the equal-time commutation relations of the free scalar field, with `ℏ = 1`),
  https://ar5iv.labs.arxiv.org/html/1904.04051#S3.E6. [ref: fewster_rejzner_2019]
* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21 (commutators
  correspond to `iℏ` times Poisson brackets). [ref: dirac_principles_1958]
* N. P. Landsman, Between classical and quantum, Section 4.3, equation (4.25) (as `ℏ → 0`,
  commutators divided by `iℏ` tend in norm to quantized Poisson brackets, up to the sign convention
  for the bracket). A footnote there credits the analogy to Dirac.
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S4.E25. [ref: landsman_2005]
* Wikipedia contributors, Canonical quantization, section Classical and quantum brackets (Poisson
  brackets are replaced by commutators divided by `iℏ`).
  <https://en.wikipedia.org/wiki/Canonical_quantization#Classical_and_quantum_brackets>.
  [ref: wikipedia_canonical_quantization]

-/

@[expose] public section

open Complex Filter MeasureTheory QuantumMechanics Topology
open scoped SchwartzMap

/-!

## A. The quantum scalar field

-/

/-- A quantum real scalar field in `d` space dimensions at a fixed time, with Planck's constant `ℏ`
as a parameter. It is given by Weyl operators `W ℏ x` in the algebra `A`, one for each pair
`x = (f, g)` of test functions. They stand for `e^{i(∫ f φ + ∫ g π)}`, with the field operator `φ`
and its canonical momentum `π`. -/
abbrev QuantumScalarField (d : ℕ) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Type _ :=
  WeylSystem.HbarFamily (ScalarField.symplecticForm d) A

namespace QuantumScalarField

open ScalarField

variable {d : ℕ}

/-!

## B. The equal-time commutation relations

-/

/-- The equal-time commutation relations of a quantum scalar field, for Weyl operators. Exchanging
the exponential `W ℏ (f, 0)` of the smeared field with the exponential `W ℏ (0, g)` of the smeared
momentum gives the phase `e^{-iℏ∫ f g}`. This is the exponentiated form of
`[φ(r), π(r')] = iℏδ(r - r')`. -/
lemma equal_time_commutation_relation {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (W : QuantumScalarField d A) (ℏ : ℝ) (f g : 𝓢(Space d, ℝ)) :
    W ℏ (f, 0) * W ℏ (0, g) =
      cexp (-(I * (ℏ * ∫ r, f r * g r : ℝ))) • (W ℏ (0, g) * W ℏ (f, 0)) := by
  rw [(W ℏ).apply_mul_apply, (W ℏ).apply_mul_apply, smul_smul, ← Complex.exp_add,
    add_comm (0, g) (f, 0)]
  congr 2
  simp only [LinearMap.smul_apply, symplecticForm_apply, smul_eq_mul]
  simp [mul_comm (g _)]
  ring

/-!

## C. Commutators and Poisson brackets

-/

/-- Dirac's correspondence for a quantum scalar field. As `ℏ → 0`, the commutator of the Weyl
operators of two pairs `x` and `y` of test functions, divided by `iℏ`, tends in norm to
`-{smearedField x, smearedField y} • W ℏ (x + y)`. Here `{·, ·}` is the Poisson bracket of the
classical scalar field. It is evaluated at a field `φ` with momentum `π`, but it is the same for
all of them. The correspondence is due to Dirac (The Principles of Quantum Mechanics,
section 21). -/
lemma dirac_correspondence_smearedField {𝒜 : Type*} [CStarAlgebra 𝒜]
    (W : QuantumScalarField d 𝒜) (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (π φ : Space d →₂[volume] ℝ) :
    Tendsto (fun ℏ : ℝ => ‖(I * ℏ)⁻¹ • (W ℏ x * W ℏ y - W ℏ y * W ℏ x) +
        (ClassicalMechanics.poissonBracket (smearedField x) (smearedField y) π φ : ℂ) •
          W ℏ (x + y)‖)
      (𝓝[≠] 0) (𝓝 0) := by
  simpa using W.dirac_correspondence (symplecticForm_isAlt d) x y

end QuantumScalarField
