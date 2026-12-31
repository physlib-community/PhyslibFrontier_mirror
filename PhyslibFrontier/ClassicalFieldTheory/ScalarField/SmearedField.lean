/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ScalarField.Basic
public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.QuadraticObservable
/-!

# Smeared classical scalar fields and their Poisson brackets

## i. Overview

A classical real scalar field at a fixed time is a point of an infinite-dimensional phase space.
The position variable is the field `φ`, a function on space. The momentum variable is the canonical
momentum `π`, another function on space. For the free field, `π` is the time derivative of `φ`.

The basic observables are the smeared fields `∫ f φ + ∫ g π`, for a pair `x = (f, g)` of test
functions. They are the linear observables on this phase space. In the classical limit of quantum
field theory they are the counterparts of the field operators.

We take `φ` and `π` to be square-integrable. Then the phase space is built on the real Hilbert space
`L²`, and Physlib's Poisson bracket `ClassicalMechanics.poissonBracket` applies to it. The gradients
in the bracket are the functional derivatives of field theory. For instance, the functional
derivative of `∫ f φ` with respect to `φ` is `f`.

The Poisson bracket of two smeared fields is the symplectic form of their test functions,
`∫ f g' - ∫ g f'`. With the test functions removed, this is the canonical Poisson bracket
`{φ(r), π(r')} = δ(r - r')`.

## ii. Key results

- `ScalarField.smearedField` : the observable `∫ f φ + ∫ g π`.
- `ScalarField.poissonBracket_smearedField` : the Poisson bracket of two smeared fields is the
  symplectic form of their test functions.
- `ScalarField.smearedField_toLp` : the smeared field as a value of the symplectic form.
- `ScalarField.poissonBracket_smearedField_evaluate` : the Poisson bracket of a smeared field with
  a quadratic sum of smeared fields.

## iii. Table of contents

- A. Smeared fields
- B. Poisson brackets of smeared fields
- C. Products of smeared fields

## iv. References

* C. J. Fewster and K. Rejzner, Algebraic Quantum Field Theory -- an introduction, Section 4.2,
  equation (27) (the smeared field as an observable of the classical scalar field),
  https://ar5iv.labs.arxiv.org/html/1904.04051#S4.E27. [ref: fewster_rejzner_2019]

-/

@[expose] public section

namespace ScalarField

open MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {d : ℕ}

/-!

## A. Smeared fields

-/

/-- The smeared field `∫ f φ + ∫ g π` of a classical real scalar field `φ` with canonical momentum
`π`, for a pair `x = (f, g)` of test functions. It is the linear observable on the phase space of
the field with coefficient vector `(f, g)`. The momentum `π` is the first argument, as in
`ClassicalMechanics.poissonBracket`. -/
noncomputable def smearedField (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    ℝ :=
  ClassicalMechanics.linearObservable (x.1.toLp 2, x.2.toLp 2) π φ

/-- A smeared field is a linear observable with the two test functions as coefficients. -/
lemma smearedField_eq_linearObservable (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) :
    smearedField x = ClassicalMechanics.linearObservable
      (x.1.toLp 2 volume, x.2.toLp 2 volume) := rfl

/-- The smeared field of a pair `x = (f, g)` of test functions is `∫ f φ + ∫ g π`, for the field `φ`
and its canonical momentum `π`. -/
lemma smearedField_apply (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    smearedField x π φ = (∫ r, x.1 r * φ r) + ∫ r, x.2 r * π r := by
  simp [smearedField, ClassicalMechanics.linearObservable_apply,
    SchwartzMap.inner_toL2_eq_integral_inner, mul_comm]

/-- When the field `φ` and its canonical momentum `π` are themselves test functions, the smeared
field of the pair `x` is the symplectic form of `(π, -φ)` and `x`. So the pair `(π, -φ)` stands for
the phase-space point with field `φ` and momentum `π`. -/
lemma smearedField_toLp (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) :
    smearedField x (π.toLp 2) (φ.toLp 2) = symplecticForm d (π, -φ) x := by
  have hn : (-φ).toLp 2 (volume : Measure (Space d)) = -φ.toLp 2 volume :=
    map_neg (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Space d))) φ
  simp only [smearedField, ClassicalMechanics.linearObservable_apply, symplecticForm_eq_inner, hn,
    inner_neg_left, sub_neg_eq_add]
  rw [add_comm, real_inner_comm (π.toLp 2 volume), real_inner_comm (φ.toLp 2 volume)]

/-!

## B. Poisson brackets of smeared fields

-/

/-- The Poisson bracket of the smeared fields of two pairs `x = (f, g)` and `y = (f', g')` of test
functions is the symplectic form `∫ f g' - ∫ g f'`. It is the same for every field `φ` and momentum
`π`. This is the smeared form of `{φ(r), π(r')} = δ(r - r')`. -/
@[simp]
lemma poissonBracket_smearedField (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (π φ : Space d →₂[volume] ℝ) :
    ClassicalMechanics.poissonBracket (smearedField x) (smearedField y) π φ =
      symplecticForm d x y :=
  ClassicalMechanics.poissonBracket_linearObservable _ _ π φ

/-- The Poisson bracket of two exponentiated smeared fields is minus the symplectic
pairing of the test functions times the product of the exponentials. -/
lemma complexPoissonBracket_exp_smearedField (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (π φ : Space d →₂[volume] ℝ) :
    ClassicalMechanics.complexPoissonBracket
      (fun r s => Complex.exp (Complex.I * smearedField x r s))
      (fun r s => Complex.exp (Complex.I * smearedField y r s)) π φ =
      -(symplecticForm d x y : ℂ) * Complex.exp (Complex.I * smearedField x π φ) *
        Complex.exp (Complex.I * smearedField y π φ) := by
  rw [symplecticForm_eq_inner, smearedField_eq_linearObservable, smearedField_eq_linearObservable,
    ClassicalMechanics.complexPoissonBracket_exp_linearObservable]

/-!

## C. Products of smeared fields

-/

open ClassicalMechanics

/-- The Poisson bracket of a product of two smeared fields with a third is linear in the
field and its momentum. -/
lemma poissonBracket_mul_smearedField
    (x y z : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (π φ : Space d →₂[volume] ℝ) :
    poissonBracket (fun π φ => smearedField x π φ * smearedField y π φ)
      (smearedField z) π φ =
      poissonBracket (smearedField x) (smearedField z) π φ * smearedField y π φ +
      poissonBracket (smearedField y) (smearedField z) π φ * smearedField x π φ := by
  simp only [smearedField_eq_linearObservable]
  exact poissonBracket_mul_linearObservable _ _ _ π φ

/-- The Poisson bracket of two products of two smeared fields each is a sum over the
four ways to pair a field from each product. -/
lemma poissonBracket_mul_smearedField_mul_smearedField
    (x y z w : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))
    (π φ : Space d →₂[volume] ℝ) :
    poissonBracket (fun π φ => smearedField x π φ * smearedField y π φ)
      (fun π φ => smearedField z π φ * smearedField w π φ) π φ =
      poissonBracket (smearedField x) (smearedField z) π φ *
        (smearedField y π φ * smearedField w π φ) +
      poissonBracket (smearedField y) (smearedField z) π φ *
        (smearedField x π φ * smearedField w π φ) +
      poissonBracket (smearedField x) (smearedField w) π φ *
        (smearedField y π φ * smearedField z π φ) +
      poissonBracket (smearedField y) (smearedField w) π φ *
        (smearedField x π φ * smearedField z π φ) := by
  simp only [smearedField_eq_linearObservable]
  exact poissonBracket_mul_linearObservable_mul_linearObservable _ _ _ _ π φ

/-- The equal-time Poisson bracket of quadratic sums of smeared fields pairs their
smearing functions with the field symplectic form. -/
lemma poissonBracket_evaluate_smearedField {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ClassicalMechanics.QuadraticObservable (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) ι)
    (B : ClassicalMechanics.QuadraticObservable (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) κ)
    (π φ : Space d →₂[volume] ℝ) :
    ClassicalMechanics.poissonBracket (A.evaluate smearedField) (B.evaluate smearedField) π φ =
      (A.bracket B (symplecticForm d)).evaluate smearedField π φ := by
  apply ClassicalMechanics.QuadraticObservable.poissonBracket_evaluate
  · intro x
    rw [smearedField_eq_linearObservable]
    exact (ClassicalMechanics.hasGradientAt_linearObservable_momentum _ π φ).differentiableAt
  · intro x
    rw [smearedField_eq_linearObservable]
    exact (ClassicalMechanics.hasGradientAt_linearObservable_position _ π φ).differentiableAt
  · exact fun x y => poissonBracket_smearedField x y π φ

/-- The equal-time Poisson bracket of a smeared field with a quadratic sum of smeared fields
is a linear combination of smeared fields. -/
lemma poissonBracket_smearedField_evaluate {ι : Type*} [Fintype ι]
    (A : ClassicalMechanics.QuadraticObservable (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) ι)
    (z : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    ClassicalMechanics.poissonBracket (smearedField z) (A.evaluate smearedField) π φ =
      ∑ i, A.coefficient i *
        (symplecticForm d z (A.label i true) * smearedField (A.label i false) π φ +
        symplecticForm d z (A.label i false) * smearedField (A.label i true) π φ) := by
  apply ClassicalMechanics.QuadraticObservable.poissonBracket_linear_evaluate
  · intro x
    rw [smearedField_eq_linearObservable]
    exact (ClassicalMechanics.hasGradientAt_linearObservable_momentum _ π φ).differentiableAt
  · intro x
    rw [smearedField_eq_linearObservable]
    exact (ClassicalMechanics.hasGradientAt_linearObservable_position _ π φ).differentiableAt
  · exact fun x y => poissonBracket_smearedField x y π φ

end ScalarField
