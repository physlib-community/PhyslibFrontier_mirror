/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.DiracCorrespondence
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
/-!

# Symmetric ordering and quadratic observables

## i. Overview

A product of two classical linear observables has no preferred order. We quantize it by
averaging the two orders of the corresponding field operators. For a particle this sends
position times momentum to half the anticommutator of position and momentum.
For a scalar field we take products of separately smeared fields at equal time, not products
at a single spatial point.

For these monomials Dirac's correspondence is exact. The classical product rule in
`ClassicalMechanics.poissonBracket_mul_linearObservable_mul_linearObservable` gives four
terms. Each contains a constant Poisson bracket and a product of two linear observables.
The commutator gives precisely these terms with each product symmetrically ordered and an
overall factor of `iℏ`. Keeping this factor makes commutativity at zero explicit.

## ii. Key results

- `CCRSystem.symmetricProduct` : symmetric ordering of a quadratic monomial.
- `CCRSystem.symmetricProduct_commutator_symmetricProduct` : closure under commutators.
- `CCRSystem.dirac_correspondence_symmetricProduct_linearObservable` : particle correspondence.
- `CCRSystem.dirac_correspondence_symmetricProduct_smearedField` : scalar field correspondence.

## iii. Table of contents

- A. Symmetric ordering
- B. Commutators
- C. Particle observables
- D. Equal-time field observables

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21,
  pp. 86–87 (commutators and Poisson brackets). [ref: dirac_principles_1958]

-/

@[expose] public section

namespace QuantumMechanics.CCRSystem

open Complex ClassicalMechanics

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-!

## A. Symmetric ordering

-/

section

variable (S : CCRSystem ω 𝒜)

/-- The symmetric product of two field operators, the average of the two possible orders. -/
noncomputable def symmetricProduct (x y : V) : 𝒜 :=
  (2 : ℂ)⁻¹ • (S x * S y + S y * S x)

lemma symmetricProduct_eq (x y : V) :
    S.symmetricProduct x y = (2 : ℂ)⁻¹ • (S x * S y + S y * S x) := rfl

lemma symmetricProduct_comm (x y : V) : S.symmetricProduct x y = S.symmetricProduct y x := by
  rw [symmetricProduct_eq, symmetricProduct_eq, add_comm]

@[simp]
lemma symmetricProduct_self (x : V) : S.symmetricProduct x x = S x ^ 2 := by
  rw [symmetricProduct_eq, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), pow_two]

/-- A symmetrically ordered quadratic observable is self-adjoint. -/
@[simp]
lemma star_symmetricProduct [StarModule ℂ 𝒜] (x y : V) :
    star (S.symmetricProduct x y) = S.symmetricProduct x y := by
  simp [symmetricProduct_eq, star_smul, add_comm]

end

/-!

## B. Commutators

-/

variable {ℏ : ℝ} (S : CCRSystem (ℏ • ω) 𝒜)

/-- The commutator of an ordered pair of fields with a single field is linear. -/
lemma mul_commutator_apply (x y z : V) :
    S x * S y * S z - S z * (S x * S y) =
      (I * ℏ) • ((ω x z : ℂ) • S y + (ω y z : ℂ) • S x) := by
  calc
    _ = (S x * S z - S z * S x) * S y + S x * (S y * S z - S z * S y) := by
      noncomm_ring
    _ = _ := by
      rw [S.commutation_relation, S.commutation_relation, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
      rw [smul_add, smul_smul, smul_smul]
      simp [mul_assoc]

/-- Symmetric ordering leaves the commutator of a quadratic monomial with a field unchanged. -/
lemma symmetricProduct_commutator_apply (x y z : V) :
    S.symmetricProduct x y * S z - S z * S.symmetricProduct x y =
      (I * ℏ) • ((ω x z : ℂ) • S y + (ω y z : ℂ) • S x) := by
  rw [symmetricProduct_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add,
    add_sub_add_comm, S.mul_commutator_apply, S.mul_commutator_apply y x, add_comm
      ((ω y z : ℂ) • S x), ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The commutator of two symmetrically ordered quadratic monomials is a sum of four
symmetrically ordered quadratic terms. -/
lemma symmetricProduct_commutator_symmetricProduct (x y z w : V) :
    S.symmetricProduct x y * S.symmetricProduct z w -
      S.symmetricProduct z w * S.symmetricProduct x y =
      (I * ℏ) • ((ω x z : ℂ) • S.symmetricProduct y w +
        (ω y z : ℂ) • S.symmetricProduct x w +
        (ω x w : ℂ) • S.symmetricProduct y z +
        (ω y w : ℂ) • S.symmetricProduct x z) := by
  let A := S.symmetricProduct x y
  calc
    _ = (2 : ℂ)⁻¹ • ((A * S z - S z * A) * S w + S z * (A * S w - S w * A) +
        (A * S w - S w * A) * S z + S w * (A * S z - S z * A)) := by
      rw [S.symmetricProduct_eq z w, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      dsimp only [A]
      noncomm_ring
    _ = _ := by
      dsimp only [A]
      rw [S.symmetricProduct_commutator_apply, S.symmetricProduct_commutator_apply]
      simp only [symmetricProduct_eq, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      module

/-!

## C. Particle observables

-/

variable {n : ℕ} (P : CCRSystem (ℏ • Space.symplecticForm n) 𝒜)

/-- Dirac's correspondence holds exactly for a symmetrically ordered quadratic particle
observable and a linear one. -/
lemma dirac_correspondence_symmetricProduct_apply_linearObservable
    (x y z : Space n × Space n) (p q : Space n) :
    P.symmetricProduct x y * P z - P z * P.symmetricProduct x y =
      (I * ℏ) • ((poissonBracket (linearObservable x) (linearObservable z) p q : ℂ) • P y +
        (poissonBracket (linearObservable y) (linearObservable z) p q : ℂ) • P x) := by
  rw [P.symmetricProduct_commutator_apply]
  simp

/-- Dirac's correspondence holds exactly for two symmetrically ordered quadratic particle
observables. -/
lemma dirac_correspondence_symmetricProduct_linearObservable
    (x y z w : Space n × Space n) (p q : Space n) :
    P.symmetricProduct x y * P.symmetricProduct z w -
      P.symmetricProduct z w * P.symmetricProduct x y =
      (I * ℏ) • ((poissonBracket (linearObservable x) (linearObservable z) p q : ℂ) •
          P.symmetricProduct y w +
        (poissonBracket (linearObservable y) (linearObservable z) p q : ℂ) •
          P.symmetricProduct x w +
        (poissonBracket (linearObservable x) (linearObservable w) p q : ℂ) •
          P.symmetricProduct y z +
        (poissonBracket (linearObservable y) (linearObservable w) p q : ℂ) •
          P.symmetricProduct x z) := by
  rw [P.symmetricProduct_commutator_symmetricProduct]
  simp

/-!

## D. Equal-time field observables

-/

open MeasureTheory
open scoped SchwartzMap

variable {d : ℕ} (F : CCRSystem (ℏ • ScalarField.symplecticForm d) 𝒜)

/-- Dirac's correspondence holds exactly for a symmetric product of two smeared fields
and a third smeared field at equal time. -/
lemma dirac_correspondence_symmetricProduct_apply_smearedField
    (x y z : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    F.symmetricProduct x y * F z - F z * F.symmetricProduct x y =
      (I * ℏ) • ((poissonBracket (ScalarField.smearedField x) (ScalarField.smearedField z)
          π φ : ℂ) • F y +
        (poissonBracket (ScalarField.smearedField y) (ScalarField.smearedField z)
          π φ : ℂ) • F x) := by
  rw [F.symmetricProduct_commutator_apply]
  simp

/-- Dirac's correspondence holds exactly for two symmetric products of two smeared fields
each at equal time. -/
lemma dirac_correspondence_symmetricProduct_smearedField
    (x y z w : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ) :
    F.symmetricProduct x y * F.symmetricProduct z w -
      F.symmetricProduct z w * F.symmetricProduct x y =
      (I * ℏ) • ((poissonBracket (ScalarField.smearedField x) (ScalarField.smearedField z)
          π φ : ℂ) • F.symmetricProduct y w +
        (poissonBracket (ScalarField.smearedField y) (ScalarField.smearedField z) π φ : ℂ) •
          F.symmetricProduct x w +
        (poissonBracket (ScalarField.smearedField x) (ScalarField.smearedField w) π φ : ℂ) •
          F.symmetricProduct y z +
        (poissonBracket (ScalarField.smearedField y) (ScalarField.smearedField w) π φ : ℂ) •
          F.symmetricProduct x z) := by
  rw [F.symmetricProduct_commutator_symmetricProduct]
  simp

end QuantumMechanics.CCRSystem
