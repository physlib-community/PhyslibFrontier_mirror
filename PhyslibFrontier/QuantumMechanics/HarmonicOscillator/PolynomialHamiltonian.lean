/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates
public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.SchrodingerRepresentation
/-!

# The harmonic oscillator in the polynomial CCR algebra

## i. Overview

The energy of an anisotropic oscillator is a quadratic polynomial in the canonical fields.
The momentum generator of the polynomial algebra is in units with `ℏ = 1`, so physical
momentum is `ℏ` times this generator. The kinetic energy therefore carries a factor of `ℏ²`.

The commutators with position and momentum hold independently of the representation.
In the Schrödinger representation the polynomial acts on Schwartz functions as the
Hamiltonian defined by the kinetic and potential operators on the Hilbert space.

## ii. Key results

- `HarmonicOscillator.polynomialHamiltonian` : the energy in the polynomial CCR algebra.
- `HarmonicOscillator.polynomialHamiltonian_commutator_position` : the velocity relation.
- `HarmonicOscillator.polynomialHamiltonian_commutator_momentum` : the restoring force relation.
- `HarmonicOscillator.polynomialOperator_polynomialHamiltonian_le` : agreement on Schwartz states.

## iii. Table of contents

- A. The energy polynomial
- B. Canonical commutators
- C. Operators on the common domain
- D. The Schrödinger representation

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (canonical commutation
  relations). <https://doi.org/10.1007/978-1-4614-7116-5>. [ref: hall2013quantum]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.HarmonicOscillator

open Complex Constants PolynomialCCRAlgebra CCRRepresentation
open MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

variable {d : ℕ} (Q : HarmonicOscillator d) (i j : Fin d)

local notation "A" => ccrSystem (Space.symplecticForm d)

/-!

## A. The energy polynomial

-/

/-- The energy of the harmonic oscillator along the `i`-th axis in the polynomial CCR algebra.
-/
def axisPolynomialHamiltonian : PolynomialCCRAlgebra (Space.symplecticForm d) :=
  ((ℏ ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ((A).momentum i) ^ 2 +
    ((2⁻¹ * Q.m * Q.ω i ^ 2 : ℝ) : ℂ) • ((A).position i) ^ 2

lemma axisPolynomialHamiltonian_eq : Q.axisPolynomialHamiltonian i =
    ((ℏ ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ((A).momentum i) ^ 2 +
      ((2⁻¹ * Q.m * Q.ω i ^ 2 : ℝ) : ℂ) • ((A).position i) ^ 2 := rfl

/-- The Hamiltonian of the harmonic oscillator as a polynomial in the canonical fields. -/
def polynomialHamiltonian : PolynomialCCRAlgebra (Space.symplecticForm d) :=
  ∑ i, Q.axisPolynomialHamiltonian i

lemma polynomialHamiltonian_eq : Q.polynomialHamiltonian = ∑ i, Q.axisPolynomialHamiltonian i := rfl

/-- The harmonic oscillator energy along each axis is self-adjoint in the polynomial algebra. -/
@[simp]
lemma star_axisPolynomialHamiltonian :
    star (Q.axisPolynomialHamiltonian i) = Q.axisPolynomialHamiltonian i := by
  simp [axisPolynomialHamiltonian_eq, star_smul]

/-- The harmonic oscillator Hamiltonian is self-adjoint in the polynomial algebra. -/
@[simp]
lemma star_polynomialHamiltonian : star Q.polynomialHamiltonian = Q.polynomialHamiltonian := by
  simp [polynomialHamiltonian_eq, star_sum]

/-!

## B. Canonical commutators

-/

/-- The commutator of the harmonic oscillator energy along one axis with a canonical field is
linear in the position and momentum along that axis. -/
lemma axisPolynomialHamiltonian_commutator (x : Space d × Space d) :
    Q.axisPolynomialHamiltonian i * A x - A x * Q.axisPolynomialHamiltonian i =
      (-I * (ℏ : ℂ) ^ 2 / Q.m * x.1 i) • (A).momentum i +
      (I * Q.m * (Q.ω i : ℂ) ^ 2 * x.2 i) • (A).position i := by
  have hs (y : Space d × Space d) :
      A y ^ 2 * A x - A x * A y ^ 2 = (2 * I * Space.symplecticForm d y x) • A y := by
    calc
      _ = A y * (A y * A x - A x * A y) + (A y * A x - A x * A y) * A y := by
        noncomm_ring
      _ = _ := by
        rw [(A).commutation_relation, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
        module
  rw [axisPolynomialHamiltonian_eq, add_mul, mul_add, add_sub_add_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub,
    CCRSystem.position_eq, CCRSystem.momentum_eq, hs, hs, smul_smul, smul_smul]
  simp [Space.symplecticForm_apply]
  module

/-- The commutator of the harmonic oscillator Hamiltonian with position gives the velocity times
minus the imaginary unit and the reduced Planck constant. -/
lemma polynomialHamiltonian_commutator_position :
    Q.polynomialHamiltonian * (A).position j - (A).position j * Q.polynomialHamiltonian =
      (-I * (ℏ : ℂ) ^ 2 / Q.m) • (A).momentum j := by
  rw [polynomialHamiltonian_eq, CCRSystem.position_eq, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp [axisPolynomialHamiltonian_commutator, Space.basis_apply, apply_ite, ite_smul]

/-- The commutator of the harmonic oscillator Hamiltonian with momentum in inverse length units
gives the restoring force times minus the imaginary unit. -/
lemma polynomialHamiltonian_commutator_momentum :
    Q.polynomialHamiltonian * (A).momentum j - (A).momentum j * Q.polynomialHamiltonian =
      (I * Q.m * (Q.ω j : ℂ) ^ 2) • (A).position j := by
  rw [polynomialHamiltonian_eq, CCRSystem.momentum_eq, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp [axisPolynomialHamiltonian_commutator, Space.basis_apply, apply_ite, ite_smul]

/-!

## C. Operators on the common domain

-/

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H]

variable (R : CCRRepresentation (Space.symplecticForm d) H)

lemma polynomialRepresentation_axisPolynomialHamiltonian_apply (u : R.domain) :
    R.polynomialRepresentation (Q.axisPolynomialHamiltonian i) u =
      ((ℏ ^ 2 / (2 * Q.m) : ℝ) : ℂ) •
        R.polynomialRepresentation ((A).momentum i)
          (R.polynomialRepresentation ((A).momentum i) u) +
      ((2⁻¹ * Q.m * Q.ω i ^ 2 : ℝ) : ℂ) •
        R.polynomialRepresentation ((A).position i)
          (R.polynomialRepresentation ((A).position i) u) := by
  simp only [axisPolynomialHamiltonian_eq, pow_two, map_add, map_smul, map_mul,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]

lemma polynomialRepresentation_polynomialHamiltonian_apply (u : R.domain) :
    R.polynomialRepresentation Q.polynomialHamiltonian u =
      ∑ i, R.polynomialRepresentation (Q.axisPolynomialHamiltonian i) u := by
  rw [polynomialHamiltonian_eq, map_sum, LinearMap.sum_apply]

/-- In any CCR representation the harmonic oscillator Hamiltonian is symmetric on the common
domain. -/
lemma polynomialOperator_polynomialHamiltonian_isSymmetric :
    (R.polynomialOperator Q.polynomialHamiltonian).IsSymmetric :=
  R.polynomialOperator_isSymmetric Q.star_polynomialHamiltonian

/-- On the common domain of any CCR representation, the commutator of the harmonic oscillator
Hamiltonian with position equals the velocity times minus the imaginary unit and the reduced
Planck constant. -/
lemma polynomialRepresentation_polynomialHamiltonian_commutator_position (u : R.domain) :
    R.polynomialRepresentation Q.polynomialHamiltonian (R (Space.basis j, 0) u) -
      R (Space.basis j, 0) (R.polynomialRepresentation Q.polynomialHamiltonian u) =
      (-I * (ℏ : ℂ) ^ 2 / Q.m) • R (0, Space.basis j) u := by
  have h := congrArg R.polynomialRepresentation (Q.polynomialHamiltonian_commutator_position j)
  rw [map_sub, map_mul, map_mul, map_smul, CCRSystem.position_eq, CCRSystem.momentum_eq,
    polynomialRepresentation_ccrSystem, polynomialRepresentation_ccrSystem] at h
  exact DFunLike.congr_fun h u

/-- On the common domain of any CCR representation, the commutator of the harmonic oscillator
Hamiltonian with momentum in inverse length units equals the restoring force times minus the
imaginary unit. -/
lemma polynomialRepresentation_polynomialHamiltonian_commutator_momentum (u : R.domain) :
    R.polynomialRepresentation Q.polynomialHamiltonian (R (0, Space.basis j) u) -
      R (0, Space.basis j) (R.polynomialRepresentation Q.polynomialHamiltonian u) =
      (I * Q.m * (Q.ω j : ℂ) ^ 2) • R (Space.basis j, 0) u := by
  have h := congrArg R.polynomialRepresentation (Q.polynomialHamiltonian_commutator_momentum j)
  rw [map_sub, map_mul, map_mul, map_smul, CCRSystem.position_eq, CCRSystem.momentum_eq,
    polynomialRepresentation_ccrSystem, polynomialRepresentation_ccrSystem] at h
  exact DFunLike.congr_fun h u

/-!

## D. The Schrödinger representation

-/

/-- In the Schrödinger representation the harmonic oscillator energy along one axis acts by the
sum of the kinetic and potential energy operators along that axis. -/
lemma polynomialRepresentation_axisPolynomialHamiltonian (f : 𝓢(Space d, ℂ)) :
    (schrodingerRepresentation d).polynomialRepresentation (Q.axisPolynomialHamiltonian i)
      (schwartzEquiv volume f) = schwartzEquiv volume
        (((2 * Q.m : ℝ) : ℂ)⁻¹ • 𝐩 i (𝐩 i f) +
          ((2⁻¹ * Q.m * Q.ω i ^ 2 : ℝ) : ℂ) • 𝐱 i (𝐱 i f)) := by
  refine (Q.polynomialRepresentation_axisPolynomialHamiltonian_apply i
    (schrodingerRepresentation d) (schwartzEquiv volume f)).trans ?_
  simp only [
    polynomialRepresentation_schrodingerRepresentation_position,
    polynomialRepresentation_schrodingerRepresentation_momentum]
  have hc : ((ℏ ^ 2 / (2 * Q.m) : ℝ) : ℂ) * ((ℏ : ℂ)⁻¹ * (ℏ : ℂ)⁻¹) =
      ((2 * Q.m : ℝ) : ℂ)⁻¹ := by
    push_cast
    have h := ℏ_ofReal_ne_zero
    field_simp
  simp only [map_smul, map_add, smul_smul]
  rw [← hc]
  simp only [mul_smul]
  rfl

/-- The polynomial Hamiltonian acts on Schwartz functions as the sum of the harmonic oscillator
energies expressed in terms of number operators. -/
lemma polynomialRepresentation_polynomialHamiltonian (f : 𝓢(Space d, ℂ)) :
    (schrodingerRepresentation d).polynomialRepresentation Q.polynomialHamiltonian
      (schwartzEquiv volume f) = schwartzEquiv volume
        ((∑ j, ((ℏ * Q.ω j : ℝ) : ℂ) •
          (Q.numberCLM j + (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ 𝓢(Space d, ℂ))) f) := by
  refine (Q.polynomialRepresentation_polynomialHamiltonian_apply
    (schrodingerRepresentation d) (schwartzEquiv volume f)).trans ?_
  simp only [polynomialRepresentation_axisPolynomialHamiltonian]
  refine (map_sum (schwartzEquiv volume) (fun i : Fin d =>
    ((2 * Q.m : ℝ) : ℂ)⁻¹ • 𝐩 i (𝐩 i f) +
      ((2⁻¹ * Q.m * Q.ω i ^ 2 : ℝ) : ℂ) • 𝐱 i (𝐱 i f)) Finset.univ).symm.trans ?_
  apply congrArg (schwartzEquiv volume)
  ext x
  rw [Q.sum_number_apply, Q.potentialFunction_apply, ofReal_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [sum_apply, add_apply, smul_apply,
    smul_eq_mul, positionCLM_apply]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

/-- The Schrödinger operator of the energy polynomial is the restriction of the harmonic
oscillator Hamiltonian to Schwartz functions. -/
lemma polynomialOperator_polynomialHamiltonian_le :
    (schrodingerRepresentation d).polynomialOperator Q.polynomialHamiltonian ≤ Q.hamiltonian := by
  refine ⟨Q.schwartzSubmodule_le_hamiltonian_domain, fun u v huv => ?_⟩
  obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective u
  refine (congrArg Subtype.val (Q.polynomialRepresentation_polynomialHamiltonian f)).trans ?_
  have h := Q.schwartzSubmodule_le_hamiltonian_domain (schwartzEquiv volume f).property
  rw [← Q.hamiltonian_apply_schwartz f h]
  exact congrArg Q.hamiltonian (Subtype.ext huv)

/-- In the Schrödinger representation, each harmonic oscillator eigenstate has the same energy
under the polynomial Hamiltonian as under the usual oscillator Hamiltonian. -/
lemma polynomialRepresentation_polynomialHamiltonian_eigenstate (n : Fin d → ℕ) :
    (schrodingerRepresentation d).polynomialRepresentation Q.polynomialHamiltonian
      (Q.eigenstate n) = (Q.eigenEnergy n : ℂ) • Q.eigenstate n := by
  refine Subtype.ext ?_
  exact (@Q.polynomialOperator_polynomialHamiltonian_le.2 (Q.eigenstate n)
    ⟨Q.eigenstate n, Q.eigenstate_mem_hamiltonian_domain n⟩ rfl).trans
      (Q.hamiltonian_eigenstate n _)

end QuantumMechanics.HarmonicOscillator
