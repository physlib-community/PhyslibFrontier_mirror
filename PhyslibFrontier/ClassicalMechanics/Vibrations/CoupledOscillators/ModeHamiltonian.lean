/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ScalarField.SmearedField
public import PhyslibFrontier.ClassicalMechanics.Vibrations.CoupledOscillators.Basic
/-!

# Energy of coupled oscillator modes

## i. Overview

We write the energy of coupled harmonic oscillators as a finite quadratic sum of linear
observables. The position of oscillator `i` is the linear observable with label `x i`, and its
momentum the one with label `y i`. The labels can be particle coordinates or pairs of test
functions of an equal-time scalar field. In the field case each oscillator is one collective
degree of freedom of the field, as for a lattice discretization. In a CCR system the same
quadratic sum is quantized by symmetric ordering, `QuantumMechanics.CCRSystem.quantizeQuadratic`,
and generates the Heisenberg equations `QuantumMechanics.CCRSystem.quadraticDerivation`.

When the labels are canonical, Hamilton's equations are those of coupled oscillators. The
velocity of each oscillator is its momentum over its mass. The rate of its momentum is the
force `-∑ K i j xⱼ`.

## ii. Key results

- `ClassicalMechanics.CoupledOscillators.modeHamiltonian` : the energy as a quadratic sum.
- `ClassicalMechanics.CoupledOscillators.poissonBracket_smearedField_modeHamiltonian` :
  the Hamiltonian rate of any smeared field.
- `ClassicalMechanics.CoupledOscillators.poissonBracket_smearedField_momentum_modeHamiltonian` :
  the coupled restoring forces for canonical field modes.

## iii. Table of contents

- A. Energy as a quadratic sum
- B. Hamiltonian rates
- C. Canonical field modes

## iv. References

* L. D. Landau and E. M. Lifshitz, Mechanics, 3rd ed., section 23 (oscillations of systems
  with more than one degree of freedom). [ref: landau_mechanics]
* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Section 40
  (Poisson brackets). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.CoupledOscillators

variable {ι : Type*} [Fintype ι] (C : CoupledOscillators ι)

/-!

## A. Energy as a quadratic sum

-/

variable {V : Type*}

/-- The energy of coupled oscillators with position labels `x i` and momentum labels `y i`.
The kinetic term of oscillator `i` is indexed by `Sum.inl i`, and the potential term
coupling oscillators `i` and `j` by `Sum.inr (i, j)`. -/
noncomputable def modeHamiltonian (x y : ι → V) : QuadraticObservable V (ι ⊕ ι × ι) where
  coefficient := Sum.elim (fun i => (C.m i)⁻¹ / 2) (fun ij => C.K ij.1 ij.2 / 2)
  label := Sum.elim (fun i _ => y i) (fun ij b => if b then x ij.1 else x ij.2)

@[simp]
lemma modeHamiltonian_coefficient_inl (x y : ι → V) (i : ι) :
    (C.modeHamiltonian x y).coefficient (Sum.inl i) = (C.m i)⁻¹ / 2 := rfl

@[simp]
lemma modeHamiltonian_label_inl (x y : ι → V) (i : ι) (b : Bool) :
    (C.modeHamiltonian x y).label (Sum.inl i) b = y i := rfl

@[simp]
lemma modeHamiltonian_coefficient_inr (x y : ι → V) (i j : ι) :
    (C.modeHamiltonian x y).coefficient (Sum.inr (i, j)) = C.K i j / 2 := rfl

@[simp]
lemma modeHamiltonian_label_inr_true (x y : ι → V) (i j : ι) :
    (C.modeHamiltonian x y).label (Sum.inr (i, j)) true = x i := rfl

@[simp]
lemma modeHamiltonian_label_inr_false (x y : ι → V) (i j : ι) :
    (C.modeHamiltonian x y).label (Sum.inr (i, j)) false = x j := rfl

variable? {X : Type*} [HilbertConfigurationSpace X] =>
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- The energy of coupled oscillators is the sum of their kinetic energies and of the
quadratic potential energy given by the stiffness matrix. -/
lemma evaluate_modeHamiltonian (x y : ι → V) (L : V → X → X → ℝ) (p q : X) :
    (C.modeHamiltonian x y).evaluate L p q =
      ∑ i, L (y i) p q ^ 2 / (2 * C.m i) + (∑ i, ∑ j, C.K i j * L (x i) p q * L (x j) p q) / 2 := by
  rw [QuadraticObservable.evaluate_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_div, Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _]
  simp only [modeHamiltonian_coefficient_inl, modeHamiltonian_label_inl,
    modeHamiltonian_coefficient_inr, modeHamiltonian_label_inr_true,
    modeHamiltonian_label_inr_false]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-!

## B. Hamiltonian rates

-/

variable [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-- The Hamiltonian rate of a linear observable for coupled oscillators depends only on its
Poisson brackets with the positions and momenta of the oscillators. -/
lemma poissonBracket_modeHamiltonian (x y : ι → V) (z : V) (L : V → X → X → ℝ) (p q : X)
    (hp : ∀ a, DifferentiableAt ℝ (fun r => L a r q) p)
    (hq : ∀ a, DifferentiableAt ℝ (L a p) q)
    (hω : ∀ a b, poissonBracket (L a) (L b) p q = ω a b) :
    poissonBracket (L z) ((C.modeHamiltonian x y).evaluate L) p q =
      ∑ i, (C.m i)⁻¹ * ω z (y i) * L (y i) p q +
        ∑ i, ∑ j, C.K i j * ω z (x i) * L (x j) p q := by
  rw [QuadraticObservable.poissonBracket_linear_evaluate _ L ω z p q hp hq hω,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [modeHamiltonian_coefficient_inl, modeHamiltonian_label_inl,
    modeHamiltonian_coefficient_inr, modeHamiltonian_label_inr_true,
    modeHamiltonian_label_inr_false, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => C.K i j / 2 * (ω z (x j) * L (x i) p q)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C.K_comm j i]
    ring

/-- The Hamiltonian rate of a linear particle observable for coupled oscillators is given by
its canonical symplectic pairings with the positions and momenta of the oscillators. -/
lemma poissonBracket_linearObservable_modeHamiltonian {n : ℕ} (x y : ι → Space n × Space n)
    (z : Space n × Space n) (p q : Space n) :
    poissonBracket (linearObservable z) ((C.modeHamiltonian x y).evaluate linearObservable) p q =
      ∑ i, (C.m i)⁻¹ * Space.symplecticForm n z (y i) * linearObservable (y i) p q +
        ∑ i, ∑ j, C.K i j * Space.symplecticForm n z (x i) * linearObservable (x j) p q := by
  apply poissonBracket_modeHamiltonian
  · exact fun a => (hasGradientAt_linearObservable_momentum a p q).differentiableAt
  · exact fun a => (hasGradientAt_linearObservable_position a p q).differentiableAt
  · intros; simp

open MeasureTheory ScalarField
open scoped SchwartzMap

variable {d : ℕ} (x y : ι → 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : Space d →₂[volume] ℝ)

/-- The Hamiltonian rate of a smeared field for coupled oscillator modes of a scalar field is
given by its equal-time symplectic pairings with the positions and momenta of the modes. -/
lemma poissonBracket_smearedField_modeHamiltonian (z : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) :
    poissonBracket (smearedField z) ((C.modeHamiltonian x y).evaluate smearedField) π φ =
      ∑ i, (C.m i)⁻¹ * symplecticForm d z (y i) * smearedField (y i) π φ +
        ∑ i, ∑ j, C.K i j * symplecticForm d z (x i) * smearedField (x j) π φ := by
  apply poissonBracket_modeHamiltonian
  · intro a
    rw [smearedField_eq_linearObservable]
    exact (hasGradientAt_linearObservable_momentum _ π φ).differentiableAt
  · intro a
    rw [smearedField_eq_linearObservable]
    exact (hasGradientAt_linearObservable_position _ π φ).differentiableAt
  · exact fun a b => poissonBracket_smearedField a b π φ

/-!

## C. Canonical field modes

The labels are canonical when the position of each mode pairs to one with its own momentum,
and all other pairings of positions and momenta vanish.

-/

variable [DecidableEq ι]

/-- The Hamiltonian rate of the field position of a canonical coupled mode is its momentum
divided by its mass. -/
lemma poissonBracket_smearedField_position_modeHamiltonian
    (hxy : ∀ i j, symplecticForm d (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, symplecticForm d (x i) (x j) = 0) (k : ι) :
    poissonBracket (smearedField (x k)) ((C.modeHamiltonian x y).evaluate smearedField) π φ =
      (C.m k)⁻¹ * smearedField (y k) π φ := by
  simp [C.poissonBracket_smearedField_modeHamiltonian, hxy, hxx]

/-- The Hamiltonian rate of the field momentum of a canonical coupled mode is the restoring
force given by the stiffness matrix. -/
lemma poissonBracket_smearedField_momentum_modeHamiltonian
    (hxy : ∀ i j, symplecticForm d (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, symplecticForm d (y i) (y j) = 0) (k : ι) :
    poissonBracket (smearedField (y k)) ((C.modeHamiltonian x y).evaluate smearedField) π φ =
      -∑ j, C.K k j * smearedField (x j) π φ := by
  have h (i : ι) : symplecticForm d (y k) (x i) = -if i = k then 1 else 0 := by
    rw [← hxy, (symplecticForm_isAlt d).neg_eq]
  simp [C.poissonBracket_smearedField_modeHamiltonian, h, hyy]

end ClassicalMechanics.CoupledOscillators
