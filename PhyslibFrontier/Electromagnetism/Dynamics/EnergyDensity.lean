/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import PhyslibFrontier.Electromagnetism.Kinematics.ElectricField
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.SpaceAndTime.Time.Derivatives
/-!

# The energy density of the electromagnetic field

## i. Overview

The electromagnetic field carries energy. In vacuum, the energy per unit volume stored in the
field is `1 / 2 * (𝓕.ε₀ * ‖E‖ ^ 2 + 1 / 𝓕.μ₀ * ‖B‖ ^ 2)`. Here `E` is the electric field and `B`
the magnetic field. The constants `𝓕.ε₀` and `𝓕.μ₀` are the permittivity and the permeability of
free space.

We work in `d` dimensions. There the magnetic field is Physlib's magnetic field matrix
`ElectromagneticPotential.magneticFieldMatrix`, which is antisymmetric. Each of its independent
entries appears twice in the sum of the squares of all its entries. So the magnetic part of the
energy density is `1 / (4 * 𝓕.μ₀)` times this sum.

Physlib's Hamiltonian density `ElectromagneticPotential.hamiltonian` is a different quantity. It
contains the scalar and vector potentials, so it depends on the choice of gauge. The energy
density depends only on the electric and magnetic fields, so it is gauge invariant.

## ii. Key results

- `ElectromagneticPotential.energyDensity` : the energy density of the electromagnetic field.
- `ElectromagneticPotential.energyDensity_nonneg` : the energy density is never negative.
- `ElectromagneticPotential.energyDensity_eq_electricField_magneticField` : in three
  dimensions, the energy density in terms of the electric and magnetic field vectors.
- `ElectromagneticPotential.time_deriv_energyDensity` : the rate of change of the energy density
  at a point.

## iii. Table of contents

- A. The energy density
- B. The energy density in three dimensions
- C. The time derivative of the energy density

## iv. References

* J. H. Poynting, On the Transfer of Energy in the Electromagnetic Field, Phil. Trans. R. Soc.
  Lond. 175 (1884), 343–361, p. 344 (Maxwell's expression for the electric and magnetic energy
  per unit volume of the electromagnetic field, used in deriving Poynting's theorem).
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rstl.1884.0016#page=2>. [ref: poynting_1884]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem and the
  energy density of the electromagnetic field). [ref: jackson1999classical]
* Wikipedia contributors, Poynting vector, section Formulation in terms of microscopic fields
  (the energy density `1 / 2 * (𝓕.ε₀ * ‖E‖ ^ 2 + 1 / 𝓕.μ₀ * ‖B‖ ^ 2)` in vacuum, see
  `energyDensity_eq_electricField_magneticField`).
  <https://en.wikipedia.org/wiki/Poynting_vector#Formulation_in_terms_of_microscopic_fields>.
  [ref: wikipedia_poynting_vector]

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The energy density

-/

/-- The energy per unit volume stored in the electromagnetic field, the sum of an electric and a
magnetic part. The magnetic part sums the squares of all entries of the magnetic field matrix.
This sum counts each independent entry twice. So the magnetic part is the sum divided by four
times the permeability `𝓕.μ₀` of free space, rather than by twice the permeability. -/
noncomputable def energyDensity (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) : ℝ :=
  1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
    1 / (2 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) ^ 2)

lemma energyDensity_def (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) :
    A.energyDensity 𝓕 t x = 1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
      1 / (2 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) ^ 2) := rfl

/-- The field energy density splits into electric and magnetic contributions. -/
lemma energyDensity_eq_add (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) :
    A.energyDensity 𝓕 t x = 𝓕.ε₀ / 2 * ‖A.electricField 𝓕.c t x‖ ^ 2 +
      1 / (4 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) ^ 2 := by
  rw [energyDensity_def]
  ring

open scoped InnerProductSpace in
/-- Superposition adds electric and magnetic interference terms to the individual
energy densities. -/
lemma energyDensity_add (𝓕 : FreeSpace) {A B : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (t : Time) (x : Space d) :
    (A + B).energyDensity 𝓕 t x = A.energyDensity 𝓕 t x + B.energyDensity 𝓕 t x +
      𝓕.ε₀ * ⟪A.electricField 𝓕.c t x, B.electricField 𝓕.c t x⟫_ℝ +
      1 / (2 * 𝓕.μ₀) * (∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
        B.magneticFieldMatrix 𝓕.c t x (i, j)) := by
  simp only [energyDensity_def, electricField_add hA hB, magneticFieldMatrix_add hA hB,
    Pi.add_apply, norm_add_sq_real, add_sq, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- The energy density of the electromagnetic field is never negative. -/
lemma energyDensity_nonneg (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) : 0 ≤ A.energyDensity 𝓕 t x := by
  have := 𝓕.ε₀_pos
  have := 𝓕.μ₀_pos
  rw [energyDensity_def]
  positivity

/-!

## B. The energy density in three dimensions

-/

/-- In three dimensions, the energy density is `1 / 2 * (𝓕.ε₀ * ‖E‖ ^ 2 + 1 / 𝓕.μ₀ * ‖B‖ ^ 2)`,
where `E` and `B` are the electric and magnetic fields and `𝓕.ε₀` and `𝓕.μ₀` are the permittivity
and permeability of free space. -/
lemma energyDensity_eq_electricField_magneticField (𝓕 : FreeSpace) {A : ElectromagneticPotential}
    (hA : Differentiable ℝ A) (t : Time) (x : Space) :
    A.energyDensity 𝓕 t x = 1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
      1 / 𝓕.μ₀ * ‖A.magneticField 𝓕.c t x‖ ^ 2) := by
  rw [energyDensity_def, EuclideanSpace.norm_sq_eq (A.magneticField 𝓕.c t x),
    magneticField_eq_magneticFieldMatrix A hA]
  simp [Fin.sum_univ_three, magneticFieldMatrix_antisymm A t x 1 0,
    magneticFieldMatrix_antisymm A t x 2 0, magneticFieldMatrix_antisymm A t x 2 1]
  ring

/-!

## C. The time derivative of the energy density

-/

open Time in
/-- The energy density at a point changes in time at the rate at which the electric field and
the magnetic field matrix change, weighted by the fields themselves. -/
lemma time_deriv_energyDensity (𝓕 : FreeSpace) {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 2 A) (t : Time) (x : Space d) :
    ∂ₜ (fun t => A.energyDensity 𝓕 t x) t =
      𝓕.ε₀ * ∑ i, A.electricField 𝓕.c t x i * ∂ₜ (A.electricField 𝓕.c · x) t i +
      1 / (2 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
        ∂ₜ (A.magneticFieldMatrix 𝓕.c · x (i, j)) t := by
  have hE : ∀ i, DifferentiableAt ℝ (fun t => A.electricField 𝓕.c t x i) t := fun i =>
    (by fun_prop : Differentiable ℝ fun t => A.electricField 𝓕.c t x i) t
  have hB : ∀ ij, DifferentiableAt ℝ (fun t => A.magneticFieldMatrix 𝓕.c t x ij) t := fun ij =>
    (by fun_prop : Differentiable ℝ fun t => A.magneticFieldMatrix 𝓕.c t x ij) t
  have hfun : (fun t => A.energyDensity 𝓕 t x) = fun t =>
      𝓕.ε₀ / 2 * ∑ i, (A.electricField 𝓕.c t x i) ^ 2 +
        1 / (4 * 𝓕.μ₀) * ∑ i, ∑ j, (A.magneticFieldMatrix 𝓕.c t x (i, j)) ^ 2 := by
    funext t
    rw [energyDensity_eq_add, EuclideanSpace.norm_sq_eq]
    simp
  have hEd : ∀ i, DifferentiableAt ℝ (fun s => A.electricField 𝓕.c s x i ^ 2) t := fun i =>
    (hE i).pow 2
  have hBd : ∀ i j, DifferentiableAt ℝ (fun s => A.magneticFieldMatrix 𝓕.c s x (i, j) ^ 2) t :=
    fun i j => (hB (i, j)).pow 2
  have hBs : DifferentiableAt ℝ
      (fun s => ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c s x (i, j) ^ 2) t :=
    .fun_sum fun i _ => .fun_sum fun j _ => hBd i j
  have hin : ∀ i, ∂ₜ (fun a => ∑ j, A.magneticFieldMatrix 𝓕.c a x (i, j) ^ 2) t =
      ∑ j, ∂ₜ (fun a => A.magneticFieldMatrix 𝓕.c a x (i, j) ^ 2) t := fun i =>
    Time.deriv_fun_sum _ _ fun j _ => hBd i j
  have hEv : Differentiable ℝ (A.electricField 𝓕.c · x) := by fun_prop
  rw [hfun, Time.deriv_add _ _ (.const_mul (.fun_sum fun i _ => hEd i) _) (.const_mul hBs _),
    Time.deriv_const_mul _ (.fun_sum fun i _ => hEd i), Time.deriv_const_mul _ hBs,
    Time.deriv_fun_sum _ _ fun i _ => hEd i,
    Time.deriv_fun_sum _ _ fun i _ => .fun_sum fun j _ => hBd i j]
  simp only [hin, Time.deriv_sq (hE _), Time.deriv_sq (hB _), Time.deriv_euclid hEv, mul_assoc,
    ← Finset.mul_sum]
  ring

end ElectromagneticPotential

end Electromagnetism
