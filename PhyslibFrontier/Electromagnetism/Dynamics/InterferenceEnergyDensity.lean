/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity
public import PhyslibFrontier.Electromagnetism.Kinematics.EMPotential

/-!

# Interference energy density

## i. Overview

Superposing two fields changes the local energy density by a signed cross term
relative to the sum of their separate densities. This term is linear in each field.
It lets us account for interference one pair at a time in a multimode cavity.

## ii. Key results

- `ElectromagneticPotential.energyDensity_add_eq_add_interferenceEnergyDensity` :
  the energy balance for two fields.
- `ElectromagneticPotential.interferenceEnergyDensity_sum_right` : pairwise interference.

## iii. Table of contents

- A. Interference of two fields
- B. Interference with a finite superposition

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open scoped InnerProductSpace

variable {d : ℕ} (𝓕 : FreeSpace) (A B : ElectromagneticPotential d) (t : Time) (x : Space d)

/-!

## A. Interference of two fields

-/

/-- The cross term in the energy density of the fields of two potentials. -/
noncomputable def interferenceEnergyDensity : ℝ :=
  𝓕.ε₀ * ⟪A.electricField 𝓕.c t x, B.electricField 𝓕.c t x⟫_ℝ +
    1 / (2 * 𝓕.μ₀) * (∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
      B.magneticFieldMatrix 𝓕.c t x (i, j))

lemma interferenceEnergyDensity_def :
    interferenceEnergyDensity 𝓕 A B t x =
      𝓕.ε₀ * ⟪A.electricField 𝓕.c t x, B.electricField 𝓕.c t x⟫_ℝ +
        1 / (2 * 𝓕.μ₀) * (∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
          B.magneticFieldMatrix 𝓕.c t x (i, j)) := rfl

/-- Interchanging the two fields preserves the interference energy density. -/
lemma interferenceEnergyDensity_comm :
    interferenceEnergyDensity 𝓕 A B t x = interferenceEnergyDensity 𝓕 B A t x := by
  rw [interferenceEnergyDensity_def, interferenceEnergyDensity_def, real_inner_comm]
  simp only [mul_comm (A.magneticFieldMatrix _ _ _ _)]

@[simp]
lemma interferenceEnergyDensity_zero_right : interferenceEnergyDensity 𝓕 A 0 t x = 0 := by
  simp [interferenceEnergyDensity_def]

variable {A B}

/-- The energy density of two superposed fields equals the sum of their individual
energy densities plus their interference energy density. -/
lemma energyDensity_add_eq_add_interferenceEnergyDensity
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) :
    (A + B).energyDensity 𝓕 t x = A.energyDensity 𝓕 t x + B.energyDensity 𝓕 t x +
      interferenceEnergyDensity 𝓕 A B t x := by
  rw [energyDensity_add 𝓕 hA hB, interferenceEnergyDensity_def, add_assoc
    (A.energyDensity 𝓕 t x + _)]

variable (A)

/-- The interference energy density of one field with a sum of two fields is the sum of the
two pairwise interference energy densities. -/
lemma interferenceEnergyDensity_add_right {C : ElectromagneticPotential d}
    (hB : Differentiable ℝ B) (hC : Differentiable ℝ C) :
    interferenceEnergyDensity 𝓕 A (B + C) t x = interferenceEnergyDensity 𝓕 A B t x +
      interferenceEnergyDensity 𝓕 A C t x := by
  simp only [interferenceEnergyDensity_def, electricField_add hB hC, magneticFieldMatrix_add hB hC,
    Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  ring

/-!

## B. Interference with a finite superposition

-/

/-- The interference energy density of one field with a finite superposition is the
sum of the pairwise interference energy densities. -/
lemma interferenceEnergyDensity_sum_right {ι : Type*} (s : Finset ι)
    (P : ι → ElectromagneticPotential d) (hP : ∀ i ∈ s, Differentiable ℝ (P i)) :
    interferenceEnergyDensity 𝓕 A (∑ i ∈ s, P i) t x =
      ∑ i ∈ s, interferenceEnergyDensity 𝓕 A (P i) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hP
    have hs : Differentiable ℝ (∑ j ∈ s, P j : ElectromagneticPotential d) := by
      rw [sum_val]
      exact Differentiable.sum hP.2
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      interferenceEnergyDensity_add_right 𝓕 A t x hP.1 hs, ih hP.2]

end Electromagnetism.ElectromagneticPotential
