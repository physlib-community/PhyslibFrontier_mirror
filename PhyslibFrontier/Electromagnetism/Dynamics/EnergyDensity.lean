/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.Units.WithDim.Basic
/-!

# The energy density of the electromagnetic field

## i. Overview

The electromagnetic field carries energy. In vacuum, the energy per unit volume stored in the
field is `1/2 * (𝓕.ε₀ * ‖E‖ ^ 2 + 1/𝓕.μ₀ * ‖B‖ ^ 2)`. Here `E` is the electric field
`ElectromagneticPotential.electricField`. `B` is the magnetic field
`ElectromagneticPotential.magneticField`. `𝓕.ε₀` is the permittivity of free space, and `𝓕.μ₀`
its permeability. The energy density is the sum of an electric and a magnetic part.

We work in `d` dimensions. There the magnetic field is Physlib's magnetic field matrix
`ElectromagneticPotential.magneticFieldMatrix`, which is antisymmetric. Each of its independent
entries appears twice in the sum of the squares of all its entries. So the magnetic part of the
energy density is `1/(4 * 𝓕.μ₀)` times this sum. In three dimensions this is
`1/(2 * 𝓕.μ₀) * ‖B‖ ^ 2`, as shown in `energyDensity_eq_electricField_magneticField`.

Physlib already has the Hamiltonian density of the field coupled to a current,
`ElectromagneticPotential.hamiltonian` in `Physlib.Electromagnetism.Dynamics.Hamiltonian`. Write
`A` for the electromagnetic potential, an `ElectromagneticPotential`. By Physlib's
`hamiltonian_eq_electricField_magneticField`, the Hamiltonian density is the energy density
plus three more terms. The first is `𝓕.ε₀` times the inner product of the electric field with
the gradient of `A.scalarPotential`. The others are the source terms. They are
`A.scalarPotential` times the charge density, minus the inner product of `A.vectorPotential`
with the current density. In vacuum, Gauss's law makes the first term the divergence of `𝓕.ε₀`
times the product of `A.scalarPotential` and `A.electricField`. So, for fields that vanish far
away, the two give the same total energy over all space, but their densities differ. The
Hamiltonian density also depends on the choice of gauge. This is why we define the energy
density separately: it depends only on the fields, so it is gauge invariant. A lemma stating the
relation in terms of `energyDensity` is not yet proved.

## ii. Key results

- `ElectromagneticPotential.energyDensity` : the energy density of the electromagnetic field.
- `ElectromagneticPotential.energyDensity_nonneg` : the energy density is never negative.
- `ElectromagneticPotential.energyDensity_eq_electricField_magneticField` : in three
  dimensions, the energy density in terms of the electric and magnetic field vectors.
- `ElectromagneticPotential.energyDensityEq_isDimensionallyCorrect` and
  `ElectromagneticPotential.energyDensityElectricFieldMagneticFieldEq_isDimensionallyCorrect` :
  the formulas for the energy density are dimensionally correct.

## iii. Table of contents

- A. The energy density
- B. The energy density in three dimensions
- C. Dimensional correctness

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem and the
  energy density of the electromagnetic field). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism


namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The energy density

-/

/-- The energy per unit volume stored in the electromagnetic field, at a given time and point.
It is the electric part `1/2 * 𝓕.ε₀ * ‖E‖ ^ 2` plus the magnetic part. Here `E` is the electric
field `A.electricField 𝓕.c t x`. `A` is the electromagnetic potential, and `𝓕.c` the speed of
light. `t` is the time, and `x` the point. `𝓕.ε₀` is the permittivity of free space, and `𝓕.μ₀`
its permeability. The magnetic part is `1/(4 * 𝓕.μ₀)` times the sum of the squares of all entries of
the magnetic field matrix. This is half the usual `1/(2 * 𝓕.μ₀)`, because the matrix is
antisymmetric and so each of its independent entries appears twice in the sum. -/
noncomputable def energyDensity (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) : ℝ :=
  1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
    1 / (2 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) ^ 2)

lemma energyDensity_def (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) :
    A.energyDensity 𝓕 t x = 1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
      1 / (2 * 𝓕.μ₀) * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) ^ 2) := rfl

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

/-- In three dimensions, the energy density of the electromagnetic field is
`1/2 * (𝓕.ε₀ * ‖E‖ ^ 2 + 1/𝓕.μ₀ * ‖B‖ ^ 2)`. Here `E` is the electric field
`A.electricField 𝓕.c t x`. `B` is the magnetic field vector `A.magneticField 𝓕.c t x`. `A` is
the electromagnetic potential, which must be differentiable. `𝓕.c` is the speed of light. `t` is
the time, and `x` the point. `𝓕.ε₀` is the permittivity of free space, and `𝓕.μ₀` its
permeability. -/
lemma energyDensity_eq_electricField_magneticField (𝓕 : FreeSpace) {A : ElectromagneticPotential}
    (hA : Differentiable ℝ A) (t : Time) (x : Space) :
    A.energyDensity 𝓕 t x = 1 / 2 * (𝓕.ε₀ * ‖A.electricField 𝓕.c t x‖ ^ 2 +
      1 / 𝓕.μ₀ * ‖A.magneticField 𝓕.c t x‖ ^ 2) := by
  rw [energyDensity_def, magneticField_eq_magneticFieldMatrix A hA, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [A.magneticFieldMatrix_antisymm t x 1 0, A.magneticFieldMatrix_antisymm t x 2 0,
    A.magneticFieldMatrix_antisymm t x 2 1]
  simp only [magneticFieldMatrix_diag_eq_zero, Fin.isValue, neg_sq]
  have h₁ : ((0 : Fin 3) + 1, (0 : Fin 3) + 2) = (1, 2) := rfl
  have h₂ : ((1 : Fin 3) + 1, (1 : Fin 3) + 2) = (2, 0) := rfl
  have h₃ : ((2 : Fin 3) + 1, (2 : Fin 3) + 2) = (0, 1) := rfl
  rw [h₁, h₂, h₃, A.magneticFieldMatrix_antisymm t x 2 0, neg_sq]
  field_simp
  ring

/-!

## C. Dimensional correctness

To show that a formula is dimensionally correct, Physlib states it as a relation between
quantities that carry their dimensions, and proves the relation `IsDimensionallyCorrect`. Physlib
has no `CarriesDimension` instances for `FreeSpace` or `ElectromagneticPotential`. So we state
the relations on the values of the constants and fields, as `WithDim` quantities with their SI
dimensions.

-/

open Dimension

/-- The relation `u = 1/2 * (ε₀ * ‖E‖ ^ 2 + 1/(2 * μ₀) * ∑ i, ∑ j, B (i, j) ^ 2)` defining the
energy density, stated on quantities that carry their SI dimensions. Here `u` is an energy per
unit volume. `ε₀` is a permittivity, and `μ₀` a permeability. `E` is an electric field vector.
`B` is a magnetic field matrix, whose entries have the dimension of a magnetic field. The
dimensions are built from mass `M𝓭`, length `L𝓭`, time `T𝓭` and charge `C𝓭`. The relation is
needed to state that the energy density is dimensionally correct, in
`energyDensityEq_isDimensionallyCorrect`. It is stated on `WithDim` values for the reason given at
the start of this section. -/
def EnergyDensityEq (u : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (μ₀ : WithDim (M𝓭 * L𝓭 * C𝓭⁻¹ * C𝓭⁻¹) ℝ)
    (E : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin d)))
    (B : WithDim (M𝓭 * T𝓭⁻¹ * C𝓭⁻¹) (Fin d × Fin d → ℝ)) : Prop :=
  u.val = 1 / 2 * (ε₀.val * ‖E.val‖ ^ 2 + 1 / (2 * μ₀.val) * ∑ i, ∑ j, B.val (i, j) ^ 2)

/-- The energy density `A.energyDensity 𝓕 t x` satisfies the relation `EnergyDensityEq`. The
constants are the permittivity `𝓕.ε₀` and the permeability `𝓕.μ₀` of free space. The fields are
the electric field `A.electricField 𝓕.c t x` and the magnetic field matrix
`A.magneticFieldMatrix 𝓕.c t x`. `A` is the electromagnetic potential, and `𝓕.c` the speed of
light. `t` is the time, and `x` the point. -/
lemma energyDensityEq_energyDensity (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) :
    EnergyDensityEq ⟨A.energyDensity 𝓕 t x⟩ ⟨𝓕.ε₀⟩ ⟨𝓕.μ₀⟩ ⟨A.electricField 𝓕.c t x⟩
      ⟨A.magneticFieldMatrix 𝓕.c t x⟩ := rfl

/-- The energy density is dimensionally correct. The relation `EnergyDensityEq` holds in one
system of units if and only if it holds in every system of units. So the electric part and the
magnetic part both have the dimension of an energy per unit volume. -/
lemma energyDensityEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (EnergyDensityEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, EnergyDensityEq, one_div, mul_inv_rev, eq_iff_iff]
  intro u1 u2 u ε₀ μ₀ E B
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul, norm_smul,
    Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [abs_of_pos (by simp), mul_comm _ u.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  field_simp

/-- The relation `u = 1/2 * (ε₀ * ‖E‖ ^ 2 + 1/μ₀ * ‖B‖ ^ 2)` for the energy density in three
dimensions, from `energyDensity_eq_electricField_magneticField`, stated on quantities that carry
their SI dimensions. Here `u` is an energy per unit volume. `ε₀` is a permittivity, and `μ₀` a
permeability. `E` is an electric field vector, and `B` a magnetic field vector. The relation is
needed to state that the 3d form `energyDensity_eq_electricField_magneticField` is dimensionally
correct, in `energyDensityElectricFieldMagneticFieldEq_isDimensionallyCorrect`. It is stated on
`WithDim` values for the reason given at the start of this section. -/
def EnergyDensityElectricFieldMagneticFieldEq (u : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (μ₀ : WithDim (M𝓭 * L𝓭 * C𝓭⁻¹ * C𝓭⁻¹) ℝ)
    (E : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin 3)))
    (B : WithDim (M𝓭 * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  u.val = 1 / 2 * (ε₀.val * ‖E.val‖ ^ 2 + 1 / μ₀.val * ‖B.val‖ ^ 2)

/-- In three dimensions, the energy density `A.energyDensity 𝓕 t x` satisfies the relation
`EnergyDensityElectricFieldMagneticFieldEq`. The fields are the electric field
`A.electricField 𝓕.c t x` and the magnetic field vector `A.magneticField 𝓕.c t x`. `A` is the
electromagnetic potential, which must be differentiable. `𝓕.c` is the speed of light. `t` is the
time, and `x` the point. `𝓕.ε₀` is the permittivity of free space, and `𝓕.μ₀` its
permeability. -/
lemma energyDensityElectricFieldMagneticFieldEq_energyDensity (𝓕 : FreeSpace)
    {A : ElectromagneticPotential} (hA : Differentiable ℝ A) (t : Time) (x : Space) :
    EnergyDensityElectricFieldMagneticFieldEq ⟨A.energyDensity 𝓕 t x⟩ ⟨𝓕.ε₀⟩ ⟨𝓕.μ₀⟩
      ⟨A.electricField 𝓕.c t x⟩ ⟨A.magneticField 𝓕.c t x⟩ :=
  energyDensity_eq_electricField_magneticField 𝓕 hA t x

/-- The energy density in three dimensions is dimensionally correct. The relation
`EnergyDensityElectricFieldMagneticFieldEq` holds in one system of units if and only if it holds
in every system of units. -/
lemma energyDensityElectricFieldMagneticFieldEq_isDimensionallyCorrect :
    IsDimensionallyCorrect EnergyDensityElectricFieldMagneticFieldEq := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, EnergyDensityElectricFieldMagneticFieldEq, one_div,
    eq_iff_iff]
  intro u1 u2 u ε₀ μ₀ E B
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul, norm_smul,
    NNReal.coe_mul, NNReal.coe_inv, Real.norm_eq_abs, mul_pow]
  rw [abs_of_pos (by simp), abs_of_pos (by simp), mul_comm _ u.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  field_simp

end ElectromagneticPotential

end Electromagnetism
