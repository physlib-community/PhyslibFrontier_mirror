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

# The Poynting vector

## i. Overview

The electromagnetic field carries energy from place to place. The flow of energy is described by
the Poynting vector. Its component along a direction is the energy that crosses a unit area
normal to that direction, per unit time. In vacuum and in three dimensions it is
`1/𝓕.μ₀ * (E × B)`. Here `E` is the electric field `ElectromagneticPotential.electricField`,
and `B` is the magnetic field `ElectromagneticPotential.magneticField`. `𝓕.μ₀` is the
permeability of free space.

We work in `d` dimensions, where there is no cross product. There the magnetic field is Physlib's
magnetic field matrix `ElectromagneticPotential.magneticFieldMatrix`, which is antisymmetric.
The component `i` of the Poynting vector is `1/𝓕.μ₀ * ∑ j, E j * B (j, i)`. In three dimensions
this is `1/𝓕.μ₀ * (E × B)`, as shown in `poyntingVector_eq_crossProduct`.

The Poynting vector goes with the energy density `ElectromagneticPotential.energyDensity`, in
`PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity`. Poynting's theorem relates the two: the
rate of change of the energy density plus the divergence of the Poynting vector is minus the
rate, per unit volume, at which the field does work on the charges (`E · J`, with `J` the current
density). Poynting's theorem is not yet proved here.

## ii. Key results

- `ElectromagneticPotential.poyntingVector` : the Poynting vector of the electromagnetic field.
- `ElectromagneticPotential.poyntingVector_eq_crossProduct` : in three dimensions it is
  `1/𝓕.μ₀ * (E × B)`.
- `ElectromagneticPotential.poyntingVectorEq_isDimensionallyCorrect` and
  `ElectromagneticPotential.poyntingVectorCrossProductEq_isDimensionallyCorrect` : the formulas
  for the Poynting vector are dimensionally correct.

## iii. Table of contents

- A. The Poynting vector
- B. The Poynting vector in three dimensions
- C. Dimensional correctness

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem and the
  Poynting vector). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The Poynting vector

-/

/-- The Poynting vector of the electromagnetic field, at a given time and point. It describes
the flow of energy in the field. Its component `i` is the energy crossing a unit area normal to
the `i`-th direction, per unit time. It is `1/𝓕.μ₀ * ∑ j, E j * B (j, i)`. Here `E` is the
electric field `A.electricField 𝓕.c t x`, and `B` the magnetic field matrix
`A.magneticFieldMatrix 𝓕.c t x`. `A` is the electromagnetic potential, and `𝓕.c` the speed of
light. `t` is the time, and `x` the point. `𝓕.μ₀` is the permeability of free space. In three
dimensions this is `1/𝓕.μ₀ * (E × B)`, see `poyntingVector_eq_crossProduct`. -/
noncomputable def poyntingVector (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i =>
    1 / 𝓕.μ₀ * ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i)

lemma poyntingVector_apply (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) (i : Fin d) :
    A.poyntingVector 𝓕 t x i =
      1 / 𝓕.μ₀ * ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i) := rfl

/-- The Poynting vector is perpendicular to the electric field. The energy flows across the
electric field, never along it. This holds because the magnetic field matrix is antisymmetric.
Here `A.electricField 𝓕.c t x` is the electric field, and `A` the electromagnetic potential.
`𝓕.c` is the speed of light. `t` is the time, and `x` the point. -/
lemma inner_poyntingVector_electricField (𝓕 : FreeSpace) (A : ElectromagneticPotential d)
    (t : Time) (x : Space d) :
    inner ℝ (A.poyntingVector 𝓕 t x) (A.electricField 𝓕.c t x) = 0 := by
  have h : ∑ i, A.electricField 𝓕.c t x i *
      ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i) =
      -∑ i, A.electricField 𝓕.c t x i *
        ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A.magneticFieldMatrix_antisymm t x i j]
    ring
  simp only [PiLp.inner_apply, poyntingVector_apply, RCLike.inner_apply, conj_trivial,
    mul_left_comm _ (1 / 𝓕.μ₀), ← Finset.mul_sum]
  linear_combination 1 / (2 * 𝓕.μ₀) * h

/-!

## B. The Poynting vector in three dimensions

-/

/-- In three dimensions, the component `i` of the Poynting vector is the component `i` of
`1/𝓕.μ₀ * (E × B)`. Here `E` is the electric field `A.electricField 𝓕.c t x`. `B` is the
magnetic field vector `A.magneticField 𝓕.c t x`. `A` is the electromagnetic potential, which must
be differentiable. `𝓕.c` is the speed of light. `t` is the time, and `x` the point. `𝓕.μ₀` is the
permeability of free space. -/
lemma poyntingVector_eq_crossProduct (𝓕 : FreeSpace) {A : ElectromagneticPotential}
    (hA : Differentiable ℝ A) (t : Time) (x : Space) (i : Fin 3) :
    A.poyntingVector 𝓕 t x i = 1 / 𝓕.μ₀ *
      crossProduct (A.electricField 𝓕.c t x).ofLp (A.magneticField 𝓕.c t x).ofLp i := by
  rw [poyntingVector_apply, magneticField_eq_magneticFieldMatrix A hA]
  fin_cases i <;>
  simp [Fin.sum_univ_three, cross_apply, magneticFieldMatrix_antisymm A t x 0 1,
    magneticFieldMatrix_antisymm A t x 0 2, magneticFieldMatrix_antisymm A t x 1 2] <;>
  ring

/-!

## C. Dimensional correctness

To show that a formula is dimensionally correct, Physlib states it as a relation between
quantities that carry their dimensions, and proves the relation `IsDimensionallyCorrect`. Physlib
has no `CarriesDimension` instances for `FreeSpace` or `ElectromagneticPotential`. So, as for
`EnergyDensityEq`, we state the relations on the values of the constants and fields, as `WithDim`
quantities with their SI dimensions. The Poynting vector is an energy per unit area per unit
time. Its dimension is mass `M𝓭` over time `T𝓭` cubed.

-/

open Dimension

/-- The relation `S i = 1/μ₀ * ∑ j, E j * B (j, i)` defining the Poynting vector, stated on
quantities that carry their SI dimensions. Here `S` is an energy per unit area per unit time. `μ₀`
is a permeability. `E` is an electric field vector. `B` is a magnetic field matrix, whose entries
have the dimension of a magnetic field. The dimensions are built from mass `M𝓭`, length `L𝓭`,
time `T𝓭` and charge `C𝓭`. The relation is needed to state that the Poynting vector is
dimensionally correct, in `poyntingVectorEq_isDimensionallyCorrect`. It is stated on `WithDim`
values for the reason given at the start of this section. -/
def PoyntingVectorEq (S : WithDim (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) (EuclideanSpace ℝ (Fin d)))
    (μ₀ : WithDim (M𝓭 * L𝓭 * C𝓭⁻¹ * C𝓭⁻¹) ℝ)
    (E : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin d)))
    (B : WithDim (M𝓭 * T𝓭⁻¹ * C𝓭⁻¹) (Fin d × Fin d → ℝ)) : Prop :=
  ∀ i, S.val i = 1 / μ₀.val * ∑ j, E.val j * B.val (j, i)

/-- The Poynting vector `A.poyntingVector 𝓕 t x` satisfies the relation `PoyntingVectorEq`. The
constant is the permeability `𝓕.μ₀` of free space. The fields are the electric field
`A.electricField 𝓕.c t x` and the magnetic field matrix `A.magneticFieldMatrix 𝓕.c t x`. `A` is
the electromagnetic potential, and `𝓕.c` the speed of light. `t` is the time, and `x` the
point. -/
lemma poyntingVectorEq_poyntingVector (𝓕 : FreeSpace) (A : ElectromagneticPotential d)
    (t : Time) (x : Space d) :
    PoyntingVectorEq ⟨A.poyntingVector 𝓕 t x⟩ ⟨𝓕.μ₀⟩ ⟨A.electricField 𝓕.c t x⟩
      ⟨A.magneticFieldMatrix 𝓕.c t x⟩ :=
  poyntingVector_apply 𝓕 A t x

/-- The Poynting vector is dimensionally correct. The relation `PoyntingVectorEq` holds in one
system of units if and only if it holds in every system of units. -/
lemma poyntingVectorEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (PoyntingVectorEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, PoyntingVectorEq, one_div, eq_iff_iff]
  intro u1 u2 S μ₀ E B
  refine forall_congr' fun i => ?_
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    PiLp.smul_apply, Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv,
    mul_mul_mul_comm _ (E.val _), ← Finset.mul_sum]
  rw [mul_comm _ (S.val i), ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  field_simp

/-- The relation `S i = 1/μ₀ * (E × B) i` for the Poynting vector in three dimensions, from
`poyntingVector_eq_crossProduct`, stated on quantities that carry their SI dimensions. Here `S` is
an energy per unit area per unit time. `μ₀` is a permeability. `E` is an electric field vector,
and `B` a magnetic field vector. The relation is needed to state that the 3d form
`poyntingVector_eq_crossProduct` is dimensionally correct, in
`poyntingVectorCrossProductEq_isDimensionallyCorrect`. It is stated on `WithDim` values for the
reason given at the start of this section. -/
def PoyntingVectorCrossProductEq
    (S : WithDim (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) (EuclideanSpace ℝ (Fin 3)))
    (μ₀ : WithDim (M𝓭 * L𝓭 * C𝓭⁻¹ * C𝓭⁻¹) ℝ)
    (E : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin 3)))
    (B : WithDim (M𝓭 * T𝓭⁻¹ * C𝓭⁻¹) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ i, S.val i = 1 / μ₀.val * crossProduct E.val.ofLp B.val.ofLp i

/-- In three dimensions, the Poynting vector `A.poyntingVector 𝓕 t x` satisfies the relation
`PoyntingVectorCrossProductEq`. The fields are the electric field `A.electricField 𝓕.c t x` and
the magnetic field vector `A.magneticField 𝓕.c t x`. `A` is the electromagnetic potential, which
must be differentiable. `𝓕.c` is the speed of light. `t` is the time, and `x` the point. `𝓕.μ₀`
is the permeability of free space. -/
lemma poyntingVectorCrossProductEq_poyntingVector (𝓕 : FreeSpace)
    {A : ElectromagneticPotential} (hA : Differentiable ℝ A) (t : Time) (x : Space) :
    PoyntingVectorCrossProductEq ⟨A.poyntingVector 𝓕 t x⟩ ⟨𝓕.μ₀⟩ ⟨A.electricField 𝓕.c t x⟩
      ⟨A.magneticField 𝓕.c t x⟩ :=
  poyntingVector_eq_crossProduct 𝓕 hA t x

/-- The Poynting vector in three dimensions is dimensionally correct. The relation
`PoyntingVectorCrossProductEq` holds in one system of units if and only if it holds in every
system of units. -/
lemma poyntingVectorCrossProductEq_isDimensionallyCorrect :
    IsDimensionallyCorrect PoyntingVectorCrossProductEq := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, PoyntingVectorCrossProductEq, one_div, eq_iff_iff]
  intro u1 u2 S μ₀ E B
  refine forall_congr' fun i => ?_
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    PiLp.smul_apply, WithLp.ofLp_smul, LinearMap.smul_apply, map_smul, Pi.smul_apply,
    NNReal.coe_mul, NNReal.coe_inv]
  rw [mul_comm _ (S.val i), ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  field_simp

end ElectromagneticPotential

end Electromagnetism
