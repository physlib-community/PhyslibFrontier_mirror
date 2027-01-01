/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
/-!

# The Poynting vector

## i. Overview

The electromagnetic field carries energy from place to place. The flow of energy is described by
the Poynting vector. Its component along a direction is the energy that crosses a unit area
normal to that direction, per unit time. In vacuum and in three dimensions it is
`1 / 𝓕.μ₀ * (E × B)`. Here `E` is the electric field and `B` the magnetic field. The constant
`𝓕.μ₀` is the permeability of free space.

We work in `d` dimensions, where there is no cross product. There the magnetic field is Physlib's
magnetic field matrix `ElectromagneticPotential.magneticFieldMatrix`, which is antisymmetric. The
matrix takes the place of the cross product with `B`.

The energy stored in the field is described by the energy density
`ElectromagneticPotential.energyDensity`, in
`PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity`.

## ii. Key results

- `ElectromagneticPotential.poyntingVector` : the Poynting vector of the electromagnetic field.
- `ElectromagneticPotential.inner_poyntingVector_electricField` : the Poynting vector is
  perpendicular to the electric field.
- `ElectromagneticPotential.poyntingVector_eq_crossProduct` : in three dimensions it is
  `1 / 𝓕.μ₀ * (E × B)`.
- `ElectromagneticPotential.div_poyntingVector` : the divergence of the Poynting vector in terms
  of the derivatives of the electric field and the magnetic field matrix.
- `div_poyntingVector_eq_neg_electricField_mul_deriv_add_magneticFieldMatrix_mul_deriv` :
  the divergence of the Poynting vector is set by the electric field paired with the spatial
  derivatives of the magnetic field matrix and by the magnetic field matrix paired with the spatial
  derivatives of the electric field.

## iii. Table of contents

- A. The Poynting vector
- B. The Poynting vector in three dimensions
- C. The divergence of the Poynting vector

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem and the
  Poynting vector). [ref: jackson1999classical]
* J. H. Poynting, On the Transfer of Energy in the Electromagnetic Field, Phil. Trans. R. Soc.
  Lond. 175 (1884), 343–361. The original paper, where the energy flow is first derived from
  Maxwell's equations. <https://doi.org/10.1098/rstl.1884.0016>. [ref: poynting_1884]
* Wikipedia contributors, Poynting vector, introduction (the vector is named after Poynting, who
  derived it in 1884) and section Formulation in terms of microscopic fields (the vacuum form
  `1 / 𝓕.μ₀ * (E × B)`, see `poyntingVector_eq_crossProduct`).
  <https://en.wikipedia.org/wiki/Poynting_vector#Formulation_in_terms_of_microscopic_fields>.
  [ref: wikipedia_poynting_vector]

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The Poynting vector

-/

/-- The Poynting vector of the electromagnetic field, which describes the flow of energy in the
field. Its component `i` is the energy crossing a unit area normal to the `i`-th direction, per
unit time. In three dimensions it is the cross product of the electric and magnetic fields divided
by the permeability `𝓕.μ₀` of free space, see `poyntingVector_eq_crossProduct`. It is named after
J. H. Poynting, who first derived it in 1884. -/
noncomputable def poyntingVector (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i =>
    1 / 𝓕.μ₀ * ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i)

lemma poyntingVector_apply (𝓕 : FreeSpace) (A : ElectromagneticPotential d) (t : Time)
    (x : Space d) (i : Fin d) :
    A.poyntingVector 𝓕 t x i =
      1 / 𝓕.μ₀ * ∑ j, A.electricField 𝓕.c t x j * A.magneticFieldMatrix 𝓕.c t x (j, i) := rfl

/-- The Poynting vector is perpendicular to the electric field, so energy never flows along the
electric field. -/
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

/-- In three dimensions, the Poynting vector is the cross product of the electric and magnetic
fields divided by the permeability `𝓕.μ₀` of free space. -/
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

## C. The divergence of the Poynting vector

-/

open Space in
/-- The net rate per unit volume at which field energy flows out of a point depends on the
electric and magnetic fields there and on how they vary in space. -/
lemma div_poyntingVector (𝓕 : FreeSpace) {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 2 A) (t : Time) (x : Space d) :
    (∇ ⬝ A.poyntingVector 𝓕 t) x = 1 / 𝓕.μ₀ * ∑ i, ∑ j,
      (∂[i] (A.electricField 𝓕.c t · j) x * A.magneticFieldMatrix 𝓕.c t x (j, i) +
        A.electricField 𝓕.c t x j * ∂[i] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x) := by
  have hE : ∀ j, DifferentiableAt ℝ (fun y => A.electricField 𝓕.c t y j) x := fun j =>
    (by fun_prop : ContDiff ℝ 1 fun y => A.electricField 𝓕.c t y j).differentiable
      (by simp) x
  have hB : ∀ ij, DifferentiableAt ℝ (fun y => A.magneticFieldMatrix 𝓕.c t y ij) x := fun ij =>
    ((by fun_prop : ContDiff ℝ 1 fun y => A.magneticFieldMatrix 𝓕.c t y ij).differentiable
      (by simp)) x
  simp only [Space.div, poyntingVector_apply, Space.deriv_eq_fderiv_basis]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : ∀ j, DifferentiableAt ℝ
      (fun y => A.electricField 𝓕.c t y j * A.magneticFieldMatrix 𝓕.c t y (j, i)) x :=
    fun j => (hE j).mul (hB (j, i))
  rw [fderiv_const_mul (DifferentiableAt.fun_sum fun j _ => hp j),
    fderiv_fun_sum fun j _ => hp j]
  simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hE j) (hB (j, i))]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

open Space in
/-- The divergence of the Poynting vector is set by the electric field paired with the spatial
derivatives of the magnetic field matrix and by the magnetic field matrix paired with the spatial
derivatives of the electric field. -/
lemma div_poyntingVector_eq_neg_electricField_mul_deriv_add_magneticFieldMatrix_mul_deriv
    (𝓕 : FreeSpace) {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 2 A) (t : Time) (x : Space d) :
    (∇ ⬝ A.poyntingVector 𝓕 t) x = -(1 / 𝓕.μ₀) *
      (∑ i, A.electricField 𝓕.c t x i * ∑ j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x +
        ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * ∂[i] (A.electricField 𝓕.c t · j) x) := by
  have h2 : ∑ i, ∑ j, ∂[i] (A.electricField 𝓕.c t · j) x * A.magneticFieldMatrix 𝓕.c t x (j, i) =
      -∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * ∂[i] (A.electricField 𝓕.c t · j) x := by
    rw [← sum_magneticFieldMatrix_mul_deriv_electricField_swap 𝓕.c A t x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hneg : ∀ i j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (i, j)) x =
      -∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x := by
    intro i j
    have : (fun y => A.magneticFieldMatrix 𝓕.c t y (i, j)) =
        fun y => -A.magneticFieldMatrix 𝓕.c t y (j, i) :=
      funext fun y => A.magneticFieldMatrix_antisymm t y i j
    rw [this, Space.deriv_eq_fderiv_basis, Space.deriv_eq_fderiv_basis, fderiv_fun_neg]
    simp
  have h3 : ∑ i, ∑ j, A.electricField 𝓕.c t x j * ∂[i] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x =
      -∑ i, A.electricField 𝓕.c t x i * ∑ j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hneg]
    ring
  rw [div_poyntingVector 𝓕 hA]
  simp only [Finset.sum_add_distrib]
  rw [h2, h3]
  ring

end ElectromagneticPotential

end Electromagnetism
