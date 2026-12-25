/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Basic
/-!

# The magnetic flux through a parallelogram

## i. Overview

In three dimensions the magnetic flux through a small parallelogram with edges `v` and `w`, at a
point where the magnetic field is `B`, is `B · (v × w)`. In `d` space dimensions there is no
magnetic field vector and no cross product. Instead the magnetic field is the antisymmetric
magnetic field matrix `B`, and the flux through the parallelogram is
`∑ i, ∑ j, v i * w j * B (j, i)`. We define this flux for an electromagnetic potential, and show
that in three dimensions it is `B · (v × w)`.

We need it to state boundary conditions in any dimension. In three dimensions, taking `v` and
`w` along a surface, the flux measures the normal component of the magnetic field on the
surface. At a perfect conductor this normal component vanishes.

Faraday's law gives the rate of change of the flux in time. It is minus the circulation of the
electric field around the parallelogram, to first order in its size.

## ii. Key results

- `ElectromagneticPotential.magneticFluxThrough` : the magnetic flux through the parallelogram
  with edges `v` and `w`.
- `ElectromagneticPotential.magneticFluxThrough_eq_magneticField` : in three dimensions it is
  `B · (v × w)`.
- `ElectromagneticPotential.time_deriv_magneticFluxThrough` : Faraday's law for this flux.

## iii. Table of contents

- A. The magnetic flux through a parallelogram
  - A.1. The flux in three dimensions
- B. Faraday's law

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 5.15 (Faraday's law of
  induction). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space
open scoped InnerProductSpace Time

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The magnetic flux through a parallelogram

-/

/-- The magnetic flux through the parallelogram with edges `v` and `w`, for the magnetic field at
the point `x` and time `t`. In terms of the magnetic field matrix `B` it is
`∑ i, ∑ j, v i * w j * B (j, i)`. In three dimensions it is `B · (v × w)`, see
`magneticFluxThrough_eq_magneticField`. In three dimensions, with `v` and `w` along a surface,
it measures the normal component of the magnetic field on the surface. -/
noncomputable def magneticFluxThrough (c : SpeedOfLight) (A : ElectromagneticPotential d)
    (v w : Space d) (t : Time) (x : Space d) : ℝ :=
  ∑ i, ∑ j, v i * w j * A.magneticFieldMatrix c t x (j, i)

/-- For a twice differentiable potential, the magnetic flux through a fixed parallelogram
changes differentiably in time. -/
@[fun_prop]
lemma magneticFluxThrough_differentiable_time {c : SpeedOfLight}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ 2 A) (v w x : Space d) :
    Differentiable ℝ (A.magneticFluxThrough c v w · x) := by
  simp only [magneticFluxThrough]
  fun_prop

/-!

### A.1. The flux in three dimensions

-/

/-- In three dimensions the magnetic flux through the parallelogram with edges `v` and `w` is
`B · (v × w)`, for the magnetic field vector `B`. -/
lemma magneticFluxThrough_eq_magneticField {c : SpeedOfLight} (A : ElectromagneticPotential)
    (hA : Differentiable ℝ A) (v w : Space) (t : Time) (x : Space) :
    A.magneticFluxThrough c v w t x = ∑ i, A.magneticField c t x i * crossProduct ⇑v ⇑w i := by
  rw [magneticField_eq_magneticFieldMatrix A hA]
  simp [magneticFluxThrough, Fin.sum_univ_three, cross_apply,
    magneticFieldMatrix_antisymm A t x 0 1, magneticFieldMatrix_antisymm A t x 0 2,
    magneticFieldMatrix_antisymm A t x 1 2]
  ring

/-!

## B. Faraday's law

-/

/-- Faraday's law for the magnetic flux through the parallelogram with edges `v` and `w`. Its
rate of change in time is the rate of change along `w` of the electric field component along
`v`, minus the same with `v` and `w` swapped. This is minus the circulation of the electric field
around the parallelogram, to first order in its size. -/
lemma time_deriv_magneticFluxThrough {c : SpeedOfLight} {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ 2 A) (v w : Space d) (t : Time) (x : Space d) :
    ∂ₜ (A.magneticFluxThrough c v w · x) t =
      ⟪fderiv ℝ (A.electricField c t) x w, basis.repr v⟫_ℝ -
        ⟪fderiv ℝ (A.electricField c t) x v, basis.repr w⟫_ℝ := by
  have hE : Differentiable ℝ (A.electricField c t) := by fun_prop
  have hB (i j : Fin d) : DifferentiableAt ℝ (A.magneticFieldMatrix c · x (j, i)) t :=
    (by fun_prop : Differentiable ℝ _).differentiableAt
  simp only [magneticFluxThrough, mul_comm (v _ * w _)]
  rw [Time.deriv_fun_sum _ _ fun i _ => .fun_sum fun j _ => (hB i j).mul_const _]
  refine (Finset.sum_congr rfl fun i _ => (Time.deriv_fun_sum _ _ fun j _ =>
    (hB i j).mul_const _).trans
      (Finset.sum_congr rfl fun j _ => Time.deriv_mul_const _ _ (hB i j))).trans ?_
  simp only [time_deriv_magneticFieldMatrix A hA, PiLp.inner_apply,
    fderiv_apply_eq_sum_deriv (hE x), basis_repr_apply, RCLike.inner_apply, conj_trivial, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ElectromagneticPotential

end Electromagnetism
