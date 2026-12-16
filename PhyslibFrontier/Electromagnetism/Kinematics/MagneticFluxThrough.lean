/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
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
  simp only [magneticFluxThrough, Fin.sum_univ_three, cross_apply, magneticFieldMatrix_diag_eq_zero,
    Fin.isValue, mul_zero, zero_add, add_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.cons_val_zero, neg_mul, Fin.reduceAdd, Matrix.cons_val_one, Matrix.cons_val]
  rw [magneticFieldMatrix_antisymm A t x 0 1, magneticFieldMatrix_antisymm A t x 0 2,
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
  have hB (i j : Fin d) : DifferentiableAt ℝ (A.magneticFieldMatrix c · x (j, i)) t := by
    apply Differentiable.differentiableAt
    fun_prop
  have key (a b : Space d) : ⟪fderiv ℝ (A.electricField c t) x a, basis.repr b⟫_ℝ =
      ∑ i, ∑ j, a i * b j * ∂[i] (A.electricField c t · j) x := by
    rw [fderiv_eq_sum_deriv, sum_inner, Finset.sum_congr rfl]
    intro i _
    rw [real_inner_smul_left, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Space.deriv_euclid hE]
    simp only [basis_repr_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hsum : ∂ₜ (A.magneticFluxThrough c v w · x) t =
      ∑ i, ∑ j, v i * w j * ∂ₜ (A.magneticFieldMatrix c · x (j, i)) t := by
    simp only [Time.deriv_eq, magneticFluxThrough]
    rw [fderiv_fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => (hB i j).const_mul _]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_sum fun j _ => (hB i j).const_mul _]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul (hB i j)]
    rfl
  simp only [hsum, time_deriv_magneticFieldMatrix A hA, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => v i * w j * ∂[j] (A.electricField c t · i) x), ← key v w]
  have hwv := key w v
  simp only [mul_comm (w _) (v _)] at hwv
  rw [← hwv]

end ElectromagneticPotential

end Electromagnetism
