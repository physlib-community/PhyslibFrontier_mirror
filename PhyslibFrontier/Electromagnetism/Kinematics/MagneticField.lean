/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
/-!

# Smoothness of the magnetic field

## i. Overview

The magnetic field `B = ∇ × A` is built from first derivatives of the electromagnetic potential.
So at a fixed time it has one order of smoothness in space less than the potential. Physlib gives
this for the components of the magnetic field matrix. Here we state it for the vector field `B`
itself, as needed to apply vector calculus identities such as `∇ × (∇ × B)` to it. We also show
that at a fixed point the magnetic field is differentiable in time, as needed to take `∂B/∂t`.

## ii. Key results

- `Electromagnetism.ElectromagneticPotential.magneticField_space_contDiff` : at a fixed time, the
  magnetic field is one order less smooth in space than the potential.
- `Electromagnetism.ElectromagneticPotential.magneticField_differentiable_time` : at a fixed point,
  the magnetic field of a twice differentiable potential is differentiable in time.
- `Electromagnetism.ElectromagneticPotential.contDiff_of_magneticField_eq_comp_eval` : a magnetic
  field that depends only on `x₀` has a profile as smooth as the field.

## iii. Table of contents

- A. Smoothness of the magnetic field

## iv. References

* None.

-/

@[expose] public section

namespace Electromagnetism

namespace ElectromagneticPotential

/-!

## A. Smoothness of the magnetic field

-/

/-- At a fixed time, the magnetic field of an `(n + 1)`-times differentiable electromagnetic
potential is `n`-times differentiable in space. -/
lemma magneticField_space_contDiff {n : WithTop ℕ∞} {c : SpeedOfLight}
    (A : ElectromagneticPotential) (hA : ContDiff ℝ (n + 1) A) (t : Time) :
    ContDiff ℝ n (A.magneticField c t) := by
  rw [magneticField_eq_magneticFieldMatrix A (hA.differentiable (by simp))]
  refine contDiff_euclidean.mpr fun i => ?_
  exact (magneticFieldMatrix_space_contDiff A hA t _).neg

/-- At a fixed point of space, the magnetic field of a twice differentiable electromagnetic
potential is differentiable in time. This is needed to take its time derivative, for example in
Faraday's law. -/
lemma magneticField_differentiable_time {c : SpeedOfLight} (A : ElectromagneticPotential)
    (hA : ContDiff ℝ 2 A) (x : Space) :
    Differentiable ℝ (fun t => A.magneticField c t x) := by
  rw [magneticField_eq]
  exact Space.curl_differentiable_time _ (vectorPotential_contDiff A hA) x

/-- If at a fixed time the magnetic field depends only on the coordinate `x₀`, as
`B(x) = b(x₀)`, then the profile `b` is as smooth in `x₀` as the field is in space. This is the
case for a field that varies only with the depth below a flat surface. -/
lemma contDiff_of_magneticField_eq_comp_eval {n : WithTop ℕ∞} {c : SpeedOfLight}
    (A : ElectromagneticPotential) (hA : ContDiff ℝ (n + 1) A) (t : Time)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, A.magneticField c t x = b (x 0)) :
    ContDiff ℝ n b := by
  have hbB : b = fun s => A.magneticField c t (s • Space.basis 0) :=
    funext fun s => by rw [hb]; simp
  rw [hbB]
  exact (A.magneticField_space_contDiff hA t).comp (contDiff_id.smul contDiff_const)

end ElectromagneticPotential

end Electromagnetism
