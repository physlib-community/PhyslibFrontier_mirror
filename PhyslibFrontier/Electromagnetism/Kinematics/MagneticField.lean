/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
/-!

# Smoothness of the magnetic field in space

## i. Overview

The magnetic field `B = ∇ × A` is built from first derivatives of the electromagnetic potential.
So at a fixed time it has one order of smoothness in space less than the potential. Physlib gives
this for the components of the magnetic field matrix. Here we state it for the vector field `B`
itself, as needed to apply vector calculus identities such as `∇ × (∇ × B)` to it.

## ii. Key results

- `Electromagnetism.ElectromagneticPotential.magneticField_space_contDiff` : at a fixed time, the
  magnetic field is one order less smooth in space than the potential.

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

end ElectromagneticPotential

end Electromagnetism
