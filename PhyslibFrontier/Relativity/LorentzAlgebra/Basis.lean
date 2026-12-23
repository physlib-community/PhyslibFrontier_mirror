/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
/-!

# Powers of the rotation generators

## i. Overview

Physlib's Lorentz algebra has the rotation generators `J_i` (`lorentzAlgebra.rotation i`) about
the `x`, `y` and `z` axes, for `i = 0, 1, 2`. The generator `J_i` acts on the plane perpendicular
to its axis as a rotation by a right angle, and annihilates the time direction and the axis.
Applying it three times is a rotation by three right angles, the opposite of one right angle on
that plane. So `J_i³ = -J_i`.

This relation is what makes the exponential `exp(θ J_i)` a rotation by the angle `θ`: every power
of `J_i` past the second is `± J_i` or `± J_i²`, so the exponential series collects into a sine and
a cosine (`lorentzAlgebra.exp_smul_rotation`).

## ii. Key results

- `lorentzAlgebra.rotation_pow_three` : the cube of a rotation generator is minus the generator.

## iii. Table of contents

- A. Powers of the rotation generators

## iv. References

* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the relation
  `K³ = -K` for the generator `K` of rotations about a unit axis).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]

-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

/-!

## A. Powers of the rotation generators

-/

/-- The cube of the rotation generator `J_i` about the axis `i` is `-J_i`. On the plane
perpendicular to the axis, `J_i` is a rotation by a right angle, and it annihilates the time
direction and the axis. Applying it three times is a rotation by three right angles, the opposite
of one right angle on that plane. -/
lemma rotation_pow_three (i : Fin 3) : (rotation i).1 ^ 3 = -(rotation i).1 := by
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, rotationGenerator]

end lorentzAlgebra
