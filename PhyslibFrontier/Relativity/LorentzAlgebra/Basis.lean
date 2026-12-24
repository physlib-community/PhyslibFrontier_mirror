/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzAlgebra.Basis
/-!

# Powers of the rotation and boost generators

## i. Overview

Physlib's Lorentz algebra has the rotation generators `J_i` (`lorentzAlgebra.rotation i`) about
the `x`, `y` and `z` axes, for `i = 0, 1, 2`. The generator `J_i` acts on the plane perpendicular
to its axis as a rotation by a right angle, and annihilates the time direction and the axis.
Applying it three times is a rotation by three right angles, the opposite of one right angle on
that plane. So `J_i³ = -J_i`.

This relation is what makes the exponential `exp(θ J_i)` a rotation by the angle `θ`: every power
of `J_i` past the second is `± J_i` or `± J_i²`, so the exponential series collects into a sine and
a cosine (`lorentzAlgebra.exp_smul_rotation`).

The boost generator `K_i` (`lorentzAlgebra.boost i`) along the axis `i` exchanges the time
direction with that axis, and annihilates the two other axes. Applying it twice gives back the
time direction and the axis, so `K_i³ = K_i`. The exponential `exp(η K_i)` then collects into a
hyperbolic sine and cosine (`lorentzAlgebra.exp_smul_boost`), the boost of rapidity `η`.

## ii. Key results

- `lorentzAlgebra.rotation_pow_three` : the cube of a rotation generator is minus the generator.
- `lorentzAlgebra.boost_val_apply` : the entries of a boost generator.
- `lorentzAlgebra.boost_pow_three` : the cube of a boost generator is the generator.

## iii. Table of contents

- A. Powers of the rotation generators
- B. Powers of the boost generators

## iv. References

* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the relation
  `K³ = -K` for the generator `K` of rotations about a unit axis).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia contributors, Lorentz transformation, subsection Lie group SO+(3,1) (the boost as
  the exponential of its generator, expanded into a hyperbolic sine and cosine).
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Lie_group_SO+(3,1)>.
  [ref: wikipedia_lorentz_transformation]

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

/-!

## B. Powers of the boost generators

-/

/-- The entries of the boost generator `K_i` along the axis `i`: it is `1` in the two entries that
link the time direction with the axis `i`, and `0` elsewhere. -/
lemma boost_val_apply (i : Fin 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (boost i).1 μ ν = if (μ = Sum.inl 0 ∧ ν = Sum.inr i) ∨ (μ = Sum.inr i ∧ ν = Sum.inl 0) then 1
      else 0 := rfl

/-- The cube of the boost generator `K_i` along the axis `i` is `K_i` itself. The generator
exchanges the time direction with the axis `i` and annihilates the two other axes. So its square
is the identity on the time direction and the axis, and zero on the other axes. -/
lemma boost_pow_three (i : Fin 3) : (boost i).1 ^ 3 = (boost i).1 := by
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, boost_val_apply,
      -boost_val]

end lorentzAlgebra
