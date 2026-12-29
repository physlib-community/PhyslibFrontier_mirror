/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic
/-!

# The four-velocity at rest

## i. Overview

Physlib's four-velocities `Lorentz.Velocity d` are the future-directed four-vectors of Minkowski
square one. The zero of `Lorentz.Velocity d` is the four-velocity of a particle at rest. It points
along the time direction. In this module we record that, as a four-vector, it is the time basis
vector `Lorentz.Vector.basis (Sum.inl 0)`. Lemmas about boosts from rest, such as Physlib's
`LorentzGroup.generalizedBoost 0`, use this.

## ii. Key results

- `Lorentz.Velocity.coe_zero` : the four-velocity at rest is the time basis vector.

## iii. Table of contents

- A. The four-velocity at rest

## iv. References

* Wikipedia contributors, Four-velocity, the introduction (for an object at rest the
  four-velocity points along the time coordinate). <https://en.wikipedia.org/wiki/Four-velocity>.
  [ref: wikipedia_four_velocity]

-/

@[expose] public section

namespace Lorentz.Velocity

variable {d : ℕ}

/-!

## A. The four-velocity at rest

-/

/-- The four-velocity of a particle at rest is the time basis vector. -/
lemma coe_zero : ((0 : Velocity d) : Vector d) = Vector.basis (Sum.inl 0) := rfl

end Lorentz.Velocity
