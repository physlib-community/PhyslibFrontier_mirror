/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.EMPotential
/-!

# Superpositions of electromagnetic potentials

## i. Overview

Physlib's `ElectromagneticPotential` is added pointwise: at each event, the sum of two potentials
is the sum of their four-vectors. In this module we extend this to finite sums. The value of a
superposition of potentials at an event is the sum of their values there. This is the form in
which a superposition of plane waves is evaluated component by component.

## ii. Key results

- `ElectromagneticPotential.sum_apply` : a finite sum of potentials is evaluated term by term.

## iii. Table of contents

- A. Finite sums of potentials

## iv. References

* Wikipedia, Electromagnetic four-potential, section Definition, the potential as a four-vector
  field on spacetime.
  <https://en.wikipedia.org/wiki/Electromagnetic_four-potential#Definition>.
  [ref: wikipedia_electromagnetic_four_potential]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. Finite sums of potentials

-/

/-- A finite superposition of the potentials `A i`, for `i` in `s`, takes at the event `x` the sum
of their values at `x`. -/
lemma sum_apply {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (x : SpaceTime d) : (∑ i ∈ s, A i) x = ∑ i ∈ s, A i x :=
  map_sum (AddMonoidHom.mk' (fun A : ElectromagneticPotential d => A x) (fun _ _ => rfl)) A s

lemma sum_val {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d) :
    (∑ i ∈ s, A i).val = ∑ i ∈ s, (A i).val := by
  funext x
  rw [sum_apply, Finset.sum_apply]

end Electromagnetism.ElectromagneticPotential
