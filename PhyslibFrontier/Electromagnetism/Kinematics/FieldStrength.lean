/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Electromagnetism.Kinematics.EMPotential
/-!

# The field strength of a superposition of potentials

## i. Overview

Physlib shows that the field strength `ElectromagneticPotential.toFieldStrength` is linear in the
potential: the field strength of the sum of two differentiable potentials is the sum of their field
strengths (`ElectromagneticPotential.toFieldStrength_add`). In this module we extend this to finite
superpositions, both for the field strength and for each of its components. This is the form
needed for superpositions of plane waves, where each wave is handled on its own and the results
are added.

## ii. Key results

- `ElectromagneticPotential.toFieldStrength_zero` : the zero potential has zero field strength.
- `ElectromagneticPotential.toFieldStrength_sum` : the field strength of a finite superposition of
  differentiable potentials is the sum of their field strengths.
- `ElectromagneticPotential.toFieldStrength_eval_sum` : the same for each component of the field
  strength.

## iii. Table of contents

- A. Finite superpositions

## iv. References

* Wikipedia, Electromagnetic tensor, section Definition, the field strength as the
  antisymmetrized derivative of the four-potential, linear in the potential.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Definition>.
  [ref: wikipedia_electromagnetic_tensor]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. Finite superpositions

-/

/-- The zero potential has zero field strength at every event `x`. -/
lemma toFieldStrength_zero (x : SpaceTime d) :
    (0 : ElectromagneticPotential d).toFieldStrength x = 0 := by
  have h := toFieldStrength_add (0 : ElectromagneticPotential d) 0 x (differentiable_const 0)
    (differentiable_const 0)
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The field strength of a finite superposition of differentiable potentials `A i`, for `i` in
`s`, is the sum of their field strengths, at every event `x`. -/
lemma toFieldStrength_sum {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (hA : ∀ i ∈ s, Differentiable ℝ (A i)) (x : SpaceTime d) :
    (∑ i ∈ s, A i).toFieldStrength x = ∑ i ∈ s, (A i).toFieldStrength x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact toFieldStrength_zero x
  | insert i s hi ih =>
    have hs : Differentiable ℝ (∑ j ∈ s, A j : ElectromagneticPotential d) := by
      have h : ((∑ j ∈ s, A j : ElectromagneticPotential d) : SpaceTime d → Lorentz.Vector d) =
          fun y => ∑ j ∈ s, A j y :=
        funext fun y => sum_apply s A y
      rw [h]
      exact Differentiable.fun_sum fun j hj => hA j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      toFieldStrength_add _ _ x (hA i (Finset.mem_insert_self i s)) hs,
      ih fun j hj => hA j (Finset.mem_insert_of_mem hj)]

open TensorSpecies Tensor in
/-- The component `μ ν` of the field strength of a finite superposition of differentiable
potentials `A i`, for `i` in `s`, is the sum of their components `μ ν`, at every event `x`. This
is the component form of `toFieldStrength_sum`, as `toFieldStrength_eval_add` is that of
`toFieldStrength_add`. -/
lemma toFieldStrength_eval_sum {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (hA : ∀ i ∈ s, Differentiable ℝ (A i)) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    toScalar {(∑ i ∈ s, A i).toFieldStrength x | [μ] [ν]}ᵀ =
      ∑ i ∈ s, toScalar {(A i).toFieldStrength x | [μ] [ν]}ᵀ := by
  rw [toFieldStrength_sum s A hA x]
  simp only [map_sum]

end Electromagnetism.ElectromagneticPotential
