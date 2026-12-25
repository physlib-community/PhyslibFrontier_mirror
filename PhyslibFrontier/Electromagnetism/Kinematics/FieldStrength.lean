/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Electromagnetism.Kinematics.EMPotential
/-!

# The field strength of an electromagnetic potential

## i. Overview

The field strength of an electromagnetic potential is `ElectromagneticPotential.toFieldStrength`
in Physlib. This module adds two kinds of results about it.

A field strength is determined by its components `F^{μν}`. So two field strengths can be compared
component by component.

The field strength is linear in the potential. Physlib shows this for the sum of two potentials,
and here it is extended to finite superpositions, such as sums of plane waves.

## ii. Key results

- `ElectromagneticPotential.toFieldStrength_apply_eq_iff` : two field strengths are equal exactly
  when all their components are.
- `ElectromagneticPotential.toFieldStrength_apply_eq_zero_iff` : a field strength vanishes exactly
  when all its components do.
- `ElectromagneticPotential.toFieldStrength_zero` : the zero potential has zero field strength.
- `ElectromagneticPotential.toFieldStrength_sum` : the field strength of a finite superposition of
  differentiable potentials is the sum of their field strengths.
- `ElectromagneticPotential.toFieldStrength_eval_sum` : the same for each component of the field
  strength.

## iii. Table of contents

- A. The components of the field strength
- B. Finite superpositions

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

## A. The components of the field strength

-/

open TensorSpecies Tensor in
/-- The field strength of an electromagnetic potential `A` at the event `x` equals that of a
potential `B` at the event `y` exactly when all their components are equal. -/
lemma toFieldStrength_apply_eq_iff {A B : ElectromagneticPotential d} {x y : SpaceTime d} :
    A.toFieldStrength x = B.toFieldStrength y ↔
      ∀ μ ν, toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ =
        toScalar {B.toFieldStrength y | [μ] [ν]}ᵀ := by
  refine ⟨fun h _ _ => by rw [h], fun h => ?_⟩
  rw [toFieldStrength_eq_sum_basis_eval (A := A), toFieldStrength_eq_sum_basis_eval (A := B)]
  simp only [h]

open TensorSpecies Tensor in
/-- The field strength of an electromagnetic potential `A` vanishes at the event `x` exactly when
all its components vanish there. -/
lemma toFieldStrength_apply_eq_zero_iff {A : ElectromagneticPotential d} {x : SpaceTime d} :
    A.toFieldStrength x = 0 ↔ ∀ μ ν, toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ = 0 := by
  refine ⟨fun h _ _ => by simp only [h, map_zero], fun h => ?_⟩
  rw [toFieldStrength_eq_sum_basis_eval]
  simp only [h, zero_smul, Finset.sum_const_zero]

/-!

## B. Finite superpositions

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
/-- Each component of the field strength of a finite superposition of differentiable potentials is
the sum of the components of their field strengths. -/
lemma toFieldStrength_eval_sum {ι : Type*} (s : Finset ι) (A : ι → ElectromagneticPotential d)
    (hA : ∀ i ∈ s, Differentiable ℝ (A i)) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    toScalar {(∑ i ∈ s, A i).toFieldStrength x | [μ] [ν]}ᵀ =
      ∑ i ∈ s, toScalar {(A i).toFieldStrength x | [μ] [ν]}ᵀ := by
  rw [toFieldStrength_sum s A hA x]
  simp only [map_sum]

end Electromagnetism.ElectromagneticPotential
