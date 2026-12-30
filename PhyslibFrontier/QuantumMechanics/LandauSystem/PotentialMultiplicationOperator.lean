/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.Basic
/-!

# Multiplication by the planar vector potential

## i. Overview

Commutators with canonical momentum recover the derivatives of the vector potential.

## ii. Key results

- `LandauSystem.potentialMultiplicationOperator_commutation_sub` measures the magnetic field.

## iii. Table of contents

- A. The vector potential as a multiplication operator

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, equations (1.14)–(1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Complex Constants
open scoped SchwartzMap

variable (S : LandauSystem) (i j : Fin 2)

/-!

## A. The vector potential as a multiplication operator

-/

/-- Multiplication by one component of the planar vector potential. -/
def potentialMultiplicationOperator : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (ofRealCLM ∘ S.potential i)

lemma potentialMultiplicationOperator_apply (ψ : 𝓢(Space 2, ℂ)) (x : Space 2) :
    S.potentialMultiplicationOperator i ψ x = S.potential i x * ψ x := by
  have h := S.growth i
  rw [potentialMultiplicationOperator, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  rfl

lemma potentialMultiplicationOperator_apply_fun (ψ : 𝓢(Space 2, ℂ)) :
    ⇑(S.potentialMultiplicationOperator i ψ) = S.potential i • ⇑ψ := by
  funext x
  simp [potentialMultiplicationOperator_apply]

/-- The two components of the vector potential commute. -/
lemma potentialMultiplicationOperator_commutation :
    ⁅S.potentialMultiplicationOperator i, S.potentialMultiplicationOperator j⁆ = 0 := by
  ext ψ x
  simp [Ring.lie_def, potentialMultiplicationOperator_apply, mul_left_comm]

/-- Commuting the vector potential with canonical momentum differentiates the vector potential. -/
lemma potentialMultiplicationOperator_commutation_momentum_apply (ψ : 𝓢(Space 2, ℂ)) (x : Space 2) :
    ⁅S.potentialMultiplicationOperator i, 𝐩 j⁆ ψ x = I * ℏ * ∂[j] (S.potential i) x * ψ x := by
  have hd : Differentiable ℝ (S.potential i) := (S.growth i).1.differentiable (by simp)
  simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, potentialMultiplicationOperator_apply,
    momentumCLM_apply,
    potentialMultiplicationOperator_apply_fun]
  rw [Space.deriv_smul (hd x) (by fun_prop)]
  simp only [real_smul]
  ring

/-- The antisymmetric combination of commutators between the vector potential and
canonical momentum measures the magnetic field. -/
lemma potentialMultiplicationOperator_commutation_sub :
    ⁅S.potentialMultiplicationOperator 1, 𝐩 0⁆ - ⁅S.potentialMultiplicationOperator 0, 𝐩 1⁆ =
      (I * ℏ * S.field) • (1 : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ)) := by
  ext ψ x
  simp [potentialMultiplicationOperator_commutation_momentum_apply, ← S.curl x]
  ring

end QuantumMechanics.LandauSystem
