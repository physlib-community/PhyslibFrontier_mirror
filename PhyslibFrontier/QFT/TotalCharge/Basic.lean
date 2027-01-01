/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import PhyslibFrontier.QFT.PairAction.Basic
/-!

# Additive two-particle charges

## i. Overview

An additive symmetry generator acts on each factor of an ordered pair.
The two contributions add even for states that are not charge eigenstates.

## ii. Key results

- `PairChannel.totalCharge` : the generator on the pair space.

## iii. Table of contents

- A. Additive generators

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

/-!

## A. Additive generators

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (Q : Module.End ℂ H)

/-- The additive action of a one-particle charge on the ordered pair space. -/
def totalCharge : Module.End ℂ (H ⊗[ℂ] H) :=
  TensorProduct.map Q LinearMap.id + TensorProduct.map LinearMap.id Q

/-- On a product state the total charge acts on each particle in turn. -/
lemma totalCharge_tmul (u v : H) :
    totalCharge Q (u ⊗ₜ[ℂ] v) = Q u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Q v := by
  simp [totalCharge]

lemma totalCharge_add (R : Module.End ℂ H) :
    totalCharge (Q + R) = totalCharge Q + totalCharge R := by
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.add_apply, totalCharge_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  abel

lemma totalCharge_smul (a : ℂ) : totalCharge (a • Q) = a • totalCharge Q := by
  apply TensorProduct.ext'
  intro u v
  simp [totalCharge_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]

/-- The commutator of two total charges is the total charge of the commutator
of the corresponding one-particle generators. -/
lemma totalCharge_lie (R : Module.End ℂ H) :
    totalCharge ⁅Q, R⁆ = ⁅totalCharge Q, totalCharge R⁆ := by
  apply TensorProduct.ext'
  intro u v
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, totalCharge_tmul,
    map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The total charge of the identity generator is two on every two-particle state. -/
lemma totalCharge_one : totalCharge (1 : Module.End ℂ H) = (2 : ℂ) • 1 := by
  apply TensorProduct.ext'
  intro u v
  simp [totalCharge_tmul, two_smul]

variable (U : H ≃ₗ[ℂ] H)

/-- Taking the total charge of a generator conjugated by a one-particle transformation
gives the same result as conjugating the total charge by the simultaneous transformation
of both particles. -/
lemma totalCharge_conj : totalCharge (U.conj Q) = (pairAction U).conj (totalCharge Q) := by
  apply TensorProduct.ext'
  intro u v
  have hs : (pairAction U).symm (u ⊗ₜ[ℂ] v) = U.symm u ⊗ₜ[ℂ] U.symm v := rfl
  simp only [LinearEquiv.conj_apply_apply, hs, totalCharge_tmul, map_add, pairAction_tmul,
    LinearEquiv.apply_symm_apply]

end PairChannel
