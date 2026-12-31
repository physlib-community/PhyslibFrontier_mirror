/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairChannel.Basic
/-!

# Simultaneous transformations of particle pairs

## i. Overview

An invertible one-particle map acts on both legs of an ordered pair.

## ii. Key results

- `PairChannel.pairAction_mul` : composition of simultaneous transformations.

## iii. Table of contents

- A. Simultaneous transformations

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

/-!

## A. Simultaneous transformations

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (U W : H ≃ₗ[ℂ] H)

/-- The simultaneous action of a one-particle transformation on an ordered pair. -/
def pairAction : H ⊗[ℂ] H ≃ₗ[ℂ] H ⊗[ℂ] H := TensorProduct.congr U U

@[simp]
lemma pairAction_tmul (u v : H) :
    pairAction U (u ⊗ₜ[ℂ] v) = U u ⊗ₜ[ℂ] U v := rfl

@[simp]
lemma pairAction_one : pairAction (1 : H ≃ₗ[ℂ] H) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  exact TensorProduct.ext' fun _ _ => rfl

lemma pairAction_mul : pairAction (U * W) = pairAction U * pairAction W := by
  apply LinearEquiv.toLinearMap_injective
  exact TensorProduct.ext' fun _ _ => rfl

lemma pairAction_inv : pairAction U⁻¹ = (pairAction U)⁻¹ := rfl

end PairChannel
