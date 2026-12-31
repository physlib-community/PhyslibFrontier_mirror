/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairAction.Basic
/-!

# One-particle symmetries of pair scattering

## i. Overview

An invertible one-particle transformation acts on both legs of an ordered pair.
We retain those transformations that commute with scattering on the pair space.
This is an algebraic symmetry group, without unitarity or continuity conditions.

## ii. Key results

- `PairChannel.symmetryGroup` : the subgroup preserving pair scattering.

## iii. Table of contents

- A. Scattering symmetries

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

## A. Scattering symmetries

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (U : H ≃ₗ[ℂ] H)

variable (S : Module.End ℂ (H ⊗[ℂ] H))

/-- The group of one-particle transformations preserving the scattering block `S`. -/
def symmetryGroup : Subgroup (H ≃ₗ[ℂ] H) where
  carrier := {U | ∀ w, S (pairAction U w) = pairAction U (S w)}
  one_mem' w := by simp
  mul_mem' {U W} hU hW w := by
    rw [pairAction_mul, mul_apply_eq_comp, mul_apply_eq_comp, hU, hW]
  inv_mem' {U} hU w := by
    apply (pairAction U).injective
    rw [← hU, pairAction_inv]
    simp

lemma mem_symmetryGroup_iff : U ∈ symmetryGroup S ↔
    ∀ w, S (pairAction U w) = pairAction U (S w) := Iff.rfl

/-- A one-particle transformation preserves pair scattering if it does so on all product states. -/
lemma mem_symmetryGroup_iff_tmul : U ∈ symmetryGroup S ↔
    ∀ u v, S (U u ⊗ₜ[ℂ] U v) = pairAction U (S (u ⊗ₜ[ℂ] v)) := by
  constructor
  · exact fun h u v => h (u ⊗ₜ[ℂ] v)
  · intro h w
    have he : S.comp (pairAction U).toLinearMap = (pairAction U).toLinearMap.comp S :=
      TensorProduct.ext' h
    exact LinearMap.congr_fun he w

end PairChannel
