/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.LoweringOperator
/-!

# Cyclotron raising operator of a planar charged particle

## i. Overview

For positive charge times magnetic field, the raising operator uses the difference
of the horizontal kinetic momentum and `I` times the vertical kinetic momentum.
It is adjoint to the lowering operator on Schwartz wavefunctions.

## ii. Key results

- `LandauSystem.loweringOperator_commutation_raisingOperator` gives the unit commutator.
- `LandauSystem.loweringOperator_inner` gives the adjoint pairing on Schwartz functions.

## iii. Table of contents

- A. Raising operator on Schwartz wavefunctions

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, ladder operators following (1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Complex Constants MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap InnerProductSpace

variable (S : LandauSystem)

/-!

## A. Raising operator on Schwartz wavefunctions

-/

/-- Cyclotron raising operator for positive charge times magnetic field. -/
def raisingOperator : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  (S.momentumScale : ℂ)⁻¹ • (S.kineticMomentum 0 - I • S.kineticMomentum 1)

/-- The cyclotron lowering and raising operators are adjoints on Schwartz wavefunctions. -/
lemma loweringOperator_inner (ψ φ : 𝓢(Space 2, ℂ)) :
    ⟪schwartzEquiv volume (S.loweringOperator ψ), schwartzEquiv volume φ⟫_ℂ =
      ⟪schwartzEquiv volume ψ, schwartzEquiv volume (S.raisingOperator φ)⟫_ℂ := by
  simp only [loweringOperator, raisingOperator, smul_apply, add_apply, sub_apply, map_smul,
    map_add, map_sub, Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_add,
    Submodule.coe_sub, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
    map_inv₀, conj_ofReal, conj_I, neg_mul, ← sub_eq_add_neg]
  simp only [← Submodule.coe_inner, kineticMomentum_inner]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The cyclotron ladder operators satisfy the bosonic commutation relation for positive
charge times magnetic field. -/
lemma loweringOperator_commutation_raisingOperator (h : 0 < S.charge * S.field) :
    ⁅S.loweringOperator, S.raisingOperator⁆ = 1 := by
  simp only [loweringOperator, raisingOperator, smul_lie, lie_smul, add_lie, lie_sub, lie_self,
    ← lie_skew (S.kineticMomentum 1) (S.kineticMomentum 0), kineticMomentum_commutation,
    smul_zero, zero_add, add_zero, smul_smul, ← neg_smul, ← sub_smul]
  have hs : (S.momentumScale : ℂ) ≠ 0 := ofReal_ne_zero.mpr (S.momentumScale_pos h).ne'
  have he : (S.momentumScale : ℂ) ^ 2 = 2 * (ℏ.val : ℂ) * (S.charge * S.field) := by
    exact_mod_cast S.momentumScale_sq h
  refine Eq.trans ?_ (one_smul ℂ (1 : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ)))
  congr 1
  field_simp
  rw [he]
  ring_nf
  simp [I_sq]

end QuantumMechanics.LandauSystem
