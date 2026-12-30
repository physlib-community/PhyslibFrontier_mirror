/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.PotentialMultiplicationOperator
/-!

# Kinetic momentum in the Landau problem

## i. Overview

Minimal coupling shifts the canonical momentum by a multiple of the vector potential.
The resulting kinetic momenta no longer commute in a nonzero magnetic field for a
particle of nonzero charge. We work on the common invariant domain of Schwartz functions.

## ii. Key results

- `LandauSystem.kineticMomentum_commutation` gives the gauge-independent commutator.
- `LandauSystem.kineticMomentum_inner` gives symmetry on Schwartz functions.

## iii. Table of contents

- A. Kinetic momentum

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, equations (1.14)–(1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Complex Constants MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable (S : LandauSystem) (i : Fin 2)

/-!

## A. Kinetic momentum

-/

/-- The kinetic momentum is the canonical momentum minus charge times vector potential. -/
def kineticMomentum : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  𝐩 i - (S.charge : ℂ) • S.potentialMultiplicationOperator i

lemma kineticMomentum_apply (ψ : 𝓢(Space 2, ℂ)) (x : Space 2) :
    S.kineticMomentum i ψ x = -I * ℏ * ∂[i] ψ x - S.charge * (S.potential i x * ψ x) := by
  simp [kineticMomentum, potentialMultiplicationOperator_apply]

/-- The commutator of kinetic momenta depends on the magnetic field but not the gauge. -/
lemma kineticMomentum_commutation :
    ⁅S.kineticMomentum 0, S.kineticMomentum 1⁆ = (I * ℏ * S.charge * S.field) •
      (1 : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ)) := by
  simp only [kineticMomentum, sub_lie, lie_sub, smul_lie, lie_smul,
    momentum_commutation_momentum, potentialMultiplicationOperator_commutation,
    ← lie_skew (𝐩 _) (S.potentialMultiplicationOperator _),
    smul_zero, sub_zero, smul_neg, zero_sub]
  rw [neg_sub_neg, ← smul_sub,
    potentialMultiplicationOperator_commutation_sub, smul_smul]
  congr 1
  ring

/-- Each kinetic momentum is symmetric for the planar wavefunction inner product. -/
lemma kineticMomentum_inner (ψ φ : 𝓢(Space 2, ℂ)) :
    ⟪schwartzEquiv volume (S.kineticMomentum i ψ), schwartzEquiv volume φ⟫_ℂ =
      ⟪schwartzEquiv volume ψ, schwartzEquiv volume (S.kineticMomentum i φ)⟫_ℂ := by
  have hp := momentumCLM_inner i ψ φ
  simp only [← Submodule.coe_inner] at hp
  simp only [kineticMomentum, sub_apply, smul_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, hp]
  simp only [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    conj_ofReal]
  simp only [← Submodule.coe_inner, schwartzEquiv_inner, potentialMultiplicationOperator_apply,
    map_mul, conj_ofReal]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  ring

end QuantumMechanics.LandauSystem
