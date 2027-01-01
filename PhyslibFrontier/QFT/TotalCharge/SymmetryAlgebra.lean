/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairAction.SymmetryGroup
public import Mathlib.Algebra.Lie.Subalgebra
public import PhyslibFrontier.QFT.TotalCharge.LieHom
/-!

# Infinitesimal symmetries of pair scattering

## i. Overview

We study the complex Lie algebra of one-particle generators whose additive actions
commute with the scattering block. No self-adjointness condition is imposed.
Conjugation by a scattering symmetry gives another such generator, even if the
transformation mixes momentum labels. This statement needs no exponential map
or Lie group structure on the group of invertible transformations.

## ii. Key results

- `PairChannel.symmetryAlgebra` : the Lie algebra of additive symmetries.
- `PairChannel.conj_mem_symmetryAlgebra_iff` : invariance under finite symmetries.

## iii. Table of contents

- A. Additive symmetries
- B. Conjugation by finite symmetries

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

## A. Additive symmetries

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (S : Module.End ℂ (H ⊗[ℂ] H))

/-- One-particle generators of additive symmetries of the scattering block `S`. -/
def symmetryAlgebra : LieSubalgebra ℂ (Module.End ℂ H) where
  carrier := {Q | Commute S (totalCharge Q)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ← totalChargeLieHom_apply, map_zero]
    exact Commute.zero_right _
  add_mem' {Q R} hQ hR := by
    rw [Set.mem_ofPred_eq, totalCharge_add]
    exact Commute.add_right hQ hR
  smul_mem' a Q hQ := by
    rw [Set.mem_ofPred_eq, totalCharge_smul, commute_iff_eq, mul_smul_comm, smul_mul_assoc,
      (show Commute S (totalCharge Q) from hQ).eq]
  lie_mem' {Q R} hQ hR := by
    rw [Set.mem_ofPred_eq, totalCharge_lie, Ring.lie_def]
    exact Commute.sub_right (Commute.mul_right hQ hR) (Commute.mul_right hR hQ)

variable (Q : Module.End ℂ H)

lemma mem_symmetryAlgebra_iff : Q ∈ symmetryAlgebra S ↔ Commute S (totalCharge Q) := Iff.rfl

/-- The identity generator is an additive symmetry of every scattering block. -/
lemma one_mem_symmetryAlgebra : (1 : Module.End ℂ H) ∈ symmetryAlgebra S := by
  rw [mem_symmetryAlgebra_iff, totalCharge_one]
  exact (Commute.one_right S).smul_right 2

/-- A generator is a symmetry of pair scattering exactly when acting on both particles
before scattering gives the same result as acting on both after scattering, for every
incoming product state. -/
lemma mem_symmetryAlgebra_iff_tmul : Q ∈ symmetryAlgebra S ↔
    ∀ u v, S (Q u ⊗ₜ[ℂ] v) + S (u ⊗ₜ[ℂ] Q v) = totalCharge Q (S (u ⊗ₜ[ℂ] v)) := by
  rw [mem_symmetryAlgebra_iff, commute_iff_eq]
  constructor
  · intro h u v
    simpa only [mul_apply_eq_comp, totalCharge_tmul, map_add] using
      LinearMap.congr_fun h (u ⊗ₜ[ℂ] v)
  · intro h
    apply TensorProduct.ext'
    intro u v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, totalCharge_tmul, map_add, h]

/-!

## B. Conjugation by finite symmetries

-/

variable (U : H ≃ₗ[ℂ] H)

/-- Conjugating an additive symmetry generator by a finite scattering symmetry gives
another additive symmetry generator. -/
lemma conj_mem_symmetryAlgebra (hU : U ∈ symmetryGroup S) (hQ : Q ∈ symmetryAlgebra S) :
    U.conj Q ∈ symmetryAlgebra S := by
  have hi := (mem_symmetryGroup_iff U⁻¹ S).mp ((symmetryGroup S).inv_mem hU)
  rw [pairAction_inv] at hi
  rw [mem_symmetryAlgebra_iff, totalCharge_conj, commute_iff_eq]
  apply LinearMap.ext
  intro w
  have hc := LinearMap.congr_fun ((mem_symmetryAlgebra_iff S Q).mp hQ).eq
    ((pairAction U).symm w)
  simp only [mul_apply_eq_comp] at hc
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.conj_apply_apply,
    LinearEquiv.conj_apply_apply, (mem_symmetryGroup_iff U S).mp hU, hc]
  exact congrArg (pairAction U) (congrArg (totalCharge Q) (hi w))

/-- Conjugation by a finite symmetry preserves membership in the scattering
symmetry algebra in both directions. -/
lemma conj_mem_symmetryAlgebra_iff (hU : U ∈ symmetryGroup S) :
    U.conj Q ∈ symmetryAlgebra S ↔ Q ∈ symmetryAlgebra S := by
  refine ⟨fun h => ?_, conj_mem_symmetryAlgebra S Q U hU⟩
  have hi : U.symm ∈ symmetryGroup S := (symmetryGroup S).inv_mem hU
  have he : U.symm.conj (U.conj Q) = Q := by
    ext w
    simp
  exact he ▸ conj_mem_symmetryAlgebra S _ _ hi h

end PairChannel
