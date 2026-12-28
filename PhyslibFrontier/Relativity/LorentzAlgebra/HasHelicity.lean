/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.Covariance
/-!

# Spin states of definite helicity

## i. Overview

The helicity of a particle is the component of its spin along its direction of motion. A massless
particle has the helicity `h` when its Pauli–Lubanski vector is `h` times its four-momentum,
`W^μ = h p^μ`.

The spin states of a particle carry a representation `ρ` of the Lorentz algebra. Physlib's
generators are real, so the Pauli–Lubanski vector acts on the spin states by the imaginary unit
times `ρ (pauliLubanski p μ)`. A spin state `ψ` has helicity `h` at the four-momentum `p` when, for
every component `μ`, this operator multiplies `ψ` by `h * p μ`. The Pauli–Lubanski vector is
orthogonal to the four-momentum. So a nonzero helicity in this sense requires a massless particle.

A nonzero spin state has at most one helicity. The helicity is also Lorentz invariant. All
observers related by proper Lorentz transformations agree on it.

## ii. Key results

- `lorentzAlgebra.HasHelicity` : a spin state has a given helicity at a four-momentum.
- `lorentzAlgebra.HasHelicity.unique` : a nonzero spin state has at most one helicity.
- `lorentzAlgebra.hasHelicity_lorentzGroup_smul_iff` : helicity is Lorentz invariant.

## iii. Table of contents

- A. Definite helicity
- B. Lorentz invariance

## iv. References

* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields, subsection
  Helicity representations (for massless particles `W^μ = λ P^μ`, with the helicity `λ`).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Helicity_representations>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Complex

namespace lorentzAlgebra

variable {A V : Type*} [Ring A] [Algebra ℝ A] [AddCommGroup V] [Module ℂ V] [Module A V]

/-!

## A. Definite helicity

-/

/-- The spin state `ψ` of a particle of four-momentum `p` has helicity `h`. Each component of the
Pauli–Lubanski vector acts on `ψ` as `h` times that component of `p`. The representation `ρ` gives
the action of the Lorentz algebra on the spin states. -/
def HasHelicity (ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A) (p : Lorentz.Vector 3) (ψ : V) (h : ℝ) : Prop :=
  ∀ μ, I • ρ (pauliLubanski p μ) • ψ = (h * p μ : ℂ) • ψ

variable {ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A} {p : Lorentz.Vector 3} {ψ : V} {h h' : ℝ}

/-- A spin state `ψ` has helicity `h` at the four-momentum `p` exactly when the imaginary unit times
each component of the Pauli–Lubanski vector multiplies `ψ` by `h` times that component of `p`. -/
lemma hasHelicity_iff :
    HasHelicity ρ p ψ h ↔ ∀ μ, I • ρ (pauliLubanski p μ) • ψ = (h * p μ : ℂ) • ψ := Iff.rfl

/-- A multiple of a spin state of definite helicity has the same helicity. -/
lemma HasHelicity.smul [SMulCommClass A ℂ V] (hψ : HasHelicity ρ p ψ h) (a : ℂ) :
    HasHelicity ρ p (a • ψ) h := fun μ => by
  rw [smul_comm (ρ _) a, smul_comm I a, hψ μ, smul_comm a]

/-- A nonzero spin state has at most one helicity at a nonzero four-momentum. -/
lemma HasHelicity.unique (hψ : HasHelicity ρ p ψ h) (hψ' : HasHelicity ρ p ψ h') (hp : p ≠ 0)
    (hψ0 : ψ ≠ 0) : h = h' := by
  obtain ⟨μ, hμ⟩ : ∃ μ, p μ ≠ 0 := by
    by_contra! H
    exact hp (Lorentz.Vector.eq_of_apply_eq H)
  have H := smul_left_injective ℂ hψ0 ((hψ μ).symm.trans (hψ' μ))
  exact_mod_cast mul_right_cancel₀ (ofReal_ne_zero.mpr hμ) H

/-- A spin state of definite helicity is annihilated by each component `μ` of the Pauli–Lubanski
vector along which the four-momentum vanishes. -/
lemma HasHelicity.pauliLubanski_smul_eq_zero (hψ : HasHelicity ρ p ψ h) {μ : Fin 1 ⊕ Fin 3}
    (hμ : p μ = 0) :
    ρ (pauliLubanski p μ) • ψ = 0 := by
  have h' := hψ μ
  rw [hμ, ofReal_zero, mul_zero, zero_smul] at h'
  exact (smul_eq_zero.mp h').resolve_left I_ne_zero

/-!

## B. Lorentz invariance

-/

variable [IsScalarTower ℝ A V] [SMulCommClass A ℂ V] {Λ : LorentzGroup 3}

/-- A proper Lorentz transformation `Λ` of a particle keeps its helicity `h`. The spin states
transform by `S`, which conjugates the Lorentz generators as `Λ` does. -/
lemma HasHelicity.lorentzGroup_smul (hψ : HasHelicity ρ p ψ h) (hΛ : LorentzGroup.IsProper Λ)
    (S : Aˣ) (hS : ∀ X, ρ (adjointAction Λ X) = S * ρ X * (S⁻¹ : Aˣ)) :
    HasHelicity ρ (Λ • p) ((S : A) • ψ) h := fun μ => by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper Λ hΛ, map_sum, Finset.sum_smul, Finset.smul_sum,
    Lorentz.Vector.smul_eq_sum, ofReal_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, hS, smul_assoc, ← mul_smul, Units.inv_mul_cancel_right, mul_smul,
    smul_comm I (Λ.1 μ ν), ← smul_comm (S : A) I, hψ ν, smul_comm (S : A), ← Complex.coe_smul,
    smul_smul, ofReal_mul, mul_left_comm]

/-- Helicity is Lorentz invariant. A spin state has helicity `h` at the four-momentum `p` exactly
when the transformed spin state has helicity `h` at the transformed four-momentum. The spin states
transform by `S`, which conjugates the Lorentz generators as the proper Lorentz transformation `Λ`
does. -/
lemma hasHelicity_lorentzGroup_smul_iff (hΛ : LorentzGroup.IsProper Λ) (S : Aˣ)
    (hS : ∀ X, ρ (adjointAction Λ X) = S * ρ X * (S⁻¹ : Aˣ)) :
    HasHelicity ρ (Λ • p) ((S : A) • ψ) h ↔ HasHelicity ρ p ψ h := by
  refine ⟨fun H => ?_, fun H => H.lorentzGroup_smul hΛ S hS⟩
  have hΛ' : LorentzGroup.IsProper Λ⁻¹ := by
    rw [LorentzGroup.isProper_iff] at hΛ ⊢
    rw [map_inv, hΛ, inv_one]
  have hS' (X : lorentzAlgebra) : ρ (adjointAction Λ⁻¹ X) = (S⁻¹ : Aˣ) * ρ X * (S⁻¹⁻¹ : Aˣ) := by
    have hX := hS (adjointAction Λ⁻¹ X)
    rw [← adjointAction_mul_apply, mul_inv_cancel, adjointAction_one_apply] at hX
    simp [hX, mul_assoc]
  simpa [← mul_smul] using H.lorentzGroup_smul hΛ' S⁻¹ hS'

end lorentzAlgebra
