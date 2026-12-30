/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhyslibFrontier.QuantumMechanics.LandauSystem.CyclotronFrequency
public import PhyslibFrontier.QuantumMechanics.LandauSystem.CyclotronMode
/-!

# Landau Hamiltonian

## i. Overview

The kinetic energy in a uniform perpendicular magnetic field takes the form of a
harmonic oscillator Hamiltonian in every gauge. We work on Schwartz functions,
without taking the closure of the Hamiltonian.

## ii. Key results

- `LandauSystem.hamiltonian_eq` factors the kinetic energy into ladder operators.
- `LandauSystem.schwartzEquiv_hamiltonian` relates energy to cyclotron occupation.

## iii. Table of contents

- A. Kinetic energy and factorization

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, section 1.4,
  https://arxiv.org/pdf/1606.06687#page=19. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Complex Constants MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

variable (S : LandauSystem)

/-!

## A. Kinetic energy and factorization

-/

/-- The sum of the squared kinetic momenta divided by twice the particle mass. -/
def hamiltonian : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  (2 * (S.mass : ℂ))⁻¹ • (S.kineticMomentum 0 ^ 2 + S.kineticMomentum 1 ^ 2)

/-- When the product of charge and magnetic field is positive, the Landau Hamiltonian
is the cyclotron oscillator Hamiltonian in any gauge. -/
lemma hamiltonian_eq (h : 0 < S.charge * S.field) :
    S.hamiltonian = ((ℏ.val : ℂ) * S.cyclotronFrequency) •
      (S.raisingOperator * S.loweringOperator + (2 : ℂ)⁻¹ • 1) := by
  have hs : (S.momentumScale : ℂ) ^ 2 = 2 * (ℏ.val : ℂ) * (S.charge * S.field) := by
    exact_mod_cast S.momentumScale_sq h
  rw [hamiltonian, eq_add_of_sub_eq (S.momentumScale_sq_smul_raisingOperator_mul_loweringOperator
    h).symm, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hs, cyclotronFrequency,
    ofReal_div, ofReal_mul]
  congr 2 <;> ring

/-- For a positive product of charge and magnetic field, the Hamiltonian on the Schwartz
subspace assigns one cyclotron quantum of energy per excitation plus the zero-point energy. -/
lemma schwartzEquiv_hamiltonian (h : 0 < S.charge * S.field) (ψ : 𝓢(Space 2, ℂ)) :
    schwartzEquiv volume (S.hamiltonian ψ) = ((ℏ.val : ℂ) * S.cyclotronFrequency) •
      ((S.cyclotronMode h).numberOperator (schwartzEquiv volume ψ) +
        (2 : ℂ)⁻¹ • schwartzEquiv volume ψ) := by
  rw [hamiltonian_eq _ h, smul_apply, add_apply, smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_smul, map_add, map_smul, BosonicMode.numberOperator_apply,
    cyclotronMode_annihilation_apply, cyclotronMode_creation_apply]

open Module.End

/-- When the product of charge and magnetic field is positive, the Schwartz embedding
identifies energy eigenstates with cyclotron number eigenstates. -/
lemma hamiltonian_hasEigenvector_iff (h : 0 < S.charge * S.field) (z : ℂ)
    (ψ : 𝓢(Space 2, ℂ)) :
    HasEigenvector S.hamiltonian.toLinearMap
      ((ℏ.val : ℂ) * S.cyclotronFrequency * (z + 2⁻¹)) ψ ↔
    (S.cyclotronMode h).numberOperator.HasEigenvector z (schwartzEquiv volume ψ) := by
  have hc := S.ℏ_mul_cyclotronFrequency_ne_zero h
  simp only [hasEigenvector_iff, mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
    EmbeddingLike.map_ne_zero_iff]
  rw [← (schwartzEquiv volume).injective.eq_iff (a := S.hamiltonian ψ),
    schwartzEquiv_hamiltonian _ h, map_smul, mul_smul _ (z + _), smul_right_inj hc,
    add_smul, add_left_inj]

end QuantumMechanics.LandauSystem
