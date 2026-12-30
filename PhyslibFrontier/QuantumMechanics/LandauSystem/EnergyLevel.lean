/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.BosonicMode.NumberSpectrum
public import PhyslibFrontier.QuantumMechanics.LandauSystem.Hamiltonian
/-!

# Landau energy levels

## i. Overview

For positive charge times field, every Schwartz eigenstate has a Landau energy.
If the lowering operator kills a nonzero Schwartz function, every level occurs.
These are statements about eigenvalues on the invariant domain, not about the
spectrum of a self-adjoint extension.

## ii. Key results

- `LandauSystem.exists_energyLevel_of_hamiltonian_hasEigenvalue` excludes other energies.
- `LandauSystem.hamiltonian_hasEigenvalue_iff` gives the levels given a vacuum.

## iii. Table of contents

- A. Energy and level spacing
- B. Point spectrum on Schwartz functions

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, Landau levels,
  https://arxiv.org/pdf/1606.06687#page=19. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Constants MeasureTheory SpaceDHilbertSpace SchwartzSubmodule Module.End
open scoped SchwartzMap

variable (S : LandauSystem)

/-!

## A. Energy and level spacing

-/

/-- Energy of the Landau level with occupation number `n` for positive charge times field. -/
def energyLevel (n : ℕ) : ℝ := ℏ.val * S.cyclotronFrequency * (n + (2 : ℝ)⁻¹)

/-- Adjacent Landau levels differ by one cyclotron quantum. -/
lemma energyLevel_succ (n : ℕ) :
    S.energyLevel (n + 1) = S.energyLevel n + ℏ.val * S.cyclotronFrequency := by
  simp only [energyLevel, Nat.cast_add, Nat.cast_one]
  ring

lemma energyLevel_strictMono (h : 0 < S.charge * S.field) : StrictMono S.energyLevel := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [energyLevel_succ]
  exact lt_add_of_pos_right _ (mul_pos ℏ_pos (S.cyclotronFrequency_pos h))

/-- Changing the vector potential at fixed mass, charge and field preserves every level. -/
lemma energyLevel_eq_of_mass_charge_field (T : LandauSystem) (hm : S.mass = T.mass)
    (hq : S.charge = T.charge) (hB : S.field = T.field) : S.energyLevel = T.energyLevel := by
  funext n
  simp only [energyLevel, cyclotronFrequency, hm, hq, hB]

/-!

## B. Point spectrum on Schwartz functions

-/

/-- When the product of charge and magnetic field is positive, every eigenvalue of the
Landau Hamiltonian on Schwartz functions is a Landau level. -/
lemma exists_energyLevel_of_hamiltonian_hasEigenvalue (h : 0 < S.charge * S.field)
    {E : ℂ} (he : HasEigenvalue S.hamiltonian.toLinearMap E) :
    ∃ n : ℕ, E = S.energyLevel n := by
  obtain ⟨ψ, hψ⟩ := he.exists_hasEigenvector
  let c := (ℏ.val : ℂ) * S.cyclotronFrequency
  have hc := S.ℏ_mul_cyclotronFrequency_ne_zero h
  have hz := S.hamiltonian_hasEigenvector_iff h (E / c - 2⁻¹) ψ
  rw [sub_add_cancel, mul_div_cancel₀ E hc] at hz
  obtain ⟨n, hn⟩ := (S.cyclotronMode h).exists_nat_of_numberOperator_hasEigenvalue
    (hasEigenvalue_of_hasEigenvector (hz.mp hψ))
  refine ⟨n, ?_⟩
  simp only [energyLevel, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_ofNat, ← hn, sub_add_cancel, c, mul_div_cancel₀ E hc]

/-- If the product of charge and magnetic field is positive and a nonzero Schwartz vacuum
exists, the eigenvalues of the Landau Hamiltonian on Schwartz functions are exactly the
Landau levels. -/
lemma hamiltonian_hasEigenvalue_iff (h : 0 < S.charge * S.field)
    {Ω : 𝓢(Space 2, ℂ)} (hΩ : Ω ≠ 0) (ha : S.loweringOperator Ω = 0) (E : ℂ) :
    HasEigenvalue S.hamiltonian.toLinearMap E ↔ ∃ n : ℕ, E = S.energyLevel n := by
  refine ⟨S.exists_energyLevel_of_hamiltonian_hasEigenvalue h, ?_⟩
  rintro ⟨n, rfl⟩
  have hv := (S.cyclotronMode h).numberOperator_hasEigenvector_creation_pow
    (Ω := schwartzEquiv volume Ω) (by simpa using hΩ)
    (by rw [cyclotronMode_annihilation_apply, ha, map_zero]) n
  obtain ⟨ψ, he⟩ := (schwartzEquiv volume).surjective
    (((S.cyclotronMode h).creation ^ n) (schwartzEquiv volume Ω))
  rw [← he, ← hamiltonian_hasEigenvector_iff] at hv
  simpa [energyLevel] using hasEigenvalue_of_hasEigenvector hv

end QuantumMechanics.LandauSystem
