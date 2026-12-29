/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.PoyntingVector
public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWaveX.EnergyDensity
/-!

# Energy transport by a harmonic plane wave

## i. Overview

A harmonic plane wave transports energy along the positive `x`-axis at the speed of light.
We compute the flux of the travelling wave alone, without a reflected wave.

## ii. Key results

- `harmonicWaveX_poyntingVector_zero` relates the longitudinal flux to the energy density.

## iii. Table of contents

- A. The Poynting vector

## iv. References

* S. J. Ling, J. Sanny and W. Moebs, University Physics Volume 2,
  [section 16.3](https://openstax.org/books/university-physics-volume-2/pages/16-3-energy-carried-by-electromagnetic-waves),
  equations 16.27–16.29. [ref: ling2016university2]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The Poynting vector

-/

/-- A harmonic plane wave travelling in vacuum along the positive `x`-axis
carries no energy in transverse directions. -/
lemma harmonicWaveX_poyntingVector_succ (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) (t : Time)
    (x : Space d.succ) (i : Fin d) :
    (harmonicWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x i.succ = 0 := by
  simp [poyntingVector_apply, Fin.sum_univ_succ, harmonicWaveX_electricField_zero,
    harmonicWaveX_magneticFieldMatrix_succ_succ]

/-- For a harmonic plane wave travelling in vacuum along the positive `x`-axis,
the `x` component of the energy flux equals the speed of light times the energy density. -/
lemma harmonicWaveX_poyntingVector_zero (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    (harmonicWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x 0 =
      𝓕.c.val * (harmonicWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x := by
  have hcne := 𝓕.c.val_ne_zero
  have hμ := 𝓕.μ₀_ne_zero
  rw [poyntingVector_apply, Fin.sum_univ_succ, magneticFieldMatrix_diag_eq_zero, mul_zero,
    zero_add, harmonicWaveX_energyDensity_eq_ε₀_mul_sum_electricField_sq _ hk,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [harmonicWaveX_magneticFieldMatrix_succ_zero_eq_electricField_div _ hk]
  field_simp
  rw [𝓕.c_sq]
  field_simp

end Electromagnetism.ElectromagneticPotential
