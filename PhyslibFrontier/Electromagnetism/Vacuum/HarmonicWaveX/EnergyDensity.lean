/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity
public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWaveX.Basic
/-!

# Energy density of a harmonic plane wave

## i. Overview

For a harmonic plane wave travelling along the positive `x`-axis, the electric and magnetic
fields oscillate in phase for each transverse polarization.
The fields contribute equally to the energy density in vacuum.

## ii. Key results

- `harmonicWaveX_energyDensity` gives the energy density for arbitrary transverse phases.

## iii. Table of contents

- A. The energy density

## iv. References

* S. J. Ling, J. Sanny and W. Moebs, University Physics Volume 2,
  [section 16.3](https://openstax.org/books/university-physics-volume-2/pages/16-3-energy-carried-by-electromagnetic-waves),
  equations 16.27–16.29. [ref: ling2016university2]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The energy density

-/

/-- The energy density of a harmonic plane wave in vacuum is the vacuum permittivity
times the sum of the squared transverse electric field components. -/
lemma harmonicWaveX_energyDensity_eq_ε₀_mul_sum_electricField_sq
    (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) :
    (harmonicWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x = 𝓕.ε₀ * ∑ i : Fin d,
      ((harmonicWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ) ^ 2 := by
  have hcne := 𝓕.c.val_ne_zero
  rw [energyDensity_def, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, harmonicWaveX_electricField_zero,
    magneticFieldMatrix_diag_eq_zero,
    harmonicWaveX_magneticFieldMatrix_succ_succ,
    harmonicWaveX_magneticFieldMatrix_succ_zero_eq_electricField_div _ hk, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [magneticFieldMatrix_antisymm _ t x 0 i.succ,
    harmonicWaveX_magneticFieldMatrix_succ_zero_eq_electricField_div _ hk]
  field_simp
  rw [𝓕.c_sq]
  field_simp
  ring

/-- Each transverse polarization of a harmonic plane wave contributes to the energy density
an amount equal to the vacuum permittivity times its squared electric-field amplitude
times the squared cosine of its local phase at position `x` and time `t`. -/
lemma harmonicWaveX_energyDensity (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) :
    (harmonicWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x = 𝓕.ε₀ * ∑ i, E₀ i ^ 2 *
      Real.cos (k * 𝓕.c * t.val - k * x 0 + φ i) ^ 2 := by
  rw [harmonicWaveX_energyDensity_eq_ε₀_mul_sum_electricField_sq _ hk]
  simp only [harmonicWaveX_electricField_succ _ _ hk, mul_pow]

end Electromagnetism.ElectromagneticPotential
