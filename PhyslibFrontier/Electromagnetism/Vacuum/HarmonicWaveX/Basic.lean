/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave
/-!

# Fields of a harmonic plane wave

## i. Overview

For a harmonic plane wave travelling along the positive `x`-axis, the electric and magnetic
fields oscillate in phase for each transverse polarization.

## ii. Key results

- `harmonicWaveX_magneticFieldMatrix_succ_zero_eq_electricField_div` relates the two fields.

## iii. Table of contents

- A. The transverse field relation

## iv. References

* S. J. Ling, J. Sanny and W. Moebs, University Physics Volume 2,
  [section 16.3](https://openstax.org/books/university-physics-volume-2/pages/16-3-energy-carried-by-electromagnetic-waves),
  equations 16.27–16.29. [ref: ling2016university2]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The transverse field relation

-/

/-- For a harmonic plane wave travelling in vacuum along the positive `x`-axis,
the spatial field tensor component with transverse index first and longitudinal index
second equals the corresponding transverse electric field component divided by the
speed of light. -/
lemma harmonicWaveX_magneticFieldMatrix_succ_zero_eq_electricField_div (𝓕 : FreeSpace)
    {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) (i : Fin d) :
    (harmonicWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (i.succ, 0) =
      (harmonicWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ / 𝓕.c.val := by
  rw [harmonicWaveX_magneticFieldMatrix_succ_zero _ _ hk, harmonicWaveX_electricField_succ _ _ hk,
    mul_comm 𝓕.c.val k, div_mul_eq_mul_div]

end Electromagnetism.ElectromagneticPotential
