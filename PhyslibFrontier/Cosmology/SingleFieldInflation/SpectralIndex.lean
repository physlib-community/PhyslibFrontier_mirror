/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.SingleFieldInflation.SlowRollEta
public import PhyslibFrontier.Cosmology.SingleFieldInflation.TensorToScalarRatio
/-!

# The spectral index

## i. Overview

The spectral index `n_s` describes how the size of the density perturbations from inflation depends
on their wavelength. The perturbations have the same size at every wavelength when `n_s = 1`. To
first order in the slow-roll parameters of the inflaton potential, `n_s = 1 - 6ε + 2η`. The small
slow-roll parameters of inflation therefore make `n_s` close to one.

## ii. Key results

- `Cosmology.SingleFieldInflation.spectralIndex` : the spectral index `n_s = 1 - 6ε + 2η`.
- `Cosmology.SingleFieldInflation.spectralIndex_eq_tensorToScalarRatio` : `n_s = 1 - 3r/8 + 2η`,
  with `r` the tensor-to-scalar ratio.

## iii. Table of contents

- A. The spectral index
- B. The relation to the tensor-to-scalar ratio

## iv. References

* D. Baumann, TASI Lectures on Inflation, section 13.1, equation (232), which gives `n_s` in terms
  of the slow-roll parameters of the Hubble rate.
  https://ar5iv.labs.arxiv.org/html/0907.5424#S13.SS1. [ref: baumann_2009_tasi]
* D. Baumann, TASI Lectures on Inflation, section 13.2, equation (234), which relates those
  parameters to `ε` and `η` of the potential.
  https://ar5iv.labs.arxiv.org/html/0907.5424#S13.SS2. [ref: baumann_2009_tasi]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-!

## A. The spectral index

-/

/-- The spectral index `n_s = 1 - 6ε + 2η` of slow-roll inflation, for density perturbations
  produced when the inflaton has the field value `φ`. Here `ε` and `η` are the slow-roll parameters
  at `φ`. -/
def spectralIndex (φ : ℝ) : ℝ := 1 - 6 * I.slowRollEpsilon φ + 2 * I.slowRollEta φ

/-- The spectral index is `n_s = 1 - 6ε + 2η`, with `ε` and `η` the slow-roll parameters at the
  field value `φ`. -/
lemma spectralIndex_eq (φ : ℝ) :
    I.spectralIndex φ = 1 - 6 * I.slowRollEpsilon φ + 2 * I.slowRollEta φ := rfl

/-!

## B. The relation to the tensor-to-scalar ratio

-/

/-- The spectral index is `n_s = 1 - 3r/8 + 2η`, with `r` the tensor-to-scalar ratio and `η` the
  slow-roll parameter at the field value `φ`. -/
lemma spectralIndex_eq_tensorToScalarRatio (φ : ℝ) :
    I.spectralIndex φ = 1 - 3 * I.tensorToScalarRatio φ / 8 + 2 * I.slowRollEta φ := by
  rw [spectralIndex_eq, tensorToScalarRatio_eq]
  ring

end Cosmology.SingleFieldInflation
