/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Distances
/-!

# The transverse comoving distance near the observer

## i. Overview

Physlib's `FLRW.transverseComovingDistance` is the function `r(χ)` that accounts for the curvature
of space, where `χ` is the line-of-sight distance in comoving coordinates. It vanishes at `χ = 0`
and grows there at unit rate, for every curvature. Near the observer space therefore looks flat.

## ii. Key results

- `FLRW.transverseComovingDistance_zero` : `r(0) = 0`.
- `FLRW.hasDerivAt_transverseComovingDistance_zero` : `r` has unit rate of change at `χ = 0`.

## iii. Table of contents

- A. Distances near the observer

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 5, equation (16) (the transverse comoving
  distance for each sign of the curvature),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S5.E16. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

/-!

## A. Distances near the observer

-/

/-- The transverse comoving distance in comoving coordinates vanishes at zero distance. -/
@[simp]
lemma transverseComovingDistance_zero (U : FLRW) : U.transverseComovingDistance 0 = 0 := by
  rcases lt_trichotomy U.geometry.curvature 0 with hK | hK | hK
  · simp [U.transverseComovingDistance_of_curvature_neg hK]
  · exact U.transverseComovingDistance_of_curvature_eq_zero hK 0
  · simp [U.transverseComovingDistance_of_curvature_pos hK]

/-- Near the observer the curvature of space can be neglected, so the transverse comoving distance
  in comoving coordinates grows at unit rate with the line-of-sight distance. -/
lemma hasDerivAt_transverseComovingDistance_zero (U : FLRW) :
    HasDerivAt U.transverseComovingDistance 1 0 := by
  rcases lt_trichotomy U.geometry.curvature 0 with hK | hK | hK
  · have hk := (Real.sqrt_pos.mpr (neg_pos.mpr hK)).ne'
    rw [funext (U.transverseComovingDistance_of_curvature_neg hK)]
    refine (((hasDerivAt_id (0 : ℝ)).const_mul _).sinh.const_mul _).congr_deriv ?_
    simp [hk]
  · rw [funext (U.transverseComovingDistance_of_curvature_eq_zero hK)]
    exact hasDerivAt_id (0 : ℝ)
  · have hk := (Real.sqrt_pos.mpr hK).ne'
    rw [funext (U.transverseComovingDistance_of_curvature_pos hK)]
    refine (((hasDerivAt_id (0 : ℝ)).const_mul _).sin.const_mul _).congr_deriv ?_
    simp [hk]

end Cosmology.FLRW
