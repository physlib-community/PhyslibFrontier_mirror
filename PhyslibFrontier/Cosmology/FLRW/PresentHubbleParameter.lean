/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Basic
/-!

# The Hubble constant and distances at small redshift

## i. Overview

The Hubble constant `H₀` is Physlib's `FLRW.presentHubbleParameter`. It sets the scale of the
distances to nearby sources. A distance that vanishes at zero redshift and increases there at the
rate `c / H₀`, with `c` the speed of light, is `c z / H₀` at leading order in small redshifts `z`.

## ii. Key results

- `FLRW.sub_isLittleO_of_hasDerivWithinAt_zero` : such a distance is `c z / H₀` at leading order.

## iii. Table of contents

- A. Distances at small redshift

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (11) (at small redshifts the
  distance is approximately `c z / H₀`), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E11.
  [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation
open scoped Topology

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. Distances at small redshift

-/

/-- A distance that vanishes at zero redshift and increases there at the rate `c / H₀` is
  `c z / H₀` at leading order in small redshifts `z`. Here `c` is the speed of light and `H₀` is the
  Hubble constant. -/
lemma sub_isLittleO_of_hasDerivWithinAt_zero {c : SpeedOfLight} {d : ℝ → ℝ} (hd₀ : d 0 = 0)
    (hd : HasDerivWithinAt d (c / presentHubbleParameter U t₀) (Ici 0) 0) :
    (fun z => d z - c * z / presentHubbleParameter U t₀) =o[𝓝[≥] 0] fun z => z := by
  rw [hasDerivWithinAt_iff_isLittleO] at hd
  refine (hd.congr_left fun z => ?_).congr_right fun z => sub_zero z
  rw [hd₀, sub_zero, sub_zero, smul_eq_mul]
  ring

end Cosmology.FLRW
