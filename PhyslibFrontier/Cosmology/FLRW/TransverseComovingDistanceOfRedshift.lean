/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.ComovingDistanceOfRedshift
public import PhyslibFrontier.Cosmology.FLRW.CurvatureDensityParameter
public import PhyslibFrontier.Cosmology.FLRW.TransverseComovingDistance
/-!

# The transverse comoving distance as a function of redshift

## i. Overview

Two sources seen at the same redshift `z`, a small angle `θ` apart on the sky, are today separated
by the distance `d_M θ`. The length `d_M` is the transverse comoving distance. It is
`d_M = a(t₀) r(d_C / a(t₀))`, where `a(t₀)` is the scale factor today and `d_C` is the
line-of-sight comoving distance. The function `r` is Physlib's `FLRW.transverseComovingDistance`,
which describes the curvature of space in comoving coordinates.

The curvature density parameter today is `Ω_K`, Physlib's `FLRW.curvatureDensityParameter`, and
`D_H = c / H₀` is the Hubble distance, with `c` the speed of light and `H₀` the Hubble constant.
In a flat universe `d_M = d_C`. It is a hyperbolic sine of `d_C` for `Ω_K > 0` and a sine for
`Ω_K < 0`. For every curvature `d_M` is `c z / H₀` at leading order in small redshifts.

## ii. Key results

- `FLRW.transverseComovingDistanceOfRedshift` : the transverse comoving distance `d_M(z)`.
- `FLRW.transverseComovingDistanceOfRedshift_redshift` : `d_M = a(t₀) r(χ)`, where `χ` is the
  distance in comoving coordinates travelled by the light.
- `FLRW.transverseComovingDistanceOfRedshift_of_curvature_eq_zero` : `d_M = d_C` in a flat
  universe.
- `FLRW.transverseComovingDistanceOfRedshift_of_curvatureDensityParameter_pos`, `..._neg` : the
  hyperbolic sine and sine forms in `Ω_K`.
- `FLRW.transverseComovingDistanceOfRedshift_sub_isLittleO` : `d_M` is `c z / H₀` at leading order.

## iii. Table of contents

- A. The transverse comoving distance to a source of given redshift
- B. The three signs of the curvature
- C. Small redshifts

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (11) (the distance law at
  small redshift), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E11. [ref: Hogg1999]
* D. W. Hogg, Distance measures in cosmology, section 5, equation (16) (the transverse comoving
  distance for each sign of the curvature),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S5.E16. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation
open scoped Topology

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The transverse comoving distance to a source of given redshift

-/

variable (U) in
/-- The transverse comoving distance `d_M = a(t₀) r(d_C / a(t₀))` to a source observed at the
  present time `t₀` with redshift `z`. Here `a` is the scale factor, `d_C` is the line-of-sight
  comoving distance and `r` accounts for the curvature of space
  (cf. Hogg, equation (16) [ref: Hogg1999]). -/
noncomputable def transverseComovingDistanceOfRedshift (c : SpeedOfLight) (t₀ : PresentTime U)
    (z : ℝ) : ℝ :=
  U.a t₀ * U.transverseComovingDistance (U.comovingDistanceOfRedshift c t₀ z / U.a t₀)

/-- The transverse comoving distance to a source of zero redshift is zero. -/
@[simp]
lemma transverseComovingDistanceOfRedshift_zero (c : SpeedOfLight) (t₀ : PresentTime U) :
    U.transverseComovingDistanceOfRedshift c t₀ 0 = 0 := by
  simp [transverseComovingDistanceOfRedshift]

/-- The transverse comoving distance to a source is the scale factor today times `r(χ)`, where `χ`
  is the distance in comoving coordinates travelled by its light and `r` accounts for the curvature
  of space (cf. Hogg, equation (16) [ref: Hogg1999]). -/
lemma transverseComovingDistanceOfRedshift_redshift (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    U.transverseComovingDistanceOfRedshift c t₀ (U.redshift t₀ t)
      = U.a t₀ * U.transverseComovingDistance (U.comovingDistance c t t₀) := by
  rw [transverseComovingDistanceOfRedshift, comovingDistanceOfRedshift_redshift hexp c ht htt₀,
    mul_div_cancel_left₀ _ (U.a_ne_zero t₀.mem)]

/-!

## B. The three signs of the curvature

-/

/-- In a flat universe the transverse comoving distance equals the line-of-sight comoving
  distance (Hogg, equation (16) [ref: Hogg1999]). -/
lemma transverseComovingDistanceOfRedshift_of_curvature_eq_zero (hK : U.geometry.curvature = 0)
    (c : SpeedOfLight) (t₀ : PresentTime U) (z : ℝ) :
    U.transverseComovingDistanceOfRedshift c t₀ z = U.comovingDistanceOfRedshift c t₀ z := by
  rw [transverseComovingDistanceOfRedshift,
    U.transverseComovingDistance_of_curvature_eq_zero hK,
    mul_div_cancel₀ _ (U.a_ne_zero t₀.mem)]

/-- For a positive curvature density parameter `Ω_K`, where space is hyperbolic, the transverse
  comoving distance is `d_M = (D_H / √Ω_K) sinh (√Ω_K d_C / D_H)`. Here `D_H = c / H₀` is the
  Hubble distance, `c` the speed of light, `H₀` the Hubble constant and `d_C` the line-of-sight
  comoving distance (Hogg, equation (16) [ref: Hogg1999]). -/
lemma transverseComovingDistanceOfRedshift_of_curvatureDensityParameter_pos
    (hexp : U.IsExpandingUntil t₀) {c : SpeedOfLight}
    (hΩ : 0 < U.curvatureDensityParameter c t₀) (z : ℝ) :
    U.transverseComovingDistanceOfRedshift c t₀ z
      = c / presentHubbleParameter U t₀ / √(U.curvatureDensityParameter c t₀)
        * Real.sinh (√(U.curvatureDensityParameter c t₀)
          * (U.comovingDistanceOfRedshift c t₀ z / (c / presentHubbleParameter U t₀))) := by
  have hH := hexp.hubbleConstant_pos t₀.mem le_rfl
  have hK := (U.curvatureDensityParameter_pos_iff c t₀.mem hH.ne').mp hΩ
  have hR :=
    U.div_hubbleConstant_div_sqrt_abs_curvatureDensityParameter_eq_a_div_sqrt_abs_curvature
      c t₀.mem hH
  have harg := U.sqrt_abs_curvatureDensityParameter_mul_div_eq c t₀.mem hH
    (U.comovingDistanceOfRedshift c t₀ z)
  rw [abs_of_pos hΩ, abs_of_neg hK] at hR harg
  rw [transverseComovingDistanceOfRedshift, U.transverseComovingDistance_of_curvature_neg hK,
    presentHubbleParameter, hR, harg]
  ring

/-- For a negative curvature density parameter `Ω_K`, where space is spherical, the transverse
  comoving distance is `d_M = (D_H / √(-Ω_K)) sin (√(-Ω_K) d_C / D_H)`. Here `D_H = c / H₀` is the
  Hubble distance, `c` the speed of light, `H₀` the Hubble constant and `d_C` the line-of-sight
  comoving distance (Hogg, equation (16) [ref: Hogg1999]). -/
lemma transverseComovingDistanceOfRedshift_of_curvatureDensityParameter_neg
    (hexp : U.IsExpandingUntil t₀) {c : SpeedOfLight}
    (hΩ : U.curvatureDensityParameter c t₀ < 0) (z : ℝ) :
    U.transverseComovingDistanceOfRedshift c t₀ z
      = c / presentHubbleParameter U t₀ / √(-U.curvatureDensityParameter c t₀)
        * Real.sin (√(-U.curvatureDensityParameter c t₀)
          * (U.comovingDistanceOfRedshift c t₀ z / (c / presentHubbleParameter U t₀))) := by
  have hH := hexp.hubbleConstant_pos t₀.mem le_rfl
  have hK := (U.curvatureDensityParameter_neg_iff c t₀.mem hH.ne').mp hΩ
  have hR :=
    U.div_hubbleConstant_div_sqrt_abs_curvatureDensityParameter_eq_a_div_sqrt_abs_curvature
      c t₀.mem hH
  have harg := U.sqrt_abs_curvatureDensityParameter_mul_div_eq c t₀.mem hH
    (U.comovingDistanceOfRedshift c t₀ z)
  rw [abs_of_neg hΩ, abs_of_pos hK] at hR harg
  rw [transverseComovingDistanceOfRedshift, U.transverseComovingDistance_of_curvature_pos hK,
    presentHubbleParameter, hR, harg]
  ring

/-!

## C. Small redshifts

-/

/-- At zero redshift the transverse comoving distance increases with the redshift at the rate
  `c / H₀`, where `c` is the speed of light and `H₀` is the Hubble constant
  (cf. Hogg, equation (11) [ref: Hogg1999]). -/
lemma hasDerivWithinAt_transverseComovingDistanceOfRedshift_zero (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    HasDerivWithinAt (U.transverseComovingDistanceOfRedshift c t₀)
      (c / presentHubbleParameter U t₀) (Ici 0) 0 := by
  have ha := U.a_ne_zero t₀.mem
  have hr : HasDerivAt U.transverseComovingDistance 1
      (U.comovingDistanceOfRedshift c t₀ 0 / U.a t₀) := by
    simpa using U.hasDerivAt_transverseComovingDistance_zero
  refine ((hr.comp_hasDerivWithinAt 0
    ((hasDerivWithinAt_comovingDistanceOfRedshift_zero hexp c).div_const (U.a t₀))).const_mul
      (U.a t₀)).congr_deriv ?_
  field_simp

/-- The transverse comoving distance to a source of small redshift `z` is `c z / H₀` at leading
  order, for every curvature of space. Here `c` is the speed of light and `H₀` is the Hubble
  constant (Hogg, equation (11) [ref: Hogg1999]). -/
lemma transverseComovingDistanceOfRedshift_sub_isLittleO (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    (fun z => U.transverseComovingDistanceOfRedshift c t₀ z - c * z / presentHubbleParameter U t₀)
      =o[𝓝[≥] 0] fun z => z :=
  sub_isLittleO_of_hasDerivWithinAt_zero (transverseComovingDistanceOfRedshift_zero c t₀)
    (hasDerivWithinAt_transverseComovingDistanceOfRedshift_zero hexp c)

end Cosmology.FLRW
