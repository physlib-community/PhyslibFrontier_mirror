/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.AngularDiameterDistanceOfRedshift
public import PhyslibFrontier.Cosmology.FLRW.EnergyFlux
/-!

# The luminosity distance as a function of redshift

## i. Overview

A source of luminosity `L` whose light arrives with the energy flux `F` has the luminosity
distance `d_L = √(L / (4π F))`. In an FLRW universe it is `d_L = (1 + z) d_M`, where `z` is the
redshift of the source and `d_M` is the transverse comoving distance. This file takes that
expression as the definition. It then shows that it is `√(L / (4π F))`, for the flux `F` of
`FLRW.energyFlux`.

The luminosity distance and the angular diameter distance `d_A` obey the Etherington relation
`d_L = (1 + z)² d_A`.

## ii. Key results

- `FLRW.luminosityDistanceOfRedshift` : the luminosity distance `d_L(z)`.
- `FLRW.luminosityDistanceOfRedshift_eq_one_add_sq_mul_angularDiameterDistanceOfRedshift` : the
  Etherington relation `d_L = (1 + z)² d_A`.
- `FLRW.luminosityDistanceOfRedshift_redshift_eq_sqrt_div_energyFlux` : `d_L = √(L / (4π F))`.
- `FLRW.luminosityDistanceOfRedshift_sub_isLittleO` : `d_L` is `c z / H₀` at leading order.

## iii. Table of contents

- A. The luminosity distance to a source of given redshift
- B. The Etherington relation
- C. The relation to the received energy flux
- D. Small redshifts

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (11) (the distance law at
  small redshift), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E11. [ref: Hogg1999]
* D. W. Hogg, Distance measures in cosmology, section 7. Equation (20) defines `d_L`,
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S7.E20. Equation (21) relates it to `d_M` and
  `d_A`, https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S7.E21. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation
open scoped Topology

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The luminosity distance to a source of given redshift

-/

variable (U) in
/-- The luminosity distance `d_L = (1 + z) d_M` to a source observed at the present time `t₀` with
  redshift `z`, where `d_M` is the transverse comoving distance
  (Hogg, equation (21) [ref: Hogg1999]). -/
noncomputable def luminosityDistanceOfRedshift (c : SpeedOfLight) (t₀ : PresentTime U) (z : ℝ) :
    ℝ :=
  (1 + z) * U.transverseComovingDistanceOfRedshift c t₀ z

/-- The luminosity distance to a source of zero redshift is zero. -/
@[simp]
lemma luminosityDistanceOfRedshift_zero (c : SpeedOfLight) (t₀ : PresentTime U) :
    U.luminosityDistanceOfRedshift c t₀ 0 = 0 := by
  simp [luminosityDistanceOfRedshift]

/-!

## B. The Etherington relation

-/

/-- The Etherington relation, that the luminosity distance to a source of redshift `z > -1` is
  `(1 + z)²` times its angular diameter distance (Hogg, equation (21) [ref: Hogg1999]). -/
lemma luminosityDistanceOfRedshift_eq_one_add_sq_mul_angularDiameterDistanceOfRedshift
    (c : SpeedOfLight) (t₀ : PresentTime U) {z : ℝ} (hz : -1 < z) :
    U.luminosityDistanceOfRedshift c t₀ z
      = (1 + z) ^ 2 * U.angularDiameterDistanceOfRedshift c t₀ z := by
  have hz₁ : 1 + z ≠ 0 := by linarith
  rw [luminosityDistanceOfRedshift, angularDiameterDistanceOfRedshift]
  field_simp

/-!

## C. The relation to the received energy flux

-/

/-- For a source at nonnegative transverse comoving distance, the luminosity distance is
  `√(L / (4π F))` in terms of its luminosity `L` and the received energy flux `F`
  (Hogg, equation (20) [ref: Hogg1999]). -/
lemma luminosityDistanceOfRedshift_redshift_eq_sqrt_div_energyFlux (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) {L : ℝ} (hL : 0 < L)
    (hr : 0 ≤ U.transverseComovingDistance (U.comovingDistance c t t₀)) :
    U.luminosityDistanceOfRedshift c t₀ (U.redshift t₀ t)
      = √(L / (4 * Real.pi * U.energyFlux c t₀ L t)) := by
  have hz : -1 < U.redshift t₀ t := by
    linarith [U.one_add_redshift_pos t₀.mem ht]
  rw [luminosityDistanceOfRedshift_eq_one_add_sq_mul_angularDiameterDistanceOfRedshift c t₀ hz,
    angularDiameterDistanceOfRedshift_redshift hexp c ht htt₀,
    sqrt_div_energyFlux_eq_one_add_redshift_sq_mul_a_mul_transverseComovingDistance c t₀ ht hL hr]

/-!

## D. Small redshifts

-/

/-- The luminosity distance to a source of small redshift `z` is `c z / H₀` at leading order, where
  `c` is the speed of light and `H₀` is the Hubble constant
  (Hogg, equation (11) [ref: Hogg1999]). -/
lemma luminosityDistanceOfRedshift_sub_isLittleO (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    (fun z => U.luminosityDistanceOfRedshift c t₀ z - c * z / presentHubbleParameter U t₀)
      =o[𝓝[≥] 0] fun z => z :=
  sub_isLittleO_of_hasDerivWithinAt_zero (luminosityDistanceOfRedshift_zero c t₀)
    ((((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_add 1).fun_mul
      (hasDerivWithinAt_transverseComovingDistanceOfRedshift_zero hexp c)).congr_deriv (by simp))

end Cosmology.FLRW
