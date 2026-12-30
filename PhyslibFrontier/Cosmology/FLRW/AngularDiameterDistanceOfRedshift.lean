/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.TransverseComovingDistanceOfRedshift
/-!

# The angular diameter distance as a function of redshift

## i. Overview

A source of transverse physical size `ℓ` that is seen under a small angle `θ` has the angular
diameter distance `d_A = ℓ / θ`. In an FLRW universe it is `d_A = d_M / (1 + z)`, where `d_M` is
the transverse comoving distance and `z` is the redshift of the source.

At the time `t` of emission an angle `θ` spans the physical length `a(t) r(χ) θ`. Here `a` is the
scale factor, `χ` the comoving coordinate distance travelled by the light and `r` Physlib's
`FLRW.transverseComovingDistance`.

## ii. Key results

- `FLRW.angularDiameterDistanceOfRedshift` : the angular diameter distance `d_A(z)`.
- `FLRW.angularDiameterDistanceOfRedshift_redshift` : `d_A = a(t) r(χ)`.
- `FLRW.angularDiameterDistanceOfRedshift_sub_isLittleO` : `d_A` is `c z / H₀` at leading order.

## iii. Table of contents

- A. The angular diameter distance to a source of given redshift
- B. Small redshifts

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (11) (the distance law at
  small redshift), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E11. [ref: Hogg1999]
* D. W. Hogg, Distance measures in cosmology, section 3, equation (12) (redshift in terms of
  scale factors), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E12. [ref: Hogg1999]
* D. W. Hogg, Distance measures in cosmology, section 6, equation (18) (the angular diameter
  distance), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S6.E18. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation
open scoped Topology

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The angular diameter distance to a source of given redshift

-/

variable (U) in
/-- The angular diameter distance `d_A = d_M / (1 + z)` to a source observed at the present time
  `t₀` with redshift `z`, where `d_M` is the transverse comoving distance
  (Hogg, equation (18) [ref: Hogg1999]). -/
noncomputable def angularDiameterDistanceOfRedshift (c : SpeedOfLight) (t₀ : PresentTime U)
    (z : ℝ) : ℝ :=
  U.transverseComovingDistanceOfRedshift c t₀ z / (1 + z)

/-- The angular diameter distance to a source of zero redshift is zero. -/
@[simp]
lemma angularDiameterDistanceOfRedshift_zero (c : SpeedOfLight) (t₀ : PresentTime U) :
    U.angularDiameterDistanceOfRedshift c t₀ 0 = 0 := by
  simp [angularDiameterDistanceOfRedshift]

/-- The angular diameter distance to a source is `a(t) r(χ)`, where `a(t)` is the scale factor when
  its light was emitted. Here `χ` is the distance in comoving coordinates travelled by the light
  and `r` accounts for the curvature of space (cf. Hogg, equations (12) and (18)
  [ref: Hogg1999]). -/
lemma angularDiameterDistanceOfRedshift_redshift (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    U.angularDiameterDistanceOfRedshift c t₀ (U.redshift t₀ t)
      = U.a t * U.transverseComovingDistance (U.comovingDistance c t t₀) := by
  have ha := U.a_ne_zero ht
  have ha₀ := U.a_ne_zero t₀.mem
  rw [angularDiameterDistanceOfRedshift,
    transverseComovingDistanceOfRedshift_redshift hexp c ht htt₀, one_add_redshift]
  field_simp

/-!

## B. Small redshifts

-/

/-- The angular diameter distance to a source of small redshift `z` is `c z / H₀` at leading order,
  where `c` is the speed of light and `H₀` is the Hubble constant
  (Hogg, equation (11) [ref: Hogg1999]). -/
lemma angularDiameterDistanceOfRedshift_sub_isLittleO (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    (fun z => U.angularDiameterDistanceOfRedshift c t₀ z - c * z / presentHubbleParameter U t₀)
      =o[𝓝[≥] 0] fun z => z :=
  sub_isLittleO_of_hasDerivWithinAt_zero (angularDiameterDistanceOfRedshift_zero c t₀)
    (((hasDerivWithinAt_transverseComovingDistanceOfRedshift_zero hexp c).fun_div
      ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_add 1) (by simp)).congr_deriv (by simp))

end Cosmology.FLRW
