/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.Basic
public import PhyslibFrontier.Cosmology.FLRW.HubbleParameterOfRedshift
public import PhyslibFrontier.Cosmology.FLRW.PresentHubbleParameter
/-!

# The comoving distance as a function of redshift

## i. Overview

The line-of-sight comoving distance to a source observed today with redshift `z` is
`d_C = c ∫₀^z dz' / H(z')`, where `c` is the speed of light and `H(z')` is the Hubble parameter at
redshift `z'`. It is the distance today to a source that moves with the expansion.

Physlib's `FLRW.comovingDistance` is the integral `χ = c ∫ dt' / a(t')` over the travel time of
the light, a distance in comoving coordinates. Here `a` is the scale factor. The two are related by
`d_C = a(t₀) χ`, with `t₀` the present time. They are equal for the common normalisation
`a(t₀) = 1`.

For small redshifts the comoving distance is `c z / H₀` at leading order, with `H₀` the Hubble
constant. This is a modern form of the Hubble-Lemaître law. The historical law relates the recession
velocities of nearby sources to their distances. Lemaître (1927) derived it and estimated the ratio
of velocity to distance. Hubble (1929) presented observational evidence for it.

## ii. Key results

- `FLRW.comovingDistanceOfRedshift` : the comoving distance `d_C = c ∫₀^z dz' / H(z')`.
- `FLRW.comovingDistanceOfRedshift_redshift` : `d_C = a(t₀) χ`.
- `FLRW.hasDerivWithinAt_comovingDistanceOfRedshift` : the rate of change of `d_C` is `c / H(z)`.
- `FLRW.comovingDistanceOfRedshift_sub_isLittleO` : `d_C` is `c z / H₀` at leading order.

## iii. Table of contents

- A. The comoving distance to a source of given redshift
- B. The relation to the travel time of light
- C. The rate of change and small redshifts

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 4, equation (15) (the line-of-sight
  comoving distance), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S4.E15. [ref: Hogg1999]
* D. W. Hogg, Distance measures in cosmology, section 3, equation (11) (at small redshifts the
  distance is approximately `c z / H₀`), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E11.
  [ref: Hogg1999]
* G. Lemaître, Un univers homogène de masse constante et de rayon croissant rendant compte de la
  vitesse radiale des nébuleuses extra-galactiques, Ann. Soc. Sci. Bruxelles A 47 (1927), 49–59,
  section 4. English translation in the appendix of J.-P. Luminet's editorial note. Equation (23),
  page 22 (the recession speed of nearby sources is proportional to their distance),
  <https://arxiv.org/pdf/1305.6470#page=22>. Equation (24), page 23 (the measured ratio of
  recession speed to distance), <https://arxiv.org/pdf/1305.6470#page=23>. [ref: lemaitre_1927]
* E. Hubble, A relation between distance and radial velocity among extra-galactic nebulae,
  Proc. Natl. Acad. Sci. 15 (1929), 168–173. Table 1, page 169 (the measured distances and
  velocities),
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1929-03-15_15_3/page/169>.
  Figure 1, page 172 (the linear relation between velocity and distance),
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1929-03-15_15_3/page/172>.
  [ref: hubble_1929]
* Wikipedia contributors, Comoving and proper distances, section Definitions (the comoving distance
  `χ` as an integral over the travel time of the light, and the proper distance `a(t) χ`).
  <https://en.wikipedia.org/wiki/Comoving_and_proper_distances#Definitions>.
  [ref: wikipedia_comoving_and_proper_distances]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation
open scoped Topology

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The comoving distance to a source of given redshift

-/

variable (U) in
/-- The line-of-sight comoving distance `d_C = c ∫₀^z dz' / H(z')` to a source observed at the
  present time `t₀` with redshift `z`. Here `c` is the speed of light and `H(z')` is the Hubble
  parameter at redshift `z'`. -/
noncomputable def comovingDistanceOfRedshift (c : SpeedOfLight) (t₀ : PresentTime U) (z : ℝ) :
    ℝ :=
  (c : ℝ) * ∫ z' in (0 : ℝ)..z, 1 / U.hubbleParameterOfRedshift t₀ z'

/-- The comoving distance to a source of zero redshift is zero. -/
@[simp]
lemma comovingDistanceOfRedshift_zero (c : SpeedOfLight) (t₀ : PresentTime U) :
    U.comovingDistanceOfRedshift c t₀ 0 = 0 := by
  simp [comovingDistanceOfRedshift]

/-!

## B. The relation to the travel time of light

-/

/-- The comoving distance to a source is the scale factor today times the distance in comoving
  coordinates that its light has travelled since it was emitted. -/
lemma comovingDistanceOfRedshift_redshift (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    U.comovingDistanceOfRedshift c t₀ (U.redshift t₀ t)
      = U.a t₀ * U.comovingDistance c t t₀ := by
  have hle : t.val ≤ (t₀ : Time).val := (Time.le_def _ _).mp htt₀
  have hmem : ∀ τ ∈ Icc t.val (t₀ : Time).val, (⟨τ⟩ : Time) ∈ U.I :=
    fun τ => U.mk_mem_I_of_mem_Icc ht t₀.mem
  have hderiv := fun τ hτ => (hasDerivAt_mk_of_differentiableAt
    (U.differentiableAt_redshift t₀ (hmem τ hτ))).congr_deriv (U.deriv_redshift (hmem τ hτ))
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun z => 1 / U.hubbleParameterOfRedshift t₀ z)
    (by rw [uIcc_of_le hle]; exact fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
    (by rw [min_eq_left hle, max_eq_right hle]; exact fun τ hτ => hderiv τ (Ioo_subset_Icc_self hτ))
    (by
      rw [min_eq_left hle, max_eq_right hle]
      intro τ hτ
      rw [neg_mul, neg_nonpos]
      exact (one_add_redshift_mul_hubbleConstant_pos hexp (hmem τ (Ioo_subset_Icc_self hτ))
        ((Time.le_def _ _).mpr hτ.2.le)).le)
  rw [intervalIntegral.integral_congr (g := fun τ : ℝ => -U.a t₀ * (1 / U.a ⟨τ⟩)) fun τ hτ => ?_,
    intervalIntegral.integral_const_mul, U.redshift_self t₀.mem] at hsubst
  · rw [comovingDistanceOfRedshift, comovingDistance, intervalIntegral.integral_symm, ← hsubst]
    ring
  · rw [uIcc_of_le hle] at hτ
    simp only [Function.comp_apply]
    rw [neg_mul, mul_neg, one_div_hubbleParameterOfRedshift_mul hexp (hmem τ hτ)
      ((Time.le_def _ _).mpr hτ.2), neg_mul, mul_one_div]

/-!

## C. The rate of change and small redshifts

-/

/-- The comoving distance increases with the redshift `z` at the rate `c / H(z)`, where `c` is the
  speed of light and `H(z)` is the Hubble parameter at that redshift. -/
lemma hasDerivWithinAt_comovingDistanceOfRedshift (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (htt₀ : t ≤ t₀) {z : ℝ}
    (hz : z ∈ Icc 0 (U.redshift t₀ t)) :
    HasDerivWithinAt (U.comovingDistanceOfRedshift c t₀) (c / U.hubbleParameterOfRedshift t₀ z)
      (Icc 0 (U.redshift t₀ t)) z := by
  have hcont : ContinuousOn (fun z' => 1 / U.hubbleParameterOfRedshift t₀ z')
      (Icc 0 (U.redshift t₀ t)) :=
    continuousOn_const.div (continuousOn_hubbleParameterOfRedshift hexp ht htt₀)
      fun _ hz' => (hubbleParameterOfRedshift_pos hexp ht htt₀ hz').ne'
  have hint : IntervalIntegrable (fun z' => 1 / U.hubbleParameterOfRedshift t₀ z')
      MeasureTheory.volume 0 z :=
    (hcont.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable
  have : Fact (z ∈ Icc 0 (U.redshift t₀ t)) := ⟨hz⟩
  have h := (intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 (U.redshift t₀ t)) (t := Icc 0 (U.redshift t₀ t)) hint
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z) (hcont z hz)).const_mul
    (c : ℝ)
  rwa [mul_one_div] at h

/-- At zero redshift the comoving distance increases with the redshift at the rate `c / H₀`, where
  `c` is the speed of light and `H₀` is the Hubble constant. -/
lemma hasDerivWithinAt_comovingDistanceOfRedshift_zero (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    HasDerivWithinAt (U.comovingDistanceOfRedshift c t₀) (c / presentHubbleParameter U t₀)
      (Ici 0) 0 := by
  obtain ⟨t, htI, htt₀⟩ := U.exists_lt_mem_I t₀.mem
  have hpos := redshift_pos hexp htI htt₀
  have h := hasDerivWithinAt_comovingDistanceOfRedshift hexp c htI htt₀.le ⟨le_rfl, hpos.le⟩
  rw [hubbleParameterOfRedshift_zero hexp] at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hpos)

/-- The Hubble-Lemaître law, that the comoving distance to a source of small redshift `z` is
  `c z / H₀` at leading order, where `c` is the speed of light and `H₀` is the Hubble constant. -/
lemma comovingDistanceOfRedshift_sub_isLittleO (hexp : U.IsExpandingUntil t₀)
    (c : SpeedOfLight) :
    (fun z => U.comovingDistanceOfRedshift c t₀ z - c * z / presentHubbleParameter U t₀)
      =o[𝓝[≥] 0] fun z => z :=
  sub_isLittleO_of_hasDerivWithinAt_zero (comovingDistanceOfRedshift_zero c t₀)
    (hasDerivWithinAt_comovingDistanceOfRedshift_zero hexp c)

end Cosmology.FLRW
