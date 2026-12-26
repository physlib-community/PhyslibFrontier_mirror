/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.TimeOfRedshift
/-!

# The Hubble parameter as a function of redshift

## i. Overview

Observations measure the redshift of a source, not its time of emission. The expansion history of
a universe is therefore usually given as `H(z)`, the Hubble parameter at the time when light
observed today with redshift `z` was emitted. Its value at `z = 0` is the Hubble constant `H₀`.

## ii. Key results

- `FLRW.hubbleParameterOfRedshift` : the Hubble parameter `H(z)`.
- `FLRW.hubbleParameterOfRedshift_redshift` : at the redshift of light emitted at a past time `t`,
  it is the Hubble parameter `H(t)` at that time.
- `FLRW.one_div_hubbleParameterOfRedshift_mul` : `(1 + z) H(t) / H(z) = a(t₀) / a(t)`, where `a` is
  the scale factor, `t` the time of emission and `t₀` the present time. This factor changes
  `∫ dz / H(z)` into `a(t₀) ∫ dt / a(t)`.
- `FLRW.hubbleParameterOfRedshift_zero` : `H(0) = H₀`.
- `FLRW.hubbleParameterOfRedshift_pos`, `FLRW.continuousOn_hubbleParameterOfRedshift` : `H(z)` is
  positive and continuous.

## iii. Table of contents

- A. The Hubble parameter at a redshift

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 4, equation (14) and the text after it
  (the Hubble parameter `H(z)` measured by an astronomer at redshift `z`),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S4.E14. [ref: Hogg1999]
* S. M. Carroll, Lecture Notes on General Relativity, chapter 8, Cosmology, equation (8.37) and the
  text after it (the Hubble parameter, and the Hubble constant as its present value).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll8.html#:~:text=The%20rate%20of%20expansion%20is%20characterized%20by>.
  [ref: Carroll1997]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The Hubble parameter at a redshift

-/

variable (U) in
/-- The Hubble parameter `H(z)` at the time of emission of the light observed at the present time
  `t₀` with redshift `z`. -/
noncomputable def hubbleParameterOfRedshift (t₀ : PresentTime U) (z : ℝ) : ℝ :=
  hubbleConstant U.a (U.timeOfRedshift t₀ z)

/-- At the redshift of light emitted at a past time, the Hubble parameter as a function of redshift
  is the Hubble parameter at that time. -/
lemma hubbleParameterOfRedshift_redshift (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    U.hubbleParameterOfRedshift t₀ (U.redshift t₀ t) = hubbleConstant U.a t := by
  rw [hubbleParameterOfRedshift, timeOfRedshift_redshift hexp ht htt₀]

/-- For light emitted at a past time `t` and observed at the present time `t₀` with redshift `z`,
  `(1 + z) H(t) / H(z)` is the ratio `a(t₀) / a(t)` of the scale factors today and at emission. Here
  `H` is the Hubble parameter, and `(1 + z) H(t)` is the rate at which the redshift falls with the
  time of emission. -/
lemma one_div_hubbleParameterOfRedshift_mul (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    1 / U.hubbleParameterOfRedshift t₀ (U.redshift t₀ t)
      * ((1 + U.redshift t₀ t) * hubbleConstant U.a t) = U.a t₀ / U.a t := by
  have hH := (hexp.hubbleConstant_pos ht htt₀).ne'
  rw [hubbleParameterOfRedshift_redshift hexp ht htt₀, one_add_redshift]
  field_simp

/-- At zero redshift the Hubble parameter is the Hubble constant `H₀`. -/
lemma hubbleParameterOfRedshift_zero (hexp : U.IsExpandingUntil t₀) :
    U.hubbleParameterOfRedshift t₀ 0 = presentHubbleParameter U t₀ := by
  rw [hubbleParameterOfRedshift, timeOfRedshift_zero hexp, presentHubbleParameter]

/-- In a universe that has expanded up to the present, the Hubble parameter is positive at the
  redshift of any past light. -/
lemma hubbleParameterOfRedshift_pos (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) {z : ℝ} (hz : z ∈ Icc 0 (U.redshift t₀ t)) :
    0 < U.hubbleParameterOfRedshift t₀ z := by
  have hmem := timeOfRedshift_mem_Icc hexp ht htt₀ hz
  exact hexp.hubbleConstant_pos (U.ordConnected_I.out ht t₀.mem hmem) hmem.2

/-- The Hubble parameter is a continuous function of the redshift. -/
lemma continuousOn_hubbleParameterOfRedshift (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) :
    ContinuousOn (U.hubbleParameterOfRedshift t₀) (Icc 0 (U.redshift t₀ t)) :=
  (U.differentiableOn_deriv_a.continuousOn.div U.differentiableOn_a.continuousOn
    fun _ hs => U.a_ne_zero hs).comp (continuousOn_timeOfRedshift hexp ht htt₀)
    fun _ hz => U.ordConnected_I.out ht t₀.mem (timeOfRedshift_mem_Icc hexp ht htt₀ hz)

end Cosmology.FLRW
