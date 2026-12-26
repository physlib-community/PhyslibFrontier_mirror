/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.Redshift
/-!

# The time of emission as a function of redshift

## i. Overview

In a universe that has expanded up to the present time `t₀`, light of a given redshift can only
have been emitted at one time of the past. The time of emission is therefore a function of the
redshift `z`, the inverse of Physlib's `FLRW.redshift`.

## ii. Key results

- `FLRW.timeOfRedshift` : the time of emission of light observed today with redshift `z`.
- `FLRW.timeOfRedshift_redshift`, `FLRW.redshift_timeOfRedshift` : it inverts the redshift.
- `FLRW.continuousOn_timeOfRedshift` : it is a continuous function of the redshift.

## iii. Table of contents

- A. The time of emission

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (12) (the relation
  `1 + z = a(t₀) / a(t)` between the redshift and the time of emission, inverted here),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E12. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set

variable {U : FLRW} {t₀ : PresentTime U}

/-!

## A. The time of emission

-/

variable (U) in
/-- The time of emission of the light observed at the present time `t₀` with redshift `z`. It is
  the time `t` of the past with `1 + z = a(t₀) / a(t)`, where `a` is the scale factor. When no light
  from the past of the model has the redshift `z`, the value has no physical meaning. -/
noncomputable def timeOfRedshift (t₀ : PresentTime U) (z : ℝ) : Time :=
  Function.invFunOn (U.redshift t₀) {t | t ∈ U.I ∧ t ≤ t₀} z

/-- The time of emission recovered from the redshift of light emitted at a past time is that
  time. -/
lemma timeOfRedshift_redshift (hexp : U.IsExpandingUntil t₀) {t : Time} (ht : t ∈ U.I)
    (htt₀ : t ≤ t₀) : U.timeOfRedshift t₀ (U.redshift t₀ t) = t :=
  (injOn_redshift hexp).leftInvOn_invFunOn ⟨ht, htt₀⟩

/-- Light with zero redshift is emitted at the present time. -/
lemma timeOfRedshift_zero (hexp : U.IsExpandingUntil t₀) : U.timeOfRedshift t₀ 0 = t₀ := by
  simpa only [U.redshift_self t₀.mem] using timeOfRedshift_redshift hexp t₀.mem le_rfl

/-- Light with a redshift no larger than that of light from a past time was emitted between that
  time and the present. -/
lemma timeOfRedshift_mem_Icc (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) {z : ℝ} (hz : z ∈ Icc 0 (U.redshift t₀ t)) :
    U.timeOfRedshift t₀ z ∈ Icc t t₀ := by
  rw [← image_redshift_Icc hexp ht htt₀] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rwa [timeOfRedshift_redshift hexp (U.ordConnected_I.out ht t₀.mem hs) hs.2]

/-- Light emitted at the time of emission given by a redshift is observed with that redshift. -/
lemma redshift_timeOfRedshift (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) {z : ℝ} (hz : z ∈ Icc 0 (U.redshift t₀ t)) :
    U.redshift t₀ (U.timeOfRedshift t₀ z) = z := by
  rw [← image_redshift_Icc hexp ht htt₀] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rw [timeOfRedshift_redshift hexp (U.ordConnected_I.out ht t₀.mem hs) hs.2]

/-- The time of emission is a continuous function of the redshift. -/
lemma continuousOn_timeOfRedshift (hexp : U.IsExpandingUntil t₀) {t : Time} (ht : t ∈ U.I)
    (htt₀ : t ≤ t₀) :
    ContinuousOn (U.timeOfRedshift t₀) (Icc 0 (U.redshift t₀ t)) := by
  have hsub : Icc t (t₀ : Time) ⊆ U.I := U.ordConnected_I.out ht t₀.mem
  have hinv : LeftInvOn (U.timeOfRedshift t₀) (U.redshift t₀) (Icc t t₀) :=
    fun s hs => timeOfRedshift_redshift hexp (hsub hs) hs.2
  have hcompact : IsCompact (Icc t (t₀ : Time)) :=
    toRealCLE.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc (a := t.val) (b := t₀.toTime.val))
  rw [← image_redshift_Icc hexp ht htt₀, continuousOn_iff_isClosed]
  refine fun C hC => ⟨U.redshift t₀ '' (C ∩ Icc t t₀), ?_, ?_⟩
  · exact ((hcompact.inter_left hC).image_of_continuousOn
      ((U.continuousOn_redshift t₀).mono (inter_subset_right.trans hsub))).isClosed
  · rw [hinv.image_inter', inter_assoc, inter_self]

end Cosmology.FLRW
