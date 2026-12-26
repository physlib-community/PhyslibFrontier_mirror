/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Distances
public import PhyslibFrontier.Cosmology.FLRW.IsExpandingUntil
/-!

# The redshift in an expanding universe

## i. Overview

Light observed at the present time `t₀` and emitted at an earlier time `t` has the redshift `z`
with `1 + z = a(t₀) / a(t)`, where `a` is the scale factor. This is Physlib's `FLRW.redshift`. In a
universe that has expanded up to the present, an earlier time of emission means a larger redshift.
The redshift then labels the times of the past.

The expansion is only assumed up to the present time (`FLRW.IsExpandingUntil`). The results
therefore also hold for a closed universe observed before it starts to contract.

## ii. Key results

- `FLRW.differentiableAt_redshift` : the redshift is differentiable in the time of emission. Its
  rate of change is Physlib's `FLRW.deriv_redshift`.
- `FLRW.strictAntiOn_redshift` : earlier times of emission have larger redshifts.
- `FLRW.image_redshift_Icc` : the redshifts of the light emitted since a past time.

## iii. Table of contents

- A. The redshift and the time of emission
- B. The redshift in an expanding universe

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 3, equation (12) (`1 + z` as the ratio
  of the scale factors at observation and emission),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S3.E12. [ref: Hogg1999]
* G. Lemaître, Un univers homogène de masse constante et de rayon croissant rendant compte de la
  vitesse radiale des nébuleuses extra-galactiques, Ann. Soc. Sci. Bruxelles A 47 (1927), 49–59,
  section 4, equation (22) (the redshift as the ratio of the radii of the universe at observation
  and emission, minus one). English translation in the appendix of J.-P. Luminet's editorial note,
  page 22, <https://arxiv.org/pdf/1305.6470#page=22>. [ref: lemaitre_1927]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation

variable (U : FLRW)

/-!

## A. The redshift and the time of emission

-/

/-- Light emitted at the time of observation has zero redshift. -/
lemma redshift_self {t : Time} (ht : t ∈ U.I) : U.redshift t t = 0 := by
  rw [redshift, div_self (U.a_ne_zero ht), sub_self]

/-- The factor `1 + z` by which the wavelength of light of redshift `z` is stretched is positive. -/
lemma one_add_redshift_pos {t₀ t : Time} (ht₀ : t₀ ∈ U.I) (ht : t ∈ U.I) :
    0 < 1 + U.redshift t₀ t := by
  rw [one_add_redshift]
  exact div_pos (U.a_pos _ ht₀) (U.a_pos _ ht)

/-- The redshift is a differentiable function of the time of emission. -/
lemma differentiableAt_redshift (t₀ : Time) {t : Time} (ht : t ∈ U.I) :
    DifferentiableAt ℝ (U.redshift t₀) t := by
  have h : U.redshift t₀ = fun s => U.a t₀ * (U.a s)⁻¹ - 1 :=
    funext fun s => by rw [redshift, div_eq_mul_inv]
  rw [h]
  exact (((U.differentiableAt_a ht).fun_inv (U.a_ne_zero ht)).const_mul (U.a t₀)).sub_const 1

/-- The redshift is a continuous function of the time of emission. -/
lemma continuousOn_redshift (t₀ : Time) : ContinuousOn (U.redshift t₀) U.I :=
  fun _ ht => (U.differentiableAt_redshift t₀ ht).continuousAt.continuousWithinAt

/-!

## B. The redshift in an expanding universe

-/

variable {U} {t₀ : PresentTime U}

/-- In a universe that has expanded up to the present, the redshift `z` falls with the time of
  emission at a positive rate `(1 + z) H`, where `H` is the Hubble parameter at that time. -/
lemma one_add_redshift_mul_hubbleConstant_pos (hexp : U.IsExpandingUntil t₀) {t : Time}
    (ht : t ∈ U.I) (htt₀ : t ≤ t₀) : 0 < (1 + U.redshift t₀ t) * hubbleConstant U.a t :=
  mul_pos (U.one_add_redshift_pos t₀.mem ht) (hexp.hubbleConstant_pos ht htt₀)

/-- In a universe that has expanded up to the present, light emitted earlier has a larger
  redshift. -/
lemma strictAntiOn_redshift (hexp : U.IsExpandingUntil t₀) :
    StrictAntiOn (U.redshift t₀) {t | t ∈ U.I ∧ t ≤ t₀} := by
  rintro ⟨σ⟩ ⟨hσ, -⟩ ⟨τ⟩ ⟨hτ, hτ₀⟩ hlt
  have hστ : σ < τ := (Time.lt_def _ _).mp hlt
  have hmem : ∀ x ∈ Icc σ τ, (⟨x⟩ : Time) ∈ U.I := fun x => U.mk_mem_I_of_mem_Icc hσ hτ
  refine strictAntiOn_of_deriv_neg (convex_Icc σ τ)
    (fun x hx => (hasDerivAt_mk_of_differentiableAt
      (U.differentiableAt_redshift t₀ (hmem x hx))).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (left_mem_Icc.mpr hστ.le) (right_mem_Icc.mpr hστ.le) hστ
  have hx' := interior_subset hx
  have hxI := hmem x hx'
  rw [(hasDerivAt_mk_of_differentiableAt (U.differentiableAt_redshift t₀ hxI)).deriv,
    U.deriv_redshift hxI, neg_mul, neg_lt_zero]
  exact one_add_redshift_mul_hubbleConstant_pos hexp hxI
    (((Time.le_def _ _).mpr hx'.2).trans hτ₀)

/-- In a universe that has expanded up to the present, light emitted in the past has a positive
  redshift. -/
lemma redshift_pos (hexp : U.IsExpandingUntil t₀) {t : Time} (ht : t ∈ U.I) (htt₀ : t < t₀) :
    0 < U.redshift t₀ t := by
  rw [← U.redshift_self t₀.mem]
  exact strictAntiOn_redshift hexp ⟨ht, htt₀.le⟩ ⟨t₀.mem, le_rfl⟩ htt₀

/-- In a universe that has expanded up to the present, light emitted at different times is observed
  with different redshifts. -/
lemma injOn_redshift (hexp : U.IsExpandingUntil t₀) :
    InjOn (U.redshift t₀) {t | t ∈ U.I ∧ t ≤ t₀} :=
  fun _ hs _ ht h => Time.val_injective (((strictAntiOn_redshift hexp).comp_strictMonoOn
    (f := Time.mk) (s := {σ | (⟨σ⟩ : Time) ∈ U.I ∧ ⟨σ⟩ ≤ (t₀ : Time)})
    (fun _ _ _ _ hlt => (Time.lt_def _ _).mpr hlt) fun _ hσ => hσ).injOn hs ht h)

/-- The light emitted between a past time and the present has every redshift between zero and the
  redshift of that time. -/
lemma image_redshift_Icc (hexp : U.IsExpandingUntil t₀) {t : Time} (ht : t ∈ U.I)
    (htt₀ : t ≤ t₀) : U.redshift t₀ '' Icc t t₀ = Icc 0 (U.redshift t₀ t) := by
  have hsub : Icc t (t₀ : Time) ⊆ U.I := U.ordConnected_I.out ht t₀.mem
  have hanti : AntitoneOn (U.redshift t₀) (Icc t t₀) :=
    (strictAntiOn_redshift hexp).antitoneOn.mono fun s hs => ⟨hsub hs, hs.2⟩
  have himage : (fun σ : ℝ => (⟨σ⟩ : Time)) '' Icc t.val (t₀ : Time).val = Icc t t₀ := by
    ext s
    exact ⟨by rintro ⟨σ, hσ, rfl⟩; exact hσ, fun hs => ⟨s.val, hs, rfl⟩⟩
  have h := ContinuousOn.image_Icc_of_antitoneOn (f := fun σ : ℝ => U.redshift t₀ ⟨σ⟩)
    ((Time.le_def _ _).mp htt₀)
    (fun σ hσ => (hasDerivAt_mk_of_differentiableAt
      (U.differentiableAt_redshift t₀ (hsub hσ))).continuousAt.continuousWithinAt)
    (fun σ hσ τ hτ hle => hanti hσ hτ hle)
  rw [← himage, image_image, h, U.redshift_self t₀.mem]

end Cosmology.FLRW
