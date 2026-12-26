/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.ComovingDistanceOfRedshift
/-!

# Distances in the Einstein-de Sitter universe

## i. Overview

The Einstein-de Sitter universe is the flat universe filled with pressureless matter. Its scale
factor grows as `a(t) ∝ t^(2/3)`, where `t` is the time since the Big Bang. This is Physlib's
`FLRW.einsteinDeSitter`.

In this universe the distances have closed forms. Light observed at the present time `t₀` with
redshift `z` was emitted at the time `t₀ (1 + z)^(-3/2)`. The Hubble parameter at that time is
`H(z) = H₀ (1 + z)^(3/2)`, where `H₀` is the Hubble constant. Integrating `c / H(z)`, with `c` the
speed of light, gives the comoving distance `d_C = (2 c / H₀) (1 - 1 / √(1 + z))`.

## ii. Key results

- `FLRW.isExpandingUntil_einsteinDeSitter` : the Einstein-de Sitter universe has always expanded.
- `FLRW.timeOfRedshift_einsteinDeSitter` : light of redshift `z` was emitted at `t₀ (1 + z)^(-3/2)`.
- `FLRW.hubbleParameterOfRedshift_einsteinDeSitter` : `H(z) = H₀ (1 + z)^(3/2)`.
- `FLRW.comovingDistanceOfRedshift_einsteinDeSitter` : `d_C = (2 c / H₀) (1 - 1 / √(1 + z))`.

## iii. Table of contents

- A. The Hubble parameter and the expansion
- B. The redshift and the time of emission
- C. The comoving distance

## iv. References

* A. Einstein and W. de Sitter, On the relation between the expansion and the mean density of the
  universe, Proc. Natl. Acad. Sci. U.S.A. 18 (1932), 213–214, eqs. (1)–(2), the flat
  matter-dominated Einstein–de Sitter cosmological model.
  <https://doi.org/10.1073/pnas.18.3.213>. [ref: einstein_de_sitter_1932]
* D. W. Hogg, Distance measures in cosmology, section 5, equation (17),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S5.E17. Equation (17) gives the transverse
  comoving distance without a cosmological constant. In a flat universe this equals the comoving
  distance. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time Set FriedmannEquation

variable {s : Time} {hs : 0 < s.val}

/-!

## A. The Hubble parameter and the expansion

-/

/-- In the Einstein-de Sitter universe the Hubble parameter at the time `t` after the Big Bang is
  `H = 2 / (3 t)`. -/
lemma hubbleConstant_einsteinDeSitter (hs : 0 < s.val) {t : Time} (ht : 0 < t.val) :
    hubbleConstant (einsteinDeSitter s hs).a t = 2 / (3 * t.val) :=
  (hubbleConstant_powerLaw hs (2 / 3) ht).trans (div_div 2 3 t.val)

/-- In the Einstein-de Sitter universe the Hubble constant is `H₀ = 2 / (3 t₀)`, where `t₀` is the
  present time after the Big Bang. -/
lemma presentHubbleParameter_einsteinDeSitter (t₀ : PresentTime (einsteinDeSitter s hs)) :
    presentHubbleParameter _ t₀ = 2 / (3 * (t₀ : Time).val) :=
  hubbleConstant_einsteinDeSitter hs t₀.mem

/-- The Einstein-de Sitter universe has expanded at every time up to the present. -/
lemma isExpandingUntil_einsteinDeSitter (t₀ : PresentTime (einsteinDeSitter s hs)) :
    (einsteinDeSitter s hs).IsExpandingUntil t₀ := fun t ht _ => by
  have ht' : 0 < t.val := ht
  rw [deriv_scaleFactor_eq_mul_hubbleConstant _ ht, hubbleConstant_einsteinDeSitter hs ht']
  exact mul_pos ((einsteinDeSitter s hs).a_pos t ht) (by positivity)

/-!

## B. The redshift and the time of emission

-/

variable {t₀ : PresentTime (einsteinDeSitter s hs)}

/-- In the Einstein-de Sitter universe, light emitted at the time `t` after the Big Bang and
  observed at the present time `t₀` has redshift `z` with `1 + z = (t₀ / t)^(2/3)`. -/
lemma one_add_redshift_einsteinDeSitter {t : Time} (ht : 0 < t.val) :
    1 + (einsteinDeSitter s hs).redshift t₀ t = ((t₀ : Time).val / t.val) ^ (2 / 3 : ℝ) := by
  have ht₀ : 0 < (t₀ : Time).val := t₀.mem
  simp only [one_add_redshift, einsteinDeSitter_a, einsteinDeSitterScaleFactor]
  rw [← Real.div_rpow (div_pos ht₀ hs).le (div_pos ht hs).le, div_div_div_cancel_right₀ hs.ne']

/-- In the Einstein-de Sitter universe, light observed at the present time `t₀` with redshift
  `z ≥ 0` was emitted at the time `t₀ (1 + z)^(-3/2)` after the Big Bang. -/
lemma timeOfRedshift_einsteinDeSitter {z : ℝ} (hz : 0 ≤ z) :
    (einsteinDeSitter s hs).timeOfRedshift t₀ z = ⟨(t₀ : Time).val * (1 + z) ^ (-(3 / 2) : ℝ)⟩ := by
  have ht₀ : 0 < (t₀ : Time).val := t₀.mem
  have hz₁ : 0 < 1 + z := by linarith
  have ht : 0 < (t₀ : Time).val * (1 + z) ^ (-(3 / 2) : ℝ) :=
    mul_pos ht₀ (Real.rpow_pos_of_pos hz₁ _)
  have htt₀ : (⟨(t₀ : Time).val * (1 + z) ^ (-(3 / 2) : ℝ)⟩ : Time) ≤ t₀ :=
    (Time.le_def _ _).mpr (mul_le_of_le_one_right ht₀.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)))
  have hredshift : (einsteinDeSitter s hs).redshift t₀
      ⟨(t₀ : Time).val * (1 + z) ^ (-(3 / 2) : ℝ)⟩ = z := by
    have h := one_add_redshift_einsteinDeSitter (t₀ := t₀) (t := ⟨_⟩) ht
    rw [div_mul_cancel_left₀ ht₀.ne', ← Real.rpow_neg_one, ← Real.rpow_mul hz₁.le,
      ← Real.rpow_mul hz₁.le] at h
    norm_num at h
    linarith
  have h := timeOfRedshift_redshift (isExpandingUntil_einsteinDeSitter t₀) ht htt₀
  rwa [hredshift] at h

/-!

## C. The comoving distance

-/

/-- In the Einstein-de Sitter universe, the Hubble parameter at redshift `z ≥ 0` is
  `H(z) = H₀ (1 + z)^(3/2)`, where `H₀` is the Hubble constant. -/
lemma hubbleParameterOfRedshift_einsteinDeSitter {z : ℝ} (hz : 0 ≤ z) :
    (einsteinDeSitter s hs).hubbleParameterOfRedshift t₀ z
      = presentHubbleParameter _ t₀ * (1 + z) ^ (3 / 2 : ℝ) := by
  have ht₀ : 0 < (t₀ : Time).val := t₀.mem
  have hz₁ : 0 < 1 + z := by linarith
  have hpos : 0 < (1 + z) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hz₁ _
  rw [hubbleParameterOfRedshift, timeOfRedshift_einsteinDeSitter hz,
    hubbleConstant_einsteinDeSitter hs (mul_pos ht₀ (Real.rpow_pos_of_pos hz₁ _)),
    presentHubbleParameter_einsteinDeSitter, Real.rpow_neg hz₁.le]
  field_simp

/-- In the Einstein-de Sitter universe, the comoving distance to a source of redshift `z ≥ 0` is
  `d_C = (2 c / H₀) (1 - 1 / √(1 + z))`, where `c` is the speed of light and `H₀` is the Hubble
  constant. -/
lemma comovingDistanceOfRedshift_einsteinDeSitter (c : SpeedOfLight) {z : ℝ} (hz : 0 ≤ z) :
    (einsteinDeSitter s hs).comovingDistanceOfRedshift c t₀ z
      = 2 * c / presentHubbleParameter _ t₀ * (1 - 1 / √(1 + z)) := by
  have hz₁ : 0 < 1 + z := by linarith
  have hcongr : EqOn (fun z' => 1 / (einsteinDeSitter s hs).hubbleParameterOfRedshift t₀ z')
      (fun z' => 1 / presentHubbleParameter _ t₀ * (1 + z') ^ (-(3 / 2) : ℝ)) (uIcc 0 z) := by
    intro z' hz'
    rw [uIcc_of_le hz] at hz'
    have hz'₁ : 0 < 1 + z' := by linarith [hz'.1]
    simp only
    rw [hubbleParameterOfRedshift_einsteinDeSitter hz'.1, Real.rpow_neg hz'₁.le]
    field_simp
  have hnot : (0 : ℝ) ∉ uIcc (1 + 0) (1 + z) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h => by linarith [h.1]
  rw [comovingDistanceOfRedshift, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (-(3 / 2) : ℝ)),
    integral_rpow (Or.inr ⟨by norm_num, hnot⟩), Real.sqrt_eq_rpow,
    one_div ((1 + z) ^ (1 / 2 : ℝ)), ← Real.rpow_neg hz₁.le]
  norm_num
  ring

end Cosmology.FLRW
