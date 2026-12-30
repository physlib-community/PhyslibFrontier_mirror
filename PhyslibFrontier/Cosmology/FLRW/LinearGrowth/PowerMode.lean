/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.SpecificCases.EinsteinDeSitter
public import PhyslibFrontier.Cosmology.FLRW.LinearGrowth.Basic
public import PhyslibFrontier.Cosmology.FLRW.SpecificCases.PowerLaw
/-!

# Power law modes of matter perturbations

## i. Overview

In the flat dust universe we normalize both modes to unity at the reference epoch.
The growing mode follows the scale factor and the decaying mode varies inversely with
cosmic time. Only positive times enter the solution, not the Big Bang itself.

## ii. Key results

- `FLRW.linearGrowth_powerMode_iff` : the two power law exponents in a flat dust universe.
- `FLRW.linearGrowth_superposition` : arbitrary mixtures of the two modes solve the equation.

## iii. Table of contents

- A. Power law modes in the Einstein-de Sitter universe
- B. The two modes and the scale factor

## iv. References

* D. Tong, Cosmology, [section 3.1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S3.html#SS1),
  growth of matter perturbations. [ref: tong_cosmology_structure]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation Real

/-!

## A. Power law modes in the Einstein-de Sitter universe

-/

variable {G : ℝ} {s t : Time}

/-- A trial density mode with time exponent `n`, normalized at the epoch `s`. -/
noncomputable def powerMode (s : Time) (n : ℝ) : Time → ℝ := fun t => (t.val / s.val) ^ n

lemma powerMode_eq_powerLaw_a (hs : 0 < s.val) (n : ℝ) :
    powerMode s n = (powerLaw s hs n).a := rfl

lemma powerMode_eq_rpow (hs : 0 < s.val) (n : ℝ) :
    powerMode s n = fun t => (t.val / s.val) ^ n := by
  rw [powerMode_eq_powerLaw_a hs]
  rfl

lemma powerMode_pos (hs : 0 < s.val) (n : ℝ) (ht : 0 < t.val) : 0 < powerMode s n t :=
  Real.rpow_pos_of_pos (div_pos ht hs) n

lemma powerMode_self (hs : 0 < s.val) (n : ℝ) : powerMode s n s = 1 := by
  simp [powerMode_eq_rpow hs, div_self hs.ne']

/-- The fractional growth rate of a power mode is its exponent divided by cosmic time. -/
lemma deriv_powerMode (hs : 0 < s.val) (n : ℝ) (ht : 0 < t.val) :
    ∂ₜ (powerMode s n) t = n / t.val * powerMode s n t := by
  rw [powerMode_eq_rpow hs]
  simp only [deriv_powerLaw hs.ne' n ht.ne', Real.rpow_sub_one (div_pos ht hs).ne']
  field_simp

lemma deriv_deriv_powerMode (hs : 0 < s.val) (n : ℝ) (ht : 0 < t.val) :
    ∂ₜ (∂ₜ (powerMode s n)) t = n * (n - 1) / t.val ^ 2 * powerMode s n t := by
  rw [powerMode_eq_rpow hs]
  simp only [deriv_deriv_powerLaw hs.ne' n ht, Real.rpow_sub_one (div_pos ht hs).ne']
  field_simp

/-- A density contrast that is a power of cosmic time solves the flat dust growth equation
exactly for exponents `2/3` and `-1`. -/
lemma linearGrowth_powerMode_iff (hs : 0 < s.val) (c : SpeedOfLight) (hG : 0 < G) (n : ℝ) :
    (einsteinDeSitter s hs).LinearGrowth (CosmicFluid.powerLaw (2 / 3) 0 G c) G
      (powerMode s n) ↔ n = 2 / 3 ∨ n = -1 := by
  have eq (t : Time) (ht : 0 < t.val) :
      ∂ₜ (∂ₜ (powerMode s n)) t + 2 * hubbleConstant (einsteinDeSitter s hs).a t *
        ∂ₜ (powerMode s n) t =
        4 * π * G * (CosmicFluid.powerLaw (2 / 3) 0 G c).ρ t * powerMode s n t ↔
      n = 2 / 3 ∨ n = -1 := by
    rw [deriv_deriv_powerMode hs n ht, deriv_powerMode hs n ht,
      CosmicFluid.four_pi_mul_mul_ρ_powerLaw c hG.ne',
      show hubbleConstant (einsteinDeSitter s hs).a t = 2 / 3 / t.val from
        hubbleConstant_powerLaw hs (2 / 3) ht,
      ← sub_eq_zero]
    have factor : n * (n - 1) / t.val ^ 2 * powerMode s n t +
        2 * (2 / 3 / t.val) * (n / t.val * powerMode s n t) -
        3 * (2 / 3) ^ 2 / (2 * t.val ^ 2) * powerMode s n t =
        (n - 2 / 3) * (n - -1) * powerMode s n t / t.val ^ 2 := by
        field_simp
        ring
    rw [factor]
    simp [div_eq_zero_iff, ht.ne', (powerMode_pos hs n ht).ne', sub_eq_zero,
      ← eq_neg_iff_add_eq_zero]
  exact ⟨fun h => (eq s hs).mp (h.equation s hs), fun h =>
    ⟨fun t ht => (powerLaw s hs n).differentiableOn_a.differentiableAt
      ((powerLaw s hs n).isOpen_I.mem_nhds ht),
     fun t ht => (powerLaw s hs n).differentiableOn_deriv_a.differentiableAt
      ((powerLaw s hs n).isOpen_I.mem_nhds ht), fun t ht => (eq t ht).mpr h⟩⟩

/-!

## B. The two modes and the scale factor

-/

/-- In the Einstein-de Sitter universe the growing mode tracks the scale factor. -/
lemma powerMode_growing_eq_a (hs : 0 < s.val) :
    powerMode s (2 / 3) = (einsteinDeSitter s hs).a :=
  powerMode_eq_powerLaw_a hs _

/-- In the Einstein-de Sitter universe the decaying mode falls as the scale factor
raised to `-3/2`. -/
lemma powerMode_decaying_eq_a_rpow (hs : 0 < s.val) (ht : 0 < t.val) :
    powerMode s (-1) t = (einsteinDeSitter s hs).a t ^ (-3 / 2 : ℝ) := by
  rw [← powerMode_growing_eq_a hs]
  simp only [powerMode_eq_rpow hs, ← Real.rpow_mul (div_pos ht hs).le]
  norm_num

/-- The Einstein-de Sitter growth modes can be excited with arbitrary amplitudes. -/
lemma linearGrowth_superposition (hs : 0 < s.val) (c : SpeedOfLight) (hG : 0 < G) (A B : ℝ) :
    (einsteinDeSitter s hs).LinearGrowth (CosmicFluid.powerLaw (2 / 3) 0 G c) G
      (fun t => powerMode s (2 / 3) t * A + powerMode s (-1) t * B) :=
  ((linearGrowth_powerMode_iff hs c hG _).mpr (Or.inl rfl)).superposition
    ((linearGrowth_powerMode_iff hs c hG _).mpr (Or.inr rfl)) A B

end Cosmology.FLRW
