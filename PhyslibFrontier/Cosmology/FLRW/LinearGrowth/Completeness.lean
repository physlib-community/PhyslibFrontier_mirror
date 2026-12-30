/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.LinearGrowth.GrowthWronskian
public import PhyslibFrontier.Cosmology.FLRW.LinearGrowth.PowerMode
/-!

# Completeness of the Einstein-de Sitter growth modes

## i. Overview

Every linear density perturbation in a flat dust universe is a unique mixture of the
growing and decaying modes at positive cosmic times.

## ii. Key results

- `FLRW.growthWronskian_ne_zero` : independence of the two modes.
- `FLRW.LinearGrowth.eq_superposition` : the initial data determine every solution.

## iii. Table of contents

- A. Independence and completeness

## iv. References

* D. Tong, Cosmology, [section 3.1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S3.html#SS1),
  growth of matter perturbations. [ref: tong_cosmology_structure]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation Real

/-!

## A. Independence and completeness

-/

variable {G : ℝ} {δ : Time → ℝ} {s t : Time} {c : SpeedOfLight}

/-- The Einstein-de Sitter growth modes are independent at every positive time. -/
lemma growthWronskian_ne_zero (hs : 0 < s.val) (ht : 0 < t.val) :
    growthWronskian (powerMode s (2 / 3)) (powerMode s (-1)) t ≠ 0 := by
  rw [growthWronskian_apply, deriv_powerMode hs _ ht, deriv_powerMode hs _ ht]
  have ha := powerMode_pos hs (2 / 3) ht
  have hb := powerMode_pos hs (-1) ht
  exact (sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg ha
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) ht) hb))
    (by positivity))).ne

/-- The initial density contrast and growth rate fix both Einstein-de Sitter mode amplitudes. -/
lemma LinearGrowth.eq_superposition (hs : 0 < s.val) (hG : 0 < G)
    (hδ : (einsteinDeSitter s hs).LinearGrowth (CosmicFluid.powerLaw (2 / 3) 0 G c) G δ)
    (ht : 0 < t.val) :
    δ t = powerMode s (2 / 3) t * (3 / 5 * (δ s + s.val * ∂ₜ δ s)) +
      powerMode s (-1) t * ((2 * δ s - 3 * s.val * ∂ₜ δ s) / 5) := by
  let f := powerMode s (2 / 3)
  let g := powerMode s (-1)
  have hf := (linearGrowth_powerMode_iff hs c hG (2 / 3)).mpr (Or.inl rfl)
  have hg := (linearGrowth_powerMode_iff hs c hG (-1)).mpr (Or.inr rfl)
  have hne : ∀ u : Time, 0 < u.val → growthWronskian f g u ≠ 0 :=
    fun _ hu => growthWronskian_ne_zero hs hu
  have ha := hδ.growthWronskian_ratio_eq hg hf hg (fun _ hu => hu) hne hs ht
  have hb := hf.growthWronskian_ratio_eq hδ hf hg (fun _ hu => hu) hne hs ht
  calc
    δ t = f t * (growthWronskian δ g t / growthWronskian f g t) +
        g t * (growthWronskian f δ t / growthWronskian f g t) := by
      field_simp [hne t ht]
      simp only [growthWronskian_apply]
      ring
    _ = _ := by
      dsimp only [f, g]
      rw [ha, hb]
      simp only [growthWronskian_apply, deriv_powerMode hs _ hs, powerMode_self hs]
      field_simp
      ring

end Cosmology.FLRW
