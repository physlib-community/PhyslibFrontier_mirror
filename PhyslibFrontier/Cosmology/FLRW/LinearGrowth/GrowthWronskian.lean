/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.FLRW.LinearGrowth.Basic
/-!

# Wronskians of linear growth solutions

## i. Overview

The Hubble drag damps all Wronskians at the same fractional rate. Dividing two of them
therefore gives a conserved amplitude.

## ii. Key results

- `FLRW.LinearGrowth.hasDerivAt_growthWronskian` : evolution under Hubble drag.
- `FLRW.LinearGrowth.growthWronskian_ratio_eq` : conservation of Wronskian ratios.

## iii. Table of contents

- A. Evolution of the growth Wronskian

## iv. References

* D. Tong, Cosmology, [section 3.1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S3.html#SS1),
  growth of matter perturbations. [ref: tong_cosmology_structure]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation Real

/-!

## A. Evolution of the growth Wronskian

-/

/-- The Wronskian measures the linear independence of two matter density perturbation modes. -/
noncomputable def growthWronskian (δ ε : Time → ℝ) (t : Time) : ℝ :=
  δ t * ∂ₜ ε t - ∂ₜ δ t * ε t

variable {U : FLRW} {M : CosmicFluid} {G : ℝ} {δ ε : Time → ℝ}
variable {s t : Time}

lemma growthWronskian_apply (δ ε : Time → ℝ) (t : Time) :
    growthWronskian δ ε t = δ t * ∂ₜ ε t - ∂ₜ δ t * ε t := rfl

/-- The Wronskian of two density modes decays at twice the Hubble rate during expansion. -/
lemma LinearGrowth.hasDerivAt_growthWronskian (hδ : U.LinearGrowth M G δ)
    (hε : U.LinearGrowth M G ε) (ht : t ∈ U.I) :
    HasDerivAt (fun x => growthWronskian δ ε ⟨x⟩)
      (-2 * hubbleConstant U.a t * growthWronskian δ ε t) t.val := by
  have hd := hasDerivAt_mk_of_differentiableAt (hδ.differentiableAt t ht)
  have he := hasDerivAt_mk_of_differentiableAt (hε.differentiableAt t ht)
  have hd' := hasDerivAt_mk_of_differentiableAt (hδ.differentiableAt_deriv t ht)
  have he' := hasDerivAt_mk_of_differentiableAt (hε.differentiableAt_deriv t ht)
  refine ((hd.mul he').sub (hd'.mul he)).congr_deriv ?_
  simp only [growthWronskian_apply]
  linear_combination δ t * hε.equation t ht - ε t * hδ.equation t ht

/-- The ratio of two Wronskians formed from solutions of the same linear growth equation
is constant at all positive cosmic times. -/
lemma LinearGrowth.growthWronskian_ratio_eq {f g : Time → ℝ}
    (hδ : U.LinearGrowth M G δ) (hε : U.LinearGrowth M G ε)
    (hf : U.LinearGrowth M G f) (hg : U.LinearGrowth M G g)
    (hI : ∀ u : Time, 0 < u.val → u ∈ U.I)
    (hne : ∀ u : Time, 0 < u.val → growthWronskian f g u ≠ 0)
    (hs : 0 < s.val) (ht : 0 < t.val) :
    growthWronskian δ ε t / growthWronskian f g t =
      growthWronskian δ ε s / growthWronskian f g s := by
  let R := fun x : ℝ => growthWronskian δ ε ⟨x⟩ / growthWronskian f g ⟨x⟩
  have hR (x : ℝ) (hx : 0 < x) : HasDerivAt R 0 x := by
    have hu := hI ⟨x⟩ hx
    refine ((hδ.hasDerivAt_growthWronskian hε hu).div
      (hf.hasDerivAt_growthWronskian hg hu) (hne ⟨x⟩ hx)).congr_deriv ?_
    ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (f := R) (fun x hx => (hR x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hR x hx).deriv) ht hs

end Cosmology.FLRW
