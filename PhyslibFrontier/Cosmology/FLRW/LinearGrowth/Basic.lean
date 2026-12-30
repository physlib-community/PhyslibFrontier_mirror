/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Solutions
/-!

# Linear growth of matter perturbations

## i. Overview

The density contrast is the fractional departure from the mean matter density.
In the linear pressureless approximation gravity amplifies overdensities while expansion
slows their growth. We take the growth equation as the starting point and use the density
of the clustering matter component, not necessarily the total density driving expansion.

## ii. Key results

- `FLRW.LinearGrowth` : the linear growth equation on the FLRW time interval.
- `FLRW.LinearGrowth.superposition` : growth solutions obey superposition.

## iii. Table of contents

- A. Linear growth and superposition

## iv. References

* D. Tong, Cosmology, [section 3.1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S3.html#SS1),
  growth of matter perturbations. [ref: tong_cosmology_structure]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation Real

/-!

## A. Linear growth and superposition

-/

/-- A twice differentiable density contrast `δ` obeys the pressureless linear growth equation
for the matter fluid `M` with Newton constant `G` throughout the universe's time interval. -/
structure LinearGrowth (U : FLRW) (M : CosmicFluid) (G : ℝ) (δ : Time → ℝ) : Prop where
  /-- The density contrast has a growth rate. -/
  differentiableAt : ∀ t ∈ U.I, DifferentiableAt ℝ δ t
  /-- The time derivative of the matter density contrast is differentiable. -/
  differentiableAt_deriv : ∀ t ∈ U.I, DifferentiableAt ℝ (∂ₜ δ) t
  /-- Self-gravity sources growth against Hubble drag. -/
  equation : ∀ t ∈ U.I, ∂ₜ (∂ₜ δ) t + 2 * hubbleConstant U.a t * ∂ₜ δ t =
    4 * π * G * M.ρ t * δ t

variable {U : FLRW} {M : CosmicFluid} {G : ℝ} {δ ε : Time → ℝ}

/-- Linear growth solutions on the same background obey the superposition principle. -/
lemma LinearGrowth.superposition (hδ : U.LinearGrowth M G δ) (hε : U.LinearGrowth M G ε)
    (A B : ℝ) : U.LinearGrowth M G (fun t => δ t * A + ε t * B) := by
  have h (t : Time) (ht : t ∈ U.I) :
      ∂ₜ (fun s => δ s * A + ε s * B) =ᶠ[nhds t] fun s => ∂ₜ δ s * A + ∂ₜ ε s * B := by
    filter_upwards [U.isOpen_I.mem_nhds ht] with s hs
    have hd := hδ.differentiableAt s hs
    have he := hε.differentiableAt s hs
    rw [Time.deriv_add _ _ (hd.mul_const A) (he.mul_const B),
      Time.deriv_mul_const _ _ hd, Time.deriv_mul_const _ _ he]
  refine ⟨fun t ht => ((hδ.differentiableAt t ht).mul_const A).add
    ((hε.differentiableAt t ht).mul_const B), ?_, ?_⟩
  · intro t ht
    exact (((hδ.differentiableAt_deriv t ht).mul_const A).add
      ((hε.differentiableAt_deriv t ht).mul_const B)).congr_of_eventuallyEq (h t ht)
  · intro t ht
    have hd := hδ.differentiableAt_deriv t ht
    have he := hε.differentiableAt_deriv t ht
    rw [Time.deriv_eq, (h t ht).fderiv_eq, ← Time.deriv_eq, (h t ht).eq_of_nhds,
      Time.deriv_add _ _ (hd.mul_const A) (he.mul_const B),
      Time.deriv_mul_const _ _ hd, Time.deriv_mul_const _ _ he]
    linear_combination A * hδ.equation t ht + B * hε.equation t ht

end Cosmology.FLRW
