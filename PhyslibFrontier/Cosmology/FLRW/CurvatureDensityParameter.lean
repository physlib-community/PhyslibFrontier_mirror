/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.DensityParameters
/-!

# The curvature density parameter and the curvature of space

## i. Overview

The curvature density parameter is `Ω_K = - K c² / (H² a²)`, where `K` is the curvature parameter
of space, `c` the speed of light, `H` the Hubble parameter and `a` the scale factor. This is
Physlib's `FLRW.curvatureDensityParameter`. Its sign is opposite to the sign of `K`.

The Hubble distance `c / H` divided by `√|Ω_K|` is the curvature radius `a / √|K|` of space. This
translates distance formulas written with `K` into formulas written with `Ω_K`.

## ii. Key results

- `FLRW.curvatureDensityParameter_pos_iff`, `FLRW.curvatureDensityParameter_neg_iff` : the sign of
  `Ω_K` is opposite to the sign of the curvature.
- `FLRW.div_hubbleConstant_div_sqrt_abs_curvatureDensityParameter_eq_a_div_sqrt_abs_curvature` :
  `(c / H) / √|Ω_K| = a / √|K|`.
- `FLRW.sqrt_abs_curvatureDensityParameter_mul_div_eq` : `√|Ω_K| d / (c / H) = √|K| d / a`.

## iii. Table of contents

- A. The curvature density parameter

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 5, equation (16) (the transverse comoving
  distance for each sign of the curvature, in terms of `Ω_K` and the Hubble distance),
  https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S5.E16. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time FriedmannEquation

/-!

## A. The curvature density parameter

-/

/-- At a time of expansion or contraction, the curvature density parameter `Ω_K` is positive exactly
  when space has negative curvature (the sinh branch of Hogg, eq. (16) [ref: Hogg1999]). -/
lemma curvatureDensityParameter_pos_iff (U : FLRW) (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    (hH : hubbleConstant U.a t ≠ 0) :
    0 < U.curvatureDensityParameter c t ↔ U.geometry.curvature < 0 := by
  have ha := U.a_ne_zero ht
  have hd : 0 < hubbleConstant U.a t ^ 2 * U.a t ^ 2 := by positivity
  rw [curvatureDensityParameter, div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_right (pow_pos c.val_pos 2), neg_pos]

/-- At a time of expansion or contraction, the curvature density parameter `Ω_K` is negative exactly
  when space has positive curvature (the sin branch of Hogg, eq. (16) [ref: Hogg1999]). -/
lemma curvatureDensityParameter_neg_iff (U : FLRW) (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I)
    (hH : hubbleConstant U.a t ≠ 0) :
    U.curvatureDensityParameter c t < 0 ↔ 0 < U.geometry.curvature := by
  have ha := U.a_ne_zero ht
  have hd : 0 < hubbleConstant U.a t ^ 2 * U.a t ^ 2 := by positivity
  rw [curvatureDensityParameter, div_lt_iff₀ hd, zero_mul, neg_mul, neg_lt_zero,
    mul_pos_iff_of_pos_right (pow_pos c.val_pos 2)]

/-- During expansion in nonflat space, the prefactor in Hogg's transverse comoving distance
  formula (eq. (16) [ref: Hogg1999]) equals the curvature radius.
  In flat space Lean gives zero rather than infinity for both the Hubble distance divided by
  the square root of the absolute curvature density parameter and the scale factor divided by
  the square root of the absolute curvature parameter. -/
lemma div_hubbleConstant_div_sqrt_abs_curvatureDensityParameter_eq_a_div_sqrt_abs_curvature
    (U : FLRW) (c : SpeedOfLight) {t : Time} (ht : t ∈ U.I) (hH : 0 < hubbleConstant U.a t) :
    c / hubbleConstant U.a t / √|U.curvatureDensityParameter c t|
      = U.a t / √|U.geometry.curvature| := by
  have ha := U.a_pos t ht
  have hc := c.val_pos
  have hsq : U.curvatureDensityParameter c t
      = -U.geometry.curvature * (c / (hubbleConstant U.a t * U.a t)) ^ 2 := by
    rw [curvatureDensityParameter]
    ring
  rw [hsq, abs_mul, abs_neg, abs_sq, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (by positivity), div_mul_eq_div_div_swap]
  congr 1
  field_simp

/-- During expansion, the argument of the sine or hyperbolic sine in Hogg's transverse
  comoving distance formula (eq. (16) [ref: Hogg1999]) is the line-of-sight comoving
  distance in units of the comoving curvature radius. -/
lemma sqrt_abs_curvatureDensityParameter_mul_div_eq (U : FLRW) (c : SpeedOfLight) {t : Time}
    (ht : t ∈ U.I) (hH : 0 < hubbleConstant U.a t) (d : ℝ) :
    √|U.curvatureDensityParameter c t| * (d / (c / hubbleConstant U.a t))
      = √|U.geometry.curvature| * (d / U.a t) := by
  rw [mul_div_left_comm, ← inv_div (c / hubbleConstant U.a t),
    U.div_hubbleConstant_div_sqrt_abs_curvatureDensityParameter_eq_a_div_sqrt_abs_curvature c ht hH,
    inv_div, mul_div_left_comm]

end Cosmology.FLRW
