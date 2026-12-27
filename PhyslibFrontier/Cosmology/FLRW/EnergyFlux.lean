/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.Distances
/-!

# The energy flux received from a source

## i. Overview

A source of luminosity `L` radiates equally in all directions. It emits its light at the time `t`,
and the light is observed at the present time `t₀`. The energy flux `F` is the power received per
unit area. In an expanding universe it is lowered in three ways.

- The power is spread over a sphere of area `4π (a(t₀) r(χ))²`. Here `a` is the scale factor, `χ`
  the distance in comoving coordinates travelled by the light and `r` Physlib's
  `FLRW.transverseComovingDistance`.
- Each photon arrives with its energy multiplied by `a(t) / a(t₀)`.
- Photons arrive at a rate that is their rate of emission multiplied by `a(t) / a(t₀)`.

Since `a(t) / a(t₀) = 1 / (1 + z)`, with `z` the redshift, this gives
`F = L / ((1 + z)² 4π (a(t₀) r(χ))²)`. The definition takes these three effects as given. It does
not derive them from the propagation of light.

## ii. Key results

- `FLRW.energyFlux` : the received energy flux.
- `FLRW.energyFlux_eq_div_one_add_redshift_sq` : the flux in terms of the redshift.
- `FLRW.sqrt_div_energyFlux_eq_one_add_redshift_sq_mul_a_mul_transverseComovingDistance` :
  `√(L / (4π F)) = (1 + z)² a(t) r(χ)`, the Etherington relation between flux and angular size.

## iii. Table of contents

- A. The received energy flux

## iv. References

* D. W. Hogg, Distance measures in cosmology, section 7, the text around equations (20) and (21)
  (the flux of a distant source and the factors of `1 + z` from the photon energies and arrival
  rate), https://ar5iv.labs.arxiv.org/html/astro-ph/9905116#S7. [ref: Hogg1999]

-/

@[expose] public section

namespace Cosmology.FLRW

open Time

variable {U : FLRW}

/-!

## A. The received energy flux

-/

variable (U) in
/-- The energy flux received at the present time `t₀` from a source of luminosity `L` whose light
  was emitted at the time `t`. The power `L` is lowered by a factor `a(t) / a(t₀)` for the photon
  energies and again for their arrival rate, where `a` is the scale factor. It is spread over a
  sphere of area `4π (a(t₀) r(χ))²`, where `χ` is the distance in comoving coordinates travelled by
  the light and `r` accounts for the curvature of space. -/
noncomputable def energyFlux (c : SpeedOfLight) (t₀ : PresentTime U) (L : ℝ) (t : Time) : ℝ :=
  L * (U.a t / U.a t₀) ^ 2
    / (4 * Real.pi * (U.a t₀ * U.transverseComovingDistance (U.comovingDistance c t t₀)) ^ 2)

/-- The received flux is `L / (1 + z)²` spread over the sphere of radius `a(t₀) r(χ)`. Here `L` is
  the luminosity of the source and `z` its redshift. The scale factor today is `a(t₀)`, `χ` is the
  distance in comoving coordinates travelled by the light and `r` accounts for the curvature of
  space. -/
lemma energyFlux_eq_div_one_add_redshift_sq (c : SpeedOfLight) (t₀ : PresentTime U) (L : ℝ)
    (t : Time) :
    U.energyFlux c t₀ L t = L / (1 + U.redshift t₀ t) ^ 2
      / (4 * Real.pi
        * (U.a t₀ * U.transverseComovingDistance (U.comovingDistance c t t₀)) ^ 2) := by
  rw [energyFlux, one_add_redshift, div_eq_mul_inv L, ← inv_pow, inv_div]

/-- The distance `√(L / (4π F))` found from the flux `F` of a source of luminosity `L` is
  `(1 + z)²` times the distance `a(t) r(χ)` found from the angle that the source spans. This is the
  Etherington relation between flux and angular size. Here `a(t)` is the scale factor when the
  light was emitted, `z` is the redshift, `χ` is the distance in comoving coordinates travelled by
  the light and `r` accounts for the curvature of space. The condition `0 ≤ r(χ)` can only fail in
  a closed universe, where the light has travelled more than half way round space. -/
lemma sqrt_div_energyFlux_eq_one_add_redshift_sq_mul_a_mul_transverseComovingDistance
    (c : SpeedOfLight) (t₀ : PresentTime U) {t : Time} (ht : t ∈ U.I) {L : ℝ} (hL : 0 < L)
    (hr : 0 ≤ U.transverseComovingDistance (U.comovingDistance c t t₀)) :
    √(L / (4 * Real.pi * U.energyFlux c t₀ L t))
      = (1 + U.redshift t₀ t) ^ 2
        * (U.a t * U.transverseComovingDistance (U.comovingDistance c t t₀)) := by
  have hflux : L / (4 * Real.pi * U.energyFlux c t₀ L t)
      = ((1 + U.redshift t₀ t) ^ 2
        * (U.a t * U.transverseComovingDistance (U.comovingDistance c t t₀))) ^ 2 := by
    have ha := U.a_ne_zero ht
    have ha₀ := U.a_ne_zero t₀.mem
    rw [energyFlux_eq_div_one_add_redshift_sq, one_add_redshift]
    field_simp
  rw [hflux, Real.sqrt_sq (mul_nonneg (sq_nonneg _) (mul_nonneg (U.a_pos t ht).le hr))]

end Cosmology.FLRW
