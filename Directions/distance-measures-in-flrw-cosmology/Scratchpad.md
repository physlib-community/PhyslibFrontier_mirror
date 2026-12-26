# Distance measures in FLRW cosmology: scratchpad

## Conventions

- Everything is for a Physlib model `U : FLRW` observed at a present time `t₀ : PresentTime U`, in
  namespace `Cosmology.FLRW`, files in `PhyslibFrontier/Cosmology/FLRW/`. Functions of the redshift
  end in `OfRedshift`, because Physlib already has `FLRW.comovingDistance` (function of two times)
  and `FLRW.transverseComovingDistance` (function of `χ`).
- The scale factor is not normalised to `a(t₀) = 1`. Physlib's `χ = c ∫ dt / a` is a coordinate
  distance, so the direction's distance is `d_C = a(t₀) χ`.
- The expansion hypothesis is `hexp : U.IsExpandingUntil t₀`, which unfolds to
  `∀ t ∈ U.I, t ≤ t₀ → 0 < ∂ₜ U.a t`. It is only about the past, so closed universes are included
  as long as they are observed before the turnaround. For `K ≤ 0`, Physlib's
  `FriedmannSolution.deriv_scaleFactor_pos` gives `0 < ∂ₜ U.a t`.
- Physlib's `Time` has a `PartialOrder` but no `LinearOrder`. Mathlib lemmas that need a linear
  order, such as `StrictAntiOn.injOn`, have to be applied along the time coordinate in `ℝ`.
- Redshifts are those of the past, `z ≥ 0`. The results hold on `Icc 0 (U.redshift t₀ t)` for a past
  time `t`, and small-`z` limits are one-sided (`𝓝[≥] 0`).

## Done

- `Basic.lean`: `exists_lt_mem_I` gives a time of the model before the present, needed for small-`z`
  limits.
- `IsExpandingUntil.lean`: the predicate `FLRW.IsExpandingUntil`, and `H > 0` in the past.
- `Redshift.lean`: lemmas on Physlib's `redshift`. It decreases strictly with the time of emission
  (`strictAntiOn_redshift`), it is positive in the past (`redshift_pos`), and
  `image_redshift_Icc` gives the redshifts since a past time.
- `TimeOfRedshift.lean`: `timeOfRedshift t₀ z`, the inverse of the redshift, continuous.
- `HubbleParameterOfRedshift.lean`: `H(z)`, with `H(0) = H₀`, positivity and continuity.
  `one_div_hubbleParameterOfRedshift_mul` is the integrand identity that turns `∫ dz / H(z)` into
  `a(t₀) ∫ dt / a`.
- `ComovingDistanceOfRedshift.lean`: `d_C = c ∫₀^z dz' / H(z')`, `d_C = a(t₀) χ`, derivative
  `c / H(z)`, and `d_C = c z / H₀ + o(z)`.
- `SpecificCases/EinsteinDeSitter.lean` (beside Physlib's file of the same name): in
  `einsteinDeSitter s hs`, `H(t) = 2 / (3 t)`, `H₀ = 2 / (3 t₀)`, the model expands
  (`isExpandingUntil_einsteinDeSitter`), `1 + z = (t₀ / t)^(2/3)`, the time of emission
  `t₀ (1 + z)^(-3/2)`, `H(z) = H₀ (1 + z)^(3/2)`, and the closed form
  `d_C = (2 c / H₀) (1 - 1 / √(1 + z))` (`comovingDistanceOfRedshift_einsteinDeSitter`), the
  direction's natural target. `intervalIntegral.integral_comp_add_left` and `integral_rpow` do the
  integral. Later closed forms there (`d_M = d_C` since it is flat, `d_A`, `d_L`) can reuse it.

## Next steps

1. Transverse comoving distance `d_M(z) = a(t₀) S(d_C / a(t₀))`, with `S = U.geometry.S` through
   Physlib's `transverseComovingDistance`. Closed forms for each sign of the curvature, from
   Physlib's `transverseComovingDistance_of_curvature_*`, also written with
   `Ω_K` (`curvatureDensityParameter`) as in Hogg's equation (16). Leading order `c z / H₀`, using
   that `S` has derivative `1` at `0`.
2. Angular diameter distance `d_A = d_M / (1 + z)`, equal to `a(t) S(χ)` at the time of emission
   (physical size over angle), and luminosity distance `d_L = (1 + z) d_M`. Leading order `c z / H₀`
   for both, and the Etherington relation `d_L = (1 + z)² d_A`.
3. `H(z) = H₀ E(1 / (1 + z))` for a solution of the Friedmann equations, from Physlib's
   `FriedmannSolution.hubbleConstant_eq_reducedHubble` and `reducedHubble_one_div_one_add`. This
   gives Hogg's form `d_C = (c / H₀) ∫₀^z dz' / E(z')`.
