# Distance measures in FLRW cosmology: scratchpad

## Conventions

- Everything is for a Physlib model `U : FLRW` observed at a present time `t₀ : PresentTime U`, in
  namespace `Cosmology.FLRW`, files in `PhyslibFrontier/Cosmology/FLRW/`. Functions of the redshift
  end in `OfRedshift`, because Physlib already has `FLRW.comovingDistance` (function of two times)
  and `FLRW.transverseComovingDistance` (function of `χ`).
- The scale factor is not normalised to `a(t₀) = 1`. Physlib's `χ = c ∫ dt / a` is a coordinate
  distance, so the direction's distance is `d_C = a(t₀) χ`.
- The expansion hypothesis is `hexp : U.IsExpandingUntil t₀`. It is only about the past, so closed
  universes are included as long as they are observed before the turnaround.
- Redshifts are those of the past, `z ≥ 0`, and small-`z` limits are one-sided (`𝓝[≥] 0`).

## Done

The direction is followed. Its status is `finished`.

- `Redshift.lean`, `TimeOfRedshift.lean`, `HubbleParameterOfRedshift.lean`: the time of emission and
  `H(z)` as functions of redshift.
- `TransverseComovingDistance.lean`, `CurvatureDensityParameter.lean`: lemmas on Physlib's
  definitions of those names, used by `d_M`.
- `ComovingDistanceOfRedshift.lean`: `d_C = c ∫₀^z dz' / H(z')`, `d_C = a(t₀) χ`, and leading order.
- `PresentHubbleParameter.lean`: `sub_isLittleO_of_hasDerivWithinAt_zero` gives leading order for
  every distance measure.
- `TransverseComovingDistanceOfRedshift.lean`: `d_M`, its form for each sign of the curvature, and
  leading order.
- `AngularDiameterDistanceOfRedshift.lean`: `d_A`, `d_A = a(t) S(χ)` at emission, and leading order.
- `EnergyFlux.lean`: the received flux of a source of luminosity `L`, and the Etherington relation
  between flux and angular size.
- `LuminosityDistanceOfRedshift.lean`: `d_L`, `d_L = √(L / (4π F))`, the Etherington relation, and
  leading order.
- `SpecificCases/EinsteinDeSitter.lean`: closed forms of `H(z)` and `d_C`.
