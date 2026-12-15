# Lenses and mirrors: scratchpad

## Done

- `PhyslibFrontier/Electromagnetism/Vacuum/PlaneMirror/Basic.lean`: structure `PlaneMirror d`
  (a flat perfect conductor through the origin, given by its unit normal).
  - `reflect` is Mathlib's `reflection` in the plane of the mirror, a `Space d ≃ₗᵢ[ℝ] Space d`.
    `reflect_apply` gives the explicit formula.
  - `reflectDirection` is the reflected direction, and `law_of_reflection` is the law of
    reflection.
  - `reflectField` is the mirror image of a field vector. `reflectedElectricFunction` (minus
    the mirror image of the incident profile) and `reflectedPlaneWave` give the reflected wave.
  - `inner_planeWave_add_reflectedPlaneWave_eq_zero`: on the mirror, the total electric field
    has no component along the mirror (the perfect-conductor boundary condition).
    `inner_electricField_add_reflectedPlaneWave_eq_zero` gives the same for Physlib's
    `IsPlaneWave`.
  - `eq_or_eq_reflectDirection`: directions with the same components along the mirror are
    equal or mirror images.
- `PhyslibFrontier/Electromagnetism/Vacuum/PlaneMirror/SatisfiesBoundaryCondition.lean`: the
  perfect-conductor boundary condition as a property of an electric field. Use it for new
  results about the mirror.
  - `SatisfiesBoundaryCondition.eq_reflectDirection` derives the law of reflection from the
    boundary condition, for any outgoing plane wave with direction `s' ≠ s`. It needs the
    incident field along the mirror to be non-constant (a static field gives no phase
    matching). `eq_reflectDirection_of_isPlaneWave` is the version for two `IsPlaneWave`s.
  - `SatisfiesBoundaryCondition.eq_reflectedElectricFunction` derives the reflected field
    from the boundary condition, given that both waves are transverse.

## Not done yet (suggested next steps)

- Transversality is a hypothesis of `eq_reflectedElectricFunction`. Physlib's
  `IsPlaneWave.electricField_eq_propogator_cross_magneticFieldMatrix` gives it from Maxwell's
  equations only up to a constant field. Removing the constant (e.g. for harmonic waves) would
  give an `IsPlaneWave` version of the field result.
- Derive the boundary condition itself (tangential E vanishes at a perfect conductor) from
  Maxwell's equations; at present it is taken as the defining property of the mirror.
- The magnetic field of the reflected wave, and the normal component of B vanishing on the
  mirror.
- An `ElectromagneticPotential` for the reflected wave (e.g. a reflected `harmonicWaveX`) and
  a proof that it satisfies `IsExtrema` and `IsPlaneWave`.
- Mirrors not through the origin (an offset gives a phase shift), curved mirrors, focal points.
- Dielectric media (Physlib only has `FreeSpace`): refraction, Snell's law, Fresnel
  equations, then thin lenses / paraxial (ABCD) optics.
- Photonic systems: cavities (two mirrors), modes, lasers; single-photon experiments.

## Notes

- Field values are `EuclideanSpace ℝ (Fin d)`, while points and `Direction.unit` live in
  `Space d`. `Space.basis.repr` (a linear isometry) converts between them; `reflectField`
  uses it.
- Review asked not to keep short math facts (such as `⟪n, n⟫ = 1` for a `Direction`) as
  lemmas in the mirror file; inline them, or state them once for `Direction` in
  `PhyslibFrontier/SpaceAndTime/Space/Direction.lean` (which has `Direction.ext`).
