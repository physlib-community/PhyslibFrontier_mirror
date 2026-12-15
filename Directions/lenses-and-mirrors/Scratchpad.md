# Lenses and mirrors: scratchpad

## Done

- `PhyslibFrontier/Electromagnetism/Vacuum/PlaneMirror.lean`: structure `PlaneMirror d`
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

## Not done yet (suggested next steps)

- Uniqueness: show that any reflected plane wave meeting the boundary condition for all times
  must travel in `reflectDirection s` with field `reflectedElectricFunction`. This would derive
  the law of reflection from the boundary condition.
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
  lemmas in the mirror file; inline them, or state them once for `Direction` in a Space file.
