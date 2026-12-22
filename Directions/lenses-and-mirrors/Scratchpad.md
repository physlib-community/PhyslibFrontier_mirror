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
  - Section E, the magnetic field on the mirror, for any `ElectromagneticPotential` (not just
    plane waves) whose `electricField` meets the boundary condition:
    `time_deriv_magneticFluxThrough_eq_zero` (Faraday's law: the magnetic flux through a
    parallelogram with edges `v`, `w` along the mirror is constant in time on the mirror) and
    `magneticFluxThrough_eq_zero_of_eq_zero` (it is zero at all times if zero at one time).
  - `SatisfiesBoundaryCondition.inner_fderiv_eq_zero` (section A, next to the definition):
    the tangential derivative of the tangential E vanishes on the mirror. Review asked for
    general consequences of the boundary condition to sit next to its definition, not above
    their first use.
- `PhyslibFrontier/Electromagnetism/Kinematics/MagneticFluxThrough.lean`:
  `ElectromagneticPotential.magneticFluxThrough c A v w t x = ∑ i, ∑ j, v i * w j * B (j, i)`,
  the magnetic flux through the parallelogram with edges `v`, `w`.
  `magneticFluxThrough_eq_magneticField` proves it is `B · (v × w)` in 3d (Mathlib's
  `crossProduct`). `time_deriv_magneticFluxThrough` is Faraday's law for it (from Physlib's
  `time_deriv_magneticFieldMatrix`); a `@[fun_prop]` differentiability lemma in time too.
  Use the definition, not the raw sum, in new statements.
- `PlaneMirror/Basic.lean`, section B.1: `lorentzReflection`, the reflection in the mirror as
  an (improper) element of Physlib's `LorentzGroup` (time unchanged, spatial block the matrix
  of `reflect`). `lorentzReflection_smul` / `_inv_smul`: it sends the event `(t, x)` to
  `(t, reflect x)`. Also `reflect_apply_eq_sum`, `reflectField_apply_eq_sum` (components).
- `PhyslibFrontier/Electromagnetism/Vacuum/PlaneMirror/ImagePotential.lean`: the method of
  images. `imagePotential A = -(lorentzReflection • A)`.
  - `electricField_imagePotential`: `E' t x = -reflectField (E t (reflect x))`;
    `magneticFieldMatrix_imagePotential` likewise (both indices reflected, sign flipped).
  - `isExtrema_imagePotential_iff` (from Physlib's `isExtrema_lorentzGroup_apply_iff`) and
    `isExtrema_add_imagePotential`: original + image solves vacuum Maxwell.
  - `satisfiesBoundaryCondition_add_imagePotential`: the total E meets the boundary condition.
  - `electricField_imagePotential_eq_reflectedPlaneWave`, `isPlaneWave_imagePotential`: the
    image of an `IsPlaneWave` is a plane wave in `reflectDirection s` with E =
    `reflectedPlaneWave`. This derives the reflected wave (and its magnetic field) from
    Maxwell's equations, so the old next steps "B of the reflected wave" and "a potential for
    the reflected wave satisfying `IsExtrema` and `IsPlaneWave`" are done this way.
- `PlaneMirror/Basic.lean`, section F: `PlaneMirror.normalX : PlaneMirror d.succ`, the mirror
  at `x = 0` (normal `basis 0`), with `normalX_reflect_apply_zero/_succ` and
  `normalX_reflectField_apply_zero/_succ`. `ImagePotential.lean` has the general
  `electricField_add_imagePotential` (E of `A + imagePotential A`); review asked for such
  general facts to sit there, not in the example file.
- `PhyslibFrontier/Electromagnetism/Vacuum/PlaneMirror/StandingWave.lean`: worked example of
  normal incidence.
  `standingWaveX 𝓕 k E₀ φ = harmonicWaveX 𝓕 k E₀ φ + normalX.imagePotential (harmonicWaveX ..)`.
  - `standingWaveX_isExtrema`, `standingWaveX_satisfiesBoundaryCondition`.
  - `standingWaveX_electricField_zero` (no x-component) and `standingWaveX_electricField_succ`:
    `E_{i+1} = 2 E₀ i sin (k c t + φ i) sin (k x 0)`.
  - Nodes: `standingWaveX_electricField_eq_zero_of_mul_eq_int_mul_pi` (`k x 0 = m π` ⇒ E = 0 for all t),
    and `standingWaveX_electricField_eq_zero_iff` (converse for `E₀ ≠ 0`): the cavity mode
    condition `k L = m π` for a second mirror at distance `L`, stated as a property of the field.
  - Section E, magnetic field: `standingWaveX_magneticFieldMatrix_succ_succ` (= 0, normal B in
    3d) and `standingWaveX_magneticFieldMatrix_zero_succ`:
    `B (0, i+1) = -2 E₀ i / c cos (k c t + φ i) cos (k x 0)`;
    `standingWaveX_magneticFieldMatrix_zero_succ_of_mul_eq_int_mul_pi`: antinodes of B (factor
    `(-1) ^ m`) at the nodes of E, the mirror included.
- `ImagePotential.lean`, section B.1: `normalX_magneticFieldMatrix_imagePotential_zero_succ`
  (image entry `(0, i.succ)` = original at the mirror point) and `_succ_succ` (minus it).
- General Maxwell API (would belong in Physlib): `Dynamics/IsExtrema.lean` has
  `IsExtrema.add` (superposition) and `isExtrema_neg_iff`; `Kinematics/ElectricField.lean` has
  `electricField_add`; `Kinematics/MagneticField.lean` has `magneticFieldMatrix_add`.
- Review notes: an earlier name `magneticFieldInPlane` was rejected (physicists read
  "in-plane field" as the tangential part, but this is the normal part). Only call it the
  normal component of B in three dimensions; the lemmas hold for any `d`. The flux is not
  itself a "component", so docstrings say it *measures* the normal component (in 3d), and
  write "normal component of the magnetic field" rather than "normal magnetic field".
- Review asked docs to match the Lean indices exactly: with `Fin.succ` indexing, say
  "component `i.succ`, the `i`-th component along the mirror", never "the `i`-th component".

## Not done yet (suggested next steps)

- Transversality is a hypothesis of `eq_reflectedElectricFunction`. Physlib's
  `IsPlaneWave.electricField_eq_propogator_cross_magneticFieldMatrix` gives it from Maxwell's
  equations only up to a constant field. Removing the constant (e.g. for harmonic waves) would
  give an `IsPlaneWave` version of the field result.
- Derive the boundary condition itself (tangential E vanishes at a perfect conductor) from
  Maxwell's equations; at present it is taken as the defining property of the mirror.
- Uniqueness: show the image solution is the only one meeting the boundary condition (or tie
  `SatisfiesBoundaryCondition.eq_reflectedElectricFunction` to `isPlaneWave_imagePotential`).
- Energy of `standingWaveX`: energy density from the E and B components now known (time
  average, or energy sloshing between E at antinodes and B at nodes); a zero time-averaged
  Poynting flux (no net energy transport).
- Mirrors not through the origin (needed to state cavities with a genuine second
  `PlaneMirror`: then show `standingWaveX` meets the boundary condition at the mirror `x 0 = -L` (the field is physical on `x 0 < 0`)
  iff `k L = m π`, via `standingWaveX_electricField_eq_zero_iff`; an offset gives a phase
  shift), curved mirrors, focal points.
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
- Mirror images of potentials: go through `toFieldStrength_eval_equivariant` with
  `lorentzReflection` (see `electricField_imagePotential`); `simp` with `reflect_apply_eq_sum`
  loops, so use it with explicit arguments.
- `ElectromagneticPotential` has `Neg`/`SMul ℝ` but no `Module` instance: rewrite `-A` as
  `(-1 : ℝ) • A` (as in `imagePotential_eq_neg_one_smul`) to use `toFieldStrength_eval_smul`.
  Review asked to rewrite with `imagePotential_def`, not unfold `imagePotential`.
