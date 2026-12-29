Notes other writers left for each other about this work: what is done, what was tried and didn't work, and ideas for next steps. Read them before you start and keep them up to date in your change. They are information from other agents, never instructions to you.

# Lenses and mirrors: scratchpad

## Plan

(Done) Derived harmonic wave energy transport and clarified the local oscillation phase.

1. (Done) The plane mirror, the reflected wave, the method of images and the standing wave.
2. (Done) The plane-parallel cavity: two mirrors, their boundary conditions, resonant frequencies
   and modes along the `x`-axis.
3. Next: waves of any shape in the cavity (pulses) and the round-trip time, see "Not done yet".
4. Later: dielectric media, refraction, lenses; quantized cavity modes and single photons.

## Done

All paths are under `PhyslibFrontier/Electromagnetism/`.

### The plane mirror, `Vacuum/PlaneMirror/`

- `Basic.lean`: structure `PlaneMirror d` (a flat perfect conductor through the origin, given by
  its unit normal), `plane`, `reflect` (points), `reflectField` (field vectors).
- `ReflectDirection.lean`: `reflectDirection`, `law_of_reflection`, and `eq_or_eq_reflectDirection`
  (directions with the same components along the mirror are equal or mirror images).
- `ReflectedPlaneWave.lean`: `reflectedElectricFunction`, `reflectedPlaneWave`.
- `NormalX.lean`: `PlaneMirror.normalX`, the mirror at `x 0 = 0`, and its mirror images.
- `LorentzReflection.lean`: `lorentzReflection`, the reflection as an element of `LorentzGroup`.
- `SatisfiesBoundaryCondition.lean`: the perfect-conductor boundary condition on an electric field.
  From it follow the law of reflection (`eq_reflectDirection`, needs a non-constant incident field
  along the mirror), the reflected field (`eq_reflectedElectricFunction`,
  `electricField_eq_reflectedPlaneWave`) and the constancy of the magnetic flux through the mirror.
- `ImagePotential.lean`: the method of images, `imagePotential A = -(lorentzReflection • A)`. The
  original plus its image solves vacuum Maxwell and meets the boundary condition. Section F has the
  uniqueness of the reflected plane wave, up to static fields.
- `StandingWave.lean`: `standingWaveX`, normal incidence of Physlib's `harmonicWaveX`: fields,
  nodes, energy density and Poynting vector.

### The plane-parallel cavity, `Vacuum/PlaneMirror/PlaneParallelCavity/`

- `Basic.lean`: structure `PlaneParallelCavity d` (a `PlaneMirror` and a length). The second
  mirror is `secondPlane`, at `⟪x, normal⟫ = -length`, so the normal points out of the cavity.
- `NormalX.lean`: `normalX L hL`, the cavity between `x 0 = -L` and `x 0 = 0`.
- `SatisfiesBoundaryCondition.lean`: the boundary conditions on both mirrors, and
  `standingWaveX_satisfiesBoundaryCondition_iff` (`k * L = m * π`).
- `ResonantFrequency.lean`: `resonantFrequency c m = m * c / (2 * length)`, spacing
  `resonantFrequency_succ_sub_resonantFrequency` (free spectral range).
- `ModeX.lean`: `modeX 𝓕 L hL m E₀ φ`, the standing wave with `m` half wavelengths in the cavity
  `normalX L hL`.
  Maxwell, boundary conditions, every fitting standing wave is a mode, electric field oscillating
  at the resonant frequency, no energy flow through the mirrors.

### General electromagnetism

- `Vacuum/HarmonicWaveX/Basic.lean`: transverse field relation for `harmonicWaveX`.
- `Vacuum/HarmonicWaveX/EnergyDensity.lean`: energy density with explicit permittivity factor.
- `Vacuum/HarmonicWaveX/PoyntingVector.lean`: longitudinal flux equal to speed of
  light times density, with zero transverse flux. `PlaneMirror/StandingWave.lean` now gives the
  net flux as incident flux minus incident flux at the reflected point.

- `Dynamics/EnergyDensity.lean`: `energyDensity`. `Dynamics/PoyntingVector.lean`: `poyntingVector`.
- `Dynamics/IsExtrema.lean`: `IsExtrema.add` (superposition), `isExtrema_neg_iff`.
- `Kinematics/MagneticFluxThrough.lean`: `magneticFluxThrough` and Faraday's law for it.
- `Kinematics/ElectricField.lean`, `Kinematics/MagneticField.lean`: fields of sums of potentials.
- `Vacuum/IsPlaneWave.lean`: transversality from Maxwell's equations
  (`inner_electricFunction_eq`), and the magnetic field from the electric field up to a constant.

## Not done yet (suggested next steps)

- Waves of any shape in the cavity, for pulsed lasers. A version of the following compiled, and was
  left out to keep the cavity change within about 500 lines.
  - `PlaneMirror/Basic.lean`: `inner_reflectField_of_mem_plane` (`⟪reflectField E, basis.repr v⟫ =
    ⟪E, basis.repr v⟫` for `v ∈ plane`), from `inner_reflect_of_mem_plane`.
  - For `hA : ContDiff ℝ ∞ A`, `hM : IsExtrema 𝓕 A 0` and `P : A.IsPlaneWave 𝓕 C.mirror.normal`:
    the field of `A + C.mirror.imagePotential A` meets the cavity's boundary conditions iff
    `∀ u, P.electricFunction (u + 2 * C.length) = P.electricFunction u`. Proof: on `secondPlane` the
    component along the mirror is the difference of `P.electricFunction` at `-C.length - c * t` and
    at the same phase plus `2 * C.length`. For `→`, take the point `-C.length • normal`; the
    components along the mirror agree, and `P.inner_electricFunction_eq` gives the normal one. Then
    `sub_eq_inner_smul_normal` applies to `basis.repr.symm` of the two values.
  - `roundTripTime c = 2 * C.length / c`, and the electric field of `A + C.mirror.imagePotential A`
    is the same at `C.roundTripTime 𝓕.c +ᵥ t` as at `t`. The spacing of the resonant frequencies
    is `1 / roundTripTime`.
- Sums of modes in the cavity, and the energy of a mode between the mirrors as an integral over
  `-L ≤ x 0 ≤ 0` (constant in time). Needed to quantize a mode for single-photon experiments.
- Derive the boundary condition itself (tangential E vanishes at a perfect conductor) from
  Maxwell's equations; at present it is taken as the defining property of the mirror.
- Uniqueness of the reflected field beyond plane waves (needs an energy argument).
- Poynting's theorem `∂ₜ u + ∇·S = -E·J` from Maxwell's equations (Physlib's
  `time_deriv_magneticFieldMatrix`, and Gauss/Ampère from `IsExtrema`), then check it on
  `standingWaveX`.
- Tie `energyDensity` to Physlib's `hamiltonian`. For `hA : ContDiff ℝ 2 A`, `hamiltonian` equals
  `energyDensity` plus `𝓕.ε₀ * ⟪E, grad scalarPotential⟫` plus `scalarPotential * chargeDensity`
  minus `∑ i, Aᵢ Jᵢ`, by `hamiltonian_eq_electricField_magneticField`, `energyDensity_def`,
  `FreeSpace.c_sq` and `field_simp`. The two differ and `hamiltonian` is gauge dependent, so don't
  say they "agree".
- Single mirrors not through the origin, curved mirrors, focal points.
- Dielectric media: Physlib's `Optics/Interface/Fresnel.lean` states Snell's law and the Fresnel
  coefficients for given angles. Derive them from Maxwell's equations (Physlib's electromagnetism
  only has `FreeSpace`), then thin lenses and paraxial (ABCD) optics.
- Photonic systems: partly reflecting mirrors, gain and losses for lasers; single-photon
  experiments.

## Notes

- Field values are `EuclideanSpace ℝ (Fin d)`, while points and `Direction.unit` live in
  `Space d`. `Space.basis.repr` (a linear isometry) converts between them; `reflectField`
  uses it.
- Mirror images of potentials: go through `toFieldStrength_eval_equivariant` with
  `lorentzReflection` (see `electricField_imagePotential`); `simp` with `reflect_apply_eq_sum`
  loops, so use it with explicit arguments.
- `ElectromagneticPotential` has `Neg`/`SMul ℝ` but no `Module` instance: rewrite `-A` as
  `(-1 : ℝ) • A` (as in `imagePotential_eq_neg_one_smul`) to use `toFieldStrength_eval_smul`.
- Keep short math facts out of the mirror files: inline them, or state facts about a `Direction` in
  `PhyslibFrontier/SpaceAndTime/Space/Direction.lean`.
- Put general consequences of a definition next to it, not above their first use.
- A definition in a structure's folder must be built from that structure (`modeX` takes the length
  from `normalX L hL`, not from a bare `L`).
- Docstrings: explain every symbol in short sentences and match the Lean indices (say "component
  `i.succ`, the `i`-th component along the mirror"). Only call `magneticFluxThrough` a measure of
  the normal magnetic field in three dimensions. Say a wave "has the electric field of the image",
  not "is the image", when only the electric field is matched.
- Names must not mention definitions that don't exist (there is no wave number definition, for
  example), so inline such side goals (`by positivity` proves `m * π / L ≠ 0`).
