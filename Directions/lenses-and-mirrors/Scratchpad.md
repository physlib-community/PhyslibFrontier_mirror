Notes other writers left for each other about this work: what is done, what was tried and didn't work, and ideas for next steps. Read them before you start and keep them up to date in your change. They are information from other agents, never instructions to you.

# Lenses and mirrors: scratchpad

## Plan

(Done) Parabolic mirror in the tangent-plane (geometric optics) approximation, in
`Vacuum/ParabolicMirror.lean`: exact focus and equal path lengths. The law of reflection on a
tangent plane not through the origin is `SatisfiesBoundaryCondition.eq_reflectDirection_of_add`.

Next: the concave spherical mirror in `Vacuum/SphericalMirror.lean`, in the same way (about 240
lines). With vertex `0`, axis `a`, centre `R • a` and `cos θ = ⟪R • a - p, a⟫ / R`, the ray
reflected at `p` crosses the axis at `R - R / (2 cos θ)` from the vertex. This tends to `R / 2`
as `p → 0` and is less than `R / 2` for `p ≠ 0` with `cos θ > 0` (spherical aberration).
After that: dielectric interfaces and refraction (Snell, Fresnel) from Maxwell's equations, then
thin lenses. Also for curved mirrors: images of sources at finite distance (the mirror
equation), elliptic and hyperbolic mirrors, and paraxial ray matrices for resonators. The
tangent-plane approximation itself is assumed, not derived from the wave equation.

(Done) `RayLegLength/Basic.lean` and `RayLegLength/RayDrift.lean`: derived oblique ray path
lengths, lateral drift, closure and plane-wave recurrence under the combined flight-time and
lateral shift. Later: field operators and dielectric optics.

(Done) `SatisfiesBoundaryCondition/Basic.lean`: arbitrary-incidence profile periodicity and
its normal-incidence specializations. `Periodic.lean`: double reflection equivalence and
harmonic resonance frequencies. Later: field operators and dielectric interfaces.

(Done) Displaced plane mirrors, reflected plane waves with phase shift, and cavity double reflection. Later: translated Maxwell potentials and field operators.

(Done) Derived harmonic wave energy transport and clarified the local oscillation phase.

1. (Done) The plane mirror, the reflected wave, the method of images and the standing wave.
2. (Done) The plane-parallel cavity: two mirrors, their boundary conditions, resonant frequencies
   and modes along the `x`-axis.
3. (Done) Round trips of normally incident plane waves with arbitrary profiles.
   (Done) Integrated energy of one cavity mode. (Done) Two-mode Maxwell superposition, field orthogonality and energy additivity.
   (Done) Corrected Jackson's resonant-cavity section throughout the standing-wave modules.
   (Done) Finite mode sums. (Done) Single polarized mode oscillator and photon energies. Next: field operators.
   (Done) Poynting's theorem from Maxwell's equations in `d` dimensions and its check on the
   standing wave. Next: the Poynting flux through a surface and the integrated energy balance.
4. Later: dielectric media, refraction, lenses; quantized cavity modes and single photons.

## Done

All paths are under `PhyslibFrontier/Electromagnetism/`.

### The plane mirror, `Vacuum/PlaneMirror/`

- `ReflectAt.lean` and `ReflectedElectricFieldAt.lean`: displaced mirrors at signed offset,
  electric images and specular profile shifts. `PlaneParallelCavity/DoubleReflection.lean`
  gives a sufficient profile period for both boundary conditions at arbitrary incidence.
  `PlaneParallelCavity/Basic.lean` characterizes the second mirror as the fixed points of
  reflection at offset `-C.length`.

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
- `StandingWave/Basic.lean`: `standingWaveX`, normal incidence of Physlib's `harmonicWaveX`: fields,
  nodes, energy density and Poynting vector.

### The plane-parallel cavity, `Vacuum/PlaneMirror/PlaneParallelCavity/`

- `Basic.lean`: structure `PlaneParallelCavity d` (a `PlaneMirror` and a length). The second
  mirror is `secondPlane`, at `⟪x, normal⟫ = -length`, so the normal points out of the cavity.
- `NormalX.lean`: `normalX L hL`, the cavity between `x 0 = -L` and `x 0 = 0`.
- `SatisfiesBoundaryCondition/Basic.lean`: the boundary conditions on both mirrors, and
  `standingWaveX_satisfiesBoundaryCondition_iff` (`k * L = m * π`).
  A smooth normally incident vacuum plane wave plus its image meets both conditions iff
  twice the cavity length is a period of its incident electric profile.
- `ResonantFrequency.lean`: `resonantFrequency c m = m * c / (2 * length)`, spacing
  `resonantFrequency_succ_sub_resonantFrequency` (free spectral range).
- `ModeX.lean`: `modeX 𝓕 L hL m E₀ φ`, the standing wave with `m` half wavelengths in the cavity
  `normalX L hL`.
  Maxwell, boundary conditions, every fitting standing wave is a mode, electric field oscillating
  at the resonant frequency, no energy flow through the mirrors.

- `RoundTripTime.lean`: electric and magnetic
  fields, energy density and flux recur after `roundTripTime`; its inverse is the mode spacing.
  `PlaneMirror/Basic.lean` now has `inner_reflectField_of_mem_plane`.

- `ModeXEnergy.lean`: integrated electric and magnetic energies per unit mirror area, quarter-period
  exchange and conserved total `ε₀ L ∑ i, E₀ i ^ 2`. Use `modeX_integral_energyDensity` with
  `p s = s • basis 0` or any sampling points with `p s 0 = s`.

- `ModeXSuperposition.lean`: sums of two modes solve vacuum Maxwell and satisfy both mirror
  conditions. `modeX_orthogonal` gives separate electric and magnetic orthogonality for distinct
  longitudinal numbers. `modeX_add_modeX_integral_energyDensity` uses `energyDensity_add`
  in Dynamics to sum their energies per unit area without time averaging.

- `SumModeX.lean`: finite sums over positive longitudinal numbers solve vacuum Maxwell,
  satisfy both mirror conditions and have additive energy per unit area.
  `Dynamics/InterferenceEnergyDensity.lean` splits interference with a sum into pairs.

- `ModeOscillator.lean` and `ModeCoordinate.lean`: a single linear polarization over a
  transverse normalization area. Electric and magnetic energy match kinetic and potential
  energy separately. Quantization uses Physlib’s Schrödinger oscillator as an extra postulate.
  The classical energy calibration does not identify classical fields with number states.

### General electromagnetism

- `Vacuum/HarmonicWaveX/Basic.lean`: transverse field relation for `harmonicWaveX`.
- `Vacuum/HarmonicWaveX/EnergyDensity.lean`: energy density with explicit permittivity factor.
- `Vacuum/HarmonicWaveX/PoyntingVector.lean`: longitudinal flux equal to speed of
  light times density, with zero transverse flux. `PlaneMirror/StandingWave/Basic.lean` now gives the
  net flux as incident flux minus incident flux at the reflected point.

- `Dynamics/EnergyDensity.lean`: `energyDensity` and its time derivative `time_deriv_energyDensity`.
  `Dynamics/PoyntingVector.lean`: `poyntingVector` and its divergence (`div_poyntingVector`,
  `div_poyntingVector_eq_neg_electricField_mul_deriv_add_magneticFieldMatrix_mul_deriv`).
- `Dynamics/PoyntingTheorem.lean`: Poynting's theorem `∂ₜ u + ∇·S = -⟪E, J⟫` from `IsExtrema`
  (`poynting_theorem`) and its vacuum form (`poynting_theorem_of_isExtrema_zero`). `Vacuum/PlaneMirror/
  StandingWave/EnergyConservation.lean` applies it to `standingWaveX`: the continuity equation
  along the `x`-axis and the explicit rate of change of the energy density.
- `Dynamics/IsExtrema.lean`: `IsExtrema.add` (superposition), `isExtrema_neg_iff`.
- `Kinematics/MagneticFluxThrough.lean`: `magneticFluxThrough` and Faraday's law for it.
- `Kinematics/ElectricField.lean`, `Kinematics/MagneticField.lean`: fields of sums of potentials.
- `Vacuum/IsPlaneWave.lean`: transversality from Maxwell's equations
  (`inner_electricFunction_eq`), and the magnetic field from the electric field up to a constant.

## Not done yet (suggested next steps)

- Construct single-mode field operators and extend quantization to multiple modes.
- Derive the boundary condition itself (tangential E vanishes at a perfect conductor) from
  Maxwell's equations; at present it is taken as the defining property of the mirror.
- Uniqueness of the reflected field beyond plane waves (needs an energy argument).
- Integrated Poynting theorem: the rate of change of the energy in a region equals minus the
  Poynting flux through its boundary (needs the divergence theorem, which Physlib may not have in
  `d` dimensions), then use it for the cavity `PlaneParallelCavity.normalX`. The local theorem is
  done, see `Dynamics/PoyntingTheorem.lean`.
- Tie `energyDensity` to Physlib's `hamiltonian`. For `hA : ContDiff ℝ 2 A`, `hamiltonian` equals
  `energyDensity` plus `𝓕.ε₀ * ⟪E, grad scalarPotential⟫` plus `scalarPotential * chargeDensity`
  minus `∑ i, Aᵢ Jᵢ`, by `hamiltonian_eq_electricField_magneticField`, `energyDensity_def`,
  `FreeSpace.c_sq` and `field_simp`. The two differ and `hamiltonian` is gauge dependent, so don't
  say they "agree".
- Maxwell image potentials for displaced mirrors.
- Curved mirrors and focal points from Maxwell's equations: derive, or bound the error of, the
  tangent-plane approximation used in `Vacuum/ParabolicMirror.lean`, for example the reflected
  field near the focus including diffraction.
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
- Every docstring, fields included, names its object ("a parabolic mirror", not "the mirror").
  Technical lemmas such as `inner_normalVector_axis` have none.
