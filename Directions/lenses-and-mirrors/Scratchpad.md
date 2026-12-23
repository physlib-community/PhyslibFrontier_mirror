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
- `PhyslibFrontier/Electromagnetism/Dynamics/EnergyDensity.lean`:
  `ElectromagneticPotential.energyDensity 𝓕 A t x = 1/2 (ε₀ ‖E‖² + 1/(2μ₀) ∑ i, ∑ j, B (i, j)²)`
  (any `d`), `energyDensity_nonneg`, `energyDensity_eq_electricField_magneticField` (3d:
  `1/2 (ε₀‖E‖² + ‖B‖²/μ₀)`). Use it for energy statements. Section C: `EnergyDensityEq`, the
  defining relation on `WithDim` quantities with SI dimensions (`energyDensityEq_energyDensity`,
  `rfl`, ties it to `energyDensity`), and `energyDensityEq_isDimensionallyCorrect`. Likewise
  `EnergyDensityElectricFieldMagneticFieldEq` (3d form), with a tie-in lemma and
  `_isDimensionallyCorrect`. Review asks for
  such a dimensional-correctness lemma for every new physical quantity (ConstantsAndUnits §4).
- `StandingWave.lean`, section F: `standingWaveX_energyDensity`
  (`2 ε₀ ∑ E₀ i² (sin² θ sin² kx + cos² θ cos² kx)`, `θ = k c t + φ i`), all magnetic on the E nodes
  (`_of_mul_eq_int_mul_pi`), all electric halfway between (`_of_mul_eq_odd_mul_pi_div_two`),
  and `standingWaveX_energyDensity_add_energyDensity_vadd`: `u t + u (t + T/4) = 2 ε₀ ∑ E₀ i²`
  at every point (energy sloshing).
- `StandingWave.lean`, section G (dimensional correctness, asked for by review): relations
  `StandingWaveXEnergyDensityEq` (closed form; `φ : Fin d → ℝ` is a plain, dimensionless
  argument and must come last, after all `WithDim` arguments, or `isDimensionallyCorrect_fun_iff`
  does not unfold), `StandingWaveXNodalPlaneEnergyDensityEq` (`u = 2 ε₀ ∑ E₀ i² f (k c t + φ i)²`,
  `f = cos` on the E nodes, `sin` on the B nodes halfway between; review rejected the earlier
  name `StandingWaveXPlaneEnergyDensityEq`, read as energy per area), `StandingWaveXQuarterPeriodEq`
  (`τ = π / (2 k c)`, a time) and
  `StandingWaveXEnergyDensityAddEq`, each with a lemma tying it to the Lean result and an
  `_isDimensionallyCorrect` proof. Review asks for such a `WithDim` relation for every new
  closed-form formula (every lemma with an explicit right-hand side), not only for definitions.
  Proof pattern (review asked not to repeat facts across proofs): fold phases with
  `WithDim.val_mul_eq_mul, DMul.hMul_scaleUnit`, then `WithDim.scaleUnit_dim_eq_zero (k * c * t)`
  (dimensionless phase); discharge scale-factor side goals with `by simp` (Physlib's simp lemma
  `dimScale_ne_zero`), no `dimScale_pos` lines.
- `EnergyDensity.lean` overview says how `energyDensity` relates to Physlib's `hamiltonian`
  (review asked for it: they differ by a total divergence and source terms, and `hamiltonian` is
  gauge dependent, so don't say they "agree"); the tie-in lemma itself is still a next step below.
- `StandingWave.lean` section E: `standingWaveX_sum_magneticFieldMatrix_sq` (sum of squares of all
  B entries = `2 ∑ B (0, i.succ)²`); review asked to split it out of `standingWaveX_energyDensity`.
- Review asked every docstring to explain each symbol it uses (`k` the wave number, `x 0` the
  `x`-coordinate, `E₀ i`, `φ i`, `t`), also in the `WithDim` tie-in lemmas. Each `WithDim`
  relation's docstring must say why it is needed (to state dimensional correctness) and why on
  `WithDim` values; use short sentences, not lists with appositives.
- `ImagePotential.lean`, section B.1: `normalX_magneticFieldMatrix_imagePotential_zero_succ`
  (image entry `(0, i.succ)` = original at the mirror point) and `_succ_succ` (minus it).
- `PhyslibFrontier/Electromagnetism/Dynamics/PoyntingVector.lean`:
  `ElectromagneticPotential.poyntingVector 𝓕 A t x i = 1/μ₀ ∑ j, E j * B (j, i)` (any `d`,
  `poyntingVector_apply`), `inner_poyntingVector_electricField` (S ⊥ E),
  `poyntingVector_eq_crossProduct` (3d: `1/μ₀ (E × B) i`, Mathlib's `crossProduct` on `.ofLp`).
  Section C: `PoyntingVectorEq` and `PoyntingVectorCrossProductEq` (S: `M T⁻³`), componentwise
  (`∀ i`), with tie-in lemmas and `_isDimensionallyCorrect` (proofs: `forall_congr'`, then the
  usual pattern; for the cross product `WithLp.ofLp_smul, LinearMap.smul_apply, map_smul`).
- `StandingWave.lean`, sections H and I: `standingWaveX_poyntingVector_succ` (= 0, flow only along
  `x`), `standingWaveX_poyntingVector_zero` (`ε₀ c ∑ E₀ i² sin (2 θ) sin (2 k x 0)`), zero on the
  planes `k x 0 = m π / 2` (`_eq_zero_of_mul_eq_int_mul_pi_div_two`), and
  `standingWaveX_poyntingVector_add_poyntingVector_vadd` (`S t + S (t + T/4) = 0`: no net
  transport). `StandingWaveXPoyntingVectorEq` + `_isDimensionallyCorrect`; section I says why the
  zero results need no `WithDim` relation.
- General Maxwell API (would belong in Physlib): `Dynamics/IsExtrema.lean` has
  `IsExtrema.add` (superposition) and `isExtrema_neg_iff`; `Kinematics/ElectricField.lean` has
  `electricField_add`; `Kinematics/MagneticField.lean` has `magneticFieldMatrix_add`.
- Review notes: an earlier name `magneticFieldInPlane` was rejected (physicists read
  "in-plane field" as the tangential part, but this is the normal part). Only call it the
  normal component of B in three dimensions; the lemmas hold for any `d`. The flux is not
  itself a "component", so docstrings say it *measures* the normal component (in 3d), and
  write "normal component of the magnetic field" rather than "normal magnetic field".
- Review asked docstrings to name terms by the Lean expressions the statement uses (e.g.
  `A.scalarPotential`, not `φ`), and to explain symbols in short sentences, one per symbol.
- Review asked docs to match the Lean indices exactly: with `Fin.succ` indexing, say
  "component `i.succ`, the `i`-th component along the mirror", never "the `i`-th component".

- `PhyslibFrontier/Electromagnetism/Vacuum/IsPlaneWave.lean` (next to Physlib's file):
  transversality from Maxwell's equations. `IsPlaneWave.inner_electricField_eq` (the component
  of E along `s` is the same at all `t`, `x`), `inner_electricFunction_eq`,
  `inner_electricFunction_eq_zero` (transverse at one phase ⇒ transverse), and
  `magneticFieldMatrix_eq_add_const_of_electricField_eq` (same direction and same E ⇒ same B up
  to a constant matrix).
- `SatisfiesBoundaryCondition.electricField_eq_reflectedPlaneWave` (section D): the `IsPlaneWave`
  version of `eq_reflectedElectricFunction`, with `IsExtrema` and "transverse at one phase" in
  place of transversality. Without the latter a static field normal to the mirror could be added.
- `ImagePotential.lean`, section F, uniqueness of the reflected plane wave:
  `SatisfiesBoundaryCondition.electricField_eq_electricField_imagePotential` (any outgoing plane
  wave `s' ≠ s` solving vacuum Maxwell with the boundary condition has the image's E) and
  `magneticFieldMatrix_eq_magneticFieldMatrix_imagePotential_add` (its B is the image's up to a
  constant matrix). Review asked docstrings not to overstate: say the wave "has the electric
  field of the image", not "is the image", when only E is matched.

## Not done yet (suggested next steps)

- Derive the boundary condition itself (tangential E vanishes at a perfect conductor) from
  Maxwell's equations; at present it is taken as the defining property of the mirror.
- Uniqueness beyond plane waves: show the image solution is the only solution, among general
  potentials, meeting the boundary condition with given sources (needs an energy argument). For
  plane waves it is done (section F of `ImagePotential.lean`), up to static fields. Fixing the
  static magnetic field `B₀` needs an extra hypothesis (e.g. B vanishes at one event).
- Tie `energyDensity` to Physlib's `hamiltonian` (left out of the energy-density change to stay
  near 500 lines). A proof that worked:
  `hamiltonian_eq_energyDensity (hA : ContDiff ℝ 2 A) J x : A.hamiltonian 𝓕 J x = energyDensity
  + 𝓕.ε₀ * ⟪E, Space.grad (A.scalarPotential 𝓕.c t ·) x⟫ + φ * J.chargeDensity - ∑ i, Aᵢ Jᵢ`
  by `rw [hamiltonian_eq_electricField_magneticField A hA J x, energyDensity_def]; simp only
  [Real.norm_eq_abs, sq_abs, FreeSpace.c_sq]; field_simp`. Review will want a `WithDim` relation
  for it too (φ: `M L² T⁻² C⁻¹`, ρ: `C L⁻³`, A: `M L T⁻¹ C⁻¹`, J: `C T⁻¹ L⁻²`); in its proof,
  `simp only [inner_smul_left, inner_smul_right, PiLp.smul_apply, RCLike.conj_to_real,
  mul_mul_mul_comm _ (A.val.ofLp _), ← Finset.mul_sum]` then the usual `eq_div_iff`/`field_simp`.
  Docstring per review: name each term by its Lean expression, one short sentence each, and say
  that by Gauss's law the first two extra terms are `𝓕.ε₀` times the divergence of the product
  of `A.scalarPotential` and `A.electricField`.
- Dimensional correctness of `ElectromagneticPotential` itself: Physlib's electromagnetism has
  no `CarriesDimension` instances (`FreeSpace`, `ElectromagneticPotential`), so the energy
  density's is stated through `EnergyDensityEq` on its values, not on the potential.
- Poynting's theorem `∂ₜ u + ∇·S = -E·J` from Maxwell's equations (`poyntingVector` and
  `energyDensity` exist; use Physlib's `time_deriv_magneticFieldMatrix` and Gauss/Ampère from
  `IsExtrema`), then check it on `standingWaveX` (the energy moving between E- and B-nodal planes).
- Poynting vector of a single plane wave / `harmonicWaveX` (`S = c u` along the direction of
  travel), to contrast with the standing wave.
- Time averages as integrals (`∫ over a period`) are not done; the quarter-period sum is the
  integral-free form.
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
