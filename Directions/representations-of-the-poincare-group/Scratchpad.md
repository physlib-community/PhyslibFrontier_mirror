# Representations of the Poincaré group: scratchpad

Physlib has no Poincaré group outside PhyslibAlpha (which we may not import), so everything here
is built on Physlib's `LorentzGroup`, `Lorentz.Vector`, `Lorentz.Velocity`, `generalizedBoost` and
`SL2C` (the double cover of the restricted Lorentz group, `Physlib/Relativity/SL2C/`).

Conventions: four-momenta are `Lorentz.Vector d` with time component `E / c`; the speed of light is
kept as `c : SpeedOfLight`. Physlib's metric is mostly minus, so `⟪p, p⟫ₘ = (m c)²`.
Main reference: Bekaert and Boulanger, hep-th/0611263 (`bekaert2006_poincare`), which uses mostly
plus.

## Done

- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/Basic.lean`:
  `Lorentz.Vector.massShell c m` (positive-energy four-momenta of mass `m`, any `d`), the
  energy-momentum relation, the massless shell as the light cone without its tip, invariance under
  orthochronous Lorentz transformations, and the link to four-velocities (`p / (m c)` is a
  `Velocity`, and `m c u` is on the shell).
- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/RestMomentum/Basic.lean`: `restMomentum`, and
  the massive shell as the orbit of `restMomentum` under `LorentzGroup.restricted`
  (`massShell_eq_orbit_restMomentum`, via `generalizedBoost`).
- `PhyslibFrontier/Relativity/Tensors/RealTensor/MassShell/MasslessMomentum/Basic.lean`:
  `masslessMomentum c E i` (energy `E` along axis `i`, any `d`), on `massShell c 0` for `E > 0`, the
  Doppler shift under `LorentzGroup.boostAxis` (`d = 3`), every massless momentum as a rotation of
  the one along the z axis, axis `2 : Fin 3` (`exists_rotation_smul_masslessMomentum_eq`, via Physlib's
  `SL2C.exists_cayleyKleinRotation_apply_two`), and `massShell_zero_eq_orbit_masslessMomentum`
  (`d = 3`; for `d = 1` the massless shell is two orbits, so no general-`d` version).
- `PhyslibFrontier/Relativity/LorentzGroup/Rotations.lean`: rotations do not mix time and space
  (`rotation_val_inr_inl`, `rotation_val_inl_inr`) and keep the time component
  (`timeComponent_rotation_smul`); meant for the little group of `restMomentum` too.

Organisation: one definition per file, and each lemma in the file of the most downstream
definition its statement mentions (reviewers enforce both). Each little group should get its own
file in `MassShell/`. A definition built on another (e.g. `helicityPhase` on `masslessMomentum`)
goes in that definition's directory: `MassShell/MasslessMomentum/` now holds `Basic.lean` and
`HelicityPhase.lean`, and further massless little-group files belong there too.

Useful Physlib API in `d = 3`: `LorentzGroup.boostAxis i t` (rescales `masslessMomentum` along `i`
by `t⁻²`), `SL2C.cayleyKleinRotation`, `SL2C.toRestrictedLorentzGroup` (surjective, `Cover.lean`),
`LorentzGroup.ofSpecialOrthogonal : SO(d) ≃* Rotations d`.

`RestMomentum.lean` now also proves `smul_restMomentum_eq_self_iff` and
`stabilizer_restMomentum`: for nonzero mass the restricted little group is the preimage
of `Rotations` under the subgroup inclusion.

The component and little-group proofs use `restMomentum_eq_smul_basis` for the time-basis formula.

`MassShell/Basic.lean` transfers orbits by negation. `RestMomentum.lean` and
`MasslessMomentum/Basic.lean` now identify the negative-energy massive and massless orbits.
Both module overviews and key results now describe these orbits and their hypotheses.

Use `open scoped Pointwise` for `-(massShell c m)` and `smul_mem_neg_massShell_iff` for scaling.

`Basic.lean` explains why the two energy branches belong to separate orbits.

Spin 1/2 and the Dirac equation (momentum space), built on Physlib's `Fermion.Dirac`,
`Dirac.rep`, `gammaMatrix` (the slash `v̸`, chiral basis, mostly minus):
`Relativity/Fermions/Dirac/Basic.lean` (`chiralBasis_repr_mk`, `rep_toMatrix`: blocks `A`,
`(A⁻¹)ᴴ`); `Fermions/Dirac/GammaMatrices.lean` (`gamma_inl_zero_apply`: `γ⁰` swaps the Weyl
components; covariance `rep_mul_gammaMatrix`, `rep_mul_gammaMatrix_mul_rep_inv`,
`gammaMatrix_rep_apply`); helpers `PauliMatrix.sum_minkowskiMatrix_smul_pauliMatrix`,
`adjugate_sum_pauliSelfAdjoint'` (`v⁰ + v⃗·σ⃗` is the adjugate of `v⁰ - v⃗·σ⃗`) in
`PauliMatrices/SelfAdjoint.lean` (stated for components `Fin 1 ⊕ Fin 3 → ℝ`: reviewers reject
importing `Lorentz.Vector` there), `SL2C.mul_sum_pauliSelfAdjoint'_mul_conjTranspose` in
`SL2C/Basic.lean`; `PauliMatrix.pauliBasis'_apply`, `pauliSelfAdjoint'_inl_val`. Reviewers
reject unfolding `chiralBasis`, `pauliBasis'`, `pauliSelfAdjoint'` or `pauliMatrix` in proofs:
use Physlib's `chiralBasis_cast_add` / `_nat_add`, `LeftHandedWeyl.rep_apply`, `basis_val`, our
`pauliBasis'_apply`, `pauliSelfAdjoint'_inl_val` / `_inr_val`, and `trace_σ1` etc. (the adjugate
proof uses `adj M = tr M • 1 - M` for `2 × 2`). Reviewers asked to land the momentum-space
solutions (next step 5) as a separate change after these foundations.
`Dirac.rep` is a Mathlib `Representation`: use `Representation.inv_self_apply`,
`self_inv_apply` and `apply_bijective` rather than re-proving them. Bekaert–Boulanger only
mentions "Dirac-like equations" in a footnote of §5.1. Reviewers want an open-access source
beside Peskin–Schroeder, linked to the exact section. The Dirac files cite Wikipedia's Gamma
matrices (`#Physical_structure`) and Bispinor (`#Choosing_Dirac_matrices`). For the
momentum-space solutions, Steane arXiv:1312.3824 §VI.A is a good open source: link ar5iv
`#S6.SS1` (reviewers reject `#S6`, the whole section). Tong's QFT notes are unsuitable: whole-chapter PDFs with no
section links, and the security check rejects his personal domain. Every file a change touches
needs references, not "None". Write "positive-energy mass shell" for `massShell`, since
reviewers read a bare "mass shell" as both branches. Docstrings of `A * B` identities must describe the order of
operations as the Lean statement has it. Module overviews using textbook notation (`S(Λ)`, `v̸`)
must say which Lean terms it stands for, and list the lemma stating it in the key results.

`MassShell/Basic.lean`: `minkowskiProduct_self_eq_zero_iff` decomposes the light cone into the two
massless shells and the singleton orbit of zero in any spatial dimension.

The zero orbit is handled inline via `MulAction.subsingleton_orbit_iff_mem_fixedPoints`.

`Basic.lean`: `minkowskiProduct_self_pos_iff` classifies timelike momenta by a unique positive
mass on either energy branch. Combine with the two rest-momentum orbit identities.

The module overview now covers timelike momenta after the light cone.

`RestMomentum.lean`: `mem_comap_stabilizer_restMomentum_iff` identifies the lifted massive
little group by membership in `Matrix.specialUnitaryGroup (Fin 2) ℂ` for nonzero mass.

Membership is independent of units. The documentation explains how `SU(2)` in the double
cover `SL(2, ℂ)` relates to massive spin.

`MasslessMomentum/Basic.lean`: `stabilizer_masslessMomentum` reduces the little group for any
nonzero energy to the stabilizer of the sum of the time and chosen spatial basis vectors.
Unit invariance also covers zero energy. Use axis 2 for the explicit identification in step 2.

The overview explains the reduction. Use `masslessMomentum_eq_smul` and
`masslessMomentum_zero_energy` for the energy dependence.

The lemma documentation now states the equality of stabilizers explicitly.

`MassShell/Tachyonic.lean`: defined the invariant shells and proved uniqueness of the
positive mass parameter for spacelike momenta, with unit checks.

`MassShell/TachyonicMomentum/Basic.lean` (was `TachyonicMomentum.lean`): `tachyonicMomentum c m i = (m c) • basis (inr i)` (zero
energy), on the tachyonic shell, its boost along its axis (`boostAxis_smul_tachyonicMomentum`),
and `tachyonicMassShell_eq_orbit_tachyonicMomentum` (`d = 3`, `0 < m`): one orbit, no energy
split. Uses the new `LorentzGroup.exists_rotation_smul_eq` in `LorentzGroup/Rotations.lean`
(every `p : Vector 3` is a rotation of `(p⁰, ‖p⃗‖ e_z)`); it could also shorten
`exists_rotation_smul_masslessMomentum_eq`.

`PhyslibFrontier/Relativity/Poincare/ISL2C.lean`: `Lorentz.ISL2C`, the cover `ISL(2, ℂ)` of the
restricted Poincaré group, as a structure (`translation : SpaceTime 3`, `lorentz : SL(2, ℂ)`) with
the group law `(a, A)(b, B) = (a + Λ(A) b, A B)`, `toSL2C`, `ofSL2C`, `ofTranslation`, the
decomposition `ofTranslation_mul_ofSL2C`, conjugation of translations, the `MulAction` on
spacetime `g • x = Λ(A) x + a` (`smul_def`), invariance of the interval and of the causal order,
the kernel `{(0, ±1)}` (`forall_smul_eq_self_iff`), and that every restricted Poincaré map
`x ↦ Λ x + a` lifts (`exists_smul_eq_lorentzGroup_smul_add`). Physlib's `PoincareGroup` is only
in PhyslibAlpha, so there is no map to a Poincaré group yet; the double cover is stated through
the action on spacetime.

`LorentzGroup/Restricted/Basic.lean` (any `d`): an orbit of the restricted Lorentz group keeps
`⟪p, p⟫ₘ` (`minkowskiProduct_self_eq_of_mem_orbit`) and, for non-spacelike `p`, the sign of the
time component (`sign_timeComponent_eq_of_mem_orbit`).

`MassShell/MomentumOrbit.lean` (`d = 3`): every mass shell (any `m`, massless included) and every
tachyonic shell (`m ≠ 0`) is the orbit of any of its points (`massShell_eq_orbit_of_mem`,
`tachyonicMassShell_eq_orbit_of_mem`), likewise each negative-energy shell
(`neg_massShell_eq_orbit_of_mem`); `orbit_classification` (every `p` is in the orbit of one of
the six standard momenta).

`LorentzGroup/Restricted/Orbit.lean` (`d = 3`): `mem_orbit_iff` / `orbit_eq_orbit_iff` (same
orbit iff same square and, unless spacelike, same energy sign). These are here, not in
`MassShell/`, because their statements mention only the orbit, `⟪·,·⟫ₘ` and `timeComponent`
(reviewers enforce placement by the statement). Exactly-one follows from `orbit_eq_orbit_iff` plus
the uniqueness-of-mass lemmas; there is no separate lemma for it. The unit-free proof of
`mem_orbit_iff` uses `c = 1` internally. Helpers added beside their definitions: `massShell_abs`,
`tachyonicMassShell_abs` (each with an `_isDimensionallyCorrect` lemma), and in `Vector/MinkowskiProduct.lean`
`eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero` (also with an
`_isDimensionallyCorrect` lemma: reviewers want one for every new lemma, even generic ones).
Docstrings must not use `m`, `c` where the lemma has no such arguments; say it in words. Even
where they are arguments, name them in words before using them (e.g. "the speed of light `c`"),
rather than writing a bare `(m c)²`.

`TachyonicMomentum/Basic.lean`: `stabilizer_tachyonicMomentum` reduces the nonzero case to fixing
`basis (Sum.inr i)`. `mem_stabilizer_tachyonicMomentum_iff` tests the corresponding matrix
column. Unit invariance of the subgroup includes the zero case.

`Restricted/Basic.lean`: `mem_stabilizer_basis_iff` handles any time or space basis vector.

The overview and key results explain the column test for little groups.

`Poincare/MomentumAction.lean`: explicit `ISL2C.momentumAction` (not a global instance because
`SpaceTime` abbreviates `Vector`), translation triviality, orbit equality, stabilizer preimage
and positive-energy mass shell invariance.

Use `momentumAction_smul_ofTranslation` and `momentumAction_smul_mem_massShell_iff` for these actions.

`Poincare/WignerElement.lean`: Wigner element for arbitrary lifted standard transformations,
little-group membership given the two endpoint conditions, translation triviality and cocycle law.

The docstrings explain the return to the reference momentum and the action order in `g * h`.

`WignerElement.lean`: normalized lifted standard transformations exist on each orbit with
little-group Wigner elements. `wignerElement_mul_right` gives the spin-frame change law.
The choice is set-theoretic; for the massive orbit `standardBoost` is an explicit choice.

`WignerElement.lean`: `lorentz_eq_mul_wignerElement` reconstructs the lifted Lorentz transformation.
`existsUnique_wignerElement_eq_iff_mem_comap_stabilizer` parametrizes lifted Lorentz
transformations between fixed orbit points by the lifted little group. Translations change
neither momentum nor Wigner element.

The key results now state uniqueness for fixed initial and final momenta explicitly.

The overview identifies the Wigner element explicitly as the lifted rotation in the massive case.

The uniqueness lemma and its unit check both name lifted stabilizer membership.

`MasslessMomentum/Basic.lean` section E: `toLorentzGroup_smul_masslessMomentum` (an `SL(2, ℂ)` matrix
sends the z-axis null momentum to the one built from its second column; reuse it for the
Lorentz-group images). The lifted little group of `masslessMomentum c E 2` (`E ≠ 0`)
is `A.1 0 1 = 0 ∧ ‖A.1 1 1‖ = 1` (`mem_comap_stabilizer_masslessMomentum_iff`), i.e.
`!![star w, 0; z, w]`, `‖w‖ = 1` (`..._iff_exists_eq`), and `A.1 1 1` is multiplicative on it
(`mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum`). Physlib's
convention sends `p` to `p⁰ σ0 - p⃗·σ⃗`, so `e0 + e3 ↦ !![0,0;0,2]` (lower, not upper,
triangular). Proof pattern: `toLorentzGroup_eq_trace` + `trace_pauliSelfAdjoint'_mul_apply`.

`MassShell/MasslessMomentum/HelicityPhase.lean`: `helicityPhase c hE`, the bundled hom from that lifted little
group to `Circle` (`A ↦ A.1 1 1`), its kernel is the null rotations `!![1, 0; z, 1]`
(`helicityPhase_eq_one_iff`), and it is surjective (`helicityPhase_surjective`, via diagonal
matrices). The domain is the `masslessMomentum c E 2` stabilizer (not the null vector `e0 + e3`)
so it matches the `wignerElement` little groups directly.

`MassShell/MasslessMomentum/NullRotation.lean`: `nullRotation c hE z` (the little-group element
`!![1, 0; z, 1]`, a plain function of `z : ℂ`, not a bundled hom), with `nullRotation_add`,
`_zero`, `_neg`, `_injective`, `helicityPhase_eq_one_iff_exists_nullRotation` (kernel of
`helicityPhase` = null rotations), `mul_nullRotation_mul_inv` (conjugation by `A` gives the null
rotation by `helicityPhase A ^ 2 * z`, for any little-group `A`, not only diagonal ones) and
`exists_eq_nullRotation_mul` (`A.1.1 = nullRotation z * diag(star w, w)`, `w` its phase). Proof
pattern for matrix identities: `Subtype.ext (Subtype.ext _)`, `ext i j; fin_cases; simp`, then
`linear_combination _ * hww` with `hww : starRingEnd ℂ w * w = 1` (simp produces `starRingEnd`,
not `star`), obtained by `simpa [h] using conj_helicityPhase_mul_helicityPhase hE A`
(`HelicityPhase.lean`: the phase has unit modulus; reuse it rather than re-proving from `‖w‖ = 1`).

Docstrings: don't introduce letters already used in the file (e.g. `d` is the spatial dimension);
write matrix entries such as `A.1 1 1` directly in formulas.

`Poincare/TranslationPhase.lean`: `ISL2C.translationPhase ℏ g p : Circle`,
`exp(i ⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ)` (phase at the *final* momentum, so it has
the same cocycle law as `wignerElement`: `translationPhase_mul`). Also: pure translations
(`translationPhase_ofTranslation`, and the energy/momentum split), no phase for `ofSL2C` and `1`,
additivity in the translation, Lorentz covariance under conjugation by `ofSL2C A`
(`translationPhase_ofSL2C_mul_mul_inv`), and multiplicativity on the stabilizer of `p`
(`translationPhase_mul_of_smul_eq`). `ℏ : ℝ` is a parameter (Physlib's `Constants.ℏ` has no
dimension format); its dimension in the unit checks is `M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭`, so `map_mul`
splits it into momentum times length (`translationPhase_isDimensionallyCorrect`). Sign checked
against Bekaert–Boulanger §3.1 (`e^{-i q·a}` in mostly plus).

`MassShell/MasslessMomentum/AxialRotation.lean`: `axialRotation c hE : Circle →* little group`,
`w ↦ !![star w, 0; 0, w]` (the lift of the rotation about the direction of motion; "axial
rotation" was chosen because "transverse rotation" could be misread as a rotation about a
transverse axis). A section of `helicityPhase` (`helicityPhase_axialRotation`), injective,
conjugation of null rotations (`axialRotation_mul_nullRotation_mul_inv`), unique decomposition
`A = nullRotation z * axialRotation (helicityPhase A)`
(`existsUnique_eq_nullRotation_mul_axialRotation`), and the Lorentz image: a rotation
(via `axialRotation_eq_cayleyKlein`, i.e. `cayleyKlein (star w) 0`; reviewers want this shared
lemma rather than unfolding `cayleyKleinRotation` in proofs), spatial block `!![(w²).re, -(w²).im, 0; (w²).im, (w²).re, 0; 0, 0,
1]`, and for `w = Circle.exp (θ / 2)` the standard rotation by `θ` about z
(`toLorentzGroup_axialRotation_circleExp_inr_inr`). Proof tip: for `map_mul'` on subgroup-of-SL
elements built with `⟨⟨M, h⟩, _⟩`, use `rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]`
before `simp`; `simp` alone does not unfold the product.

`MassShell/MasslessMomentum/LittleGroupEquiv.lean`: `masslessLittleGroupEquiv c hE`, the `MulEquiv`
from `Multiplicative ℂ ⋊[axialRotationAction] Circle` to the lifted little group of
`masslessMomentum c E 2`, `(z, w) ↦ nullRotation z * axialRotation w`, with explicit inverse
`A ↦ (A.1.1 1 0 * helicityPhase A, helicityPhase A)`; `helicityPhase_masslessLittleGroupEquiv`
(the helicity phase is the `right` projection). For representations of the little group, use
`SemidirectProduct.lift` / `rightHom` through this equivalence. `AxialRotation.lean` section B
gained `axialRotationAction : Circle →* MulAut (Multiplicative ℂ)` (`z ↦ w ^ 2 * z`; reviewers
wanted it beside the conjugation it encodes, not opening `LittleGroupEquiv.lean`) and
`nullRotation_mul_axialRotation_val` (`!![star w, 0; z * star w, w]`). `NullRotation.lean`
section C: `toLorentzGroup_nullRotation`, the full 4×4 Lorentz matrix as `Matrix.fromBlocks`
(keeps `p⁰ - p³`, shifts `(p¹, p²)` by `-(p⁰ - p³) (Re z, Im z)`); the trace proof pattern handles
all 16 entries in one `rcases`/`fin_cases`/`simp`/`Complex.ext`/`ring` chain.

`TachyonicMomentum/Basic.lean` section E (lifted tachyonic little group):
`mem_comap_stabilizer_tachyonicMomentum_iff_mul_pauliMatrix` (any axis `i : Fin 3`, `m ≠ 0`:
`A` is in it iff `A.1 * σ (Sum.inr i) * A.1ᴴ = σ (Sum.inr i)`; proof via `toSelfAdjointMap_basis`
one way and `toLorentzGroup_eq_trace` + `trace_pauliSelfAdjoint'_mul` the other). For the
**y axis** (`1 : Fin 3`) this is "all entries real"
(`mem_comap_stabilizer_tachyonicMomentum_one_iff`, via `A σ₂ Aᵀ = σ₂` for det one,
`SL2C.mul_pauliMatrix_inr_one_mul_transpose` in the new `Relativity/SL2C/Basic.lean`, derived from
Physlib's spinor metric `Fermion.metricRaw` and `Fermion.comm_metricRaw`, via
`Fermion.pauliMatrix_inr_one_eq_smul_metricRaw` in the new `Relativity/Fermions/Weyl/Metric.lean`
(reviewers place it there, since `metricRaw` is downstream of the Pauli matrices);
reviewers want links to existing Physlib objects, and named lemmas rather than `simp [pauliMatrix]`
in proofs (Physlib has `pauliMatrix_mul_self` for `σ μ * σ μ = 1`); the sign
`pauliSelfAdjoint' (inr i) = -σ (inr i)` is `PauliMatrix.pauliSelfAdjoint'_inr_val` in the new
`Relativity/PauliMatrices/SelfAdjoint.lean`), the group is
`(Matrix.SpecialLinearGroup.map Complex.ofRealHom).range`
(`comap_stabilizer_tachyonicMomentum_one_eq_range`), each element has a unique real preimage
(`..._one_iff_existsUnique`), and `SL2C.boostAxis` along x and z lies in it. The y axis was chosen
because for the z axis the stabilizer of `σ₃` is `SU(1, 1)`, only conjugate to `SL(2, ℝ)`. Proof
tip: `ring` does not fail inside `first`, use `ring1`.

`Poincare/StandardLorentzTransformation.lean`: `ISL2C.StandardLorentzTransformation q`, a
structure bundling `toFun : Vector 3 → SL(2, ℂ)` with `smul_eq` (it takes `q` to every point of
the orbit); `exists_apply_eq_one`, `wignerElement_mem_comap_stabilizer` (bundled), `mulRight`
(change of spin frame by little-group `R`) and `wignerElement_mulRight`. Reviewers asked for this
bundling instead of threading `L` and its hypothesis separately.

`Poincare/InducedRepresentation.lean`: `ISL2C.inducedRepresentation ℏ L D :
Representation ℂ ISL2C (MulAction.orbit (restricted 3) q → V)`, the algebraic induced
representation on arbitrary spin-valued functions on the orbit (no measure yet), with `D` a
representation of the lifted little group of `q`. Formula at `k`: phase and Wigner element at
`toRestrictedLorentzGroup g⁻¹.lorentz • k` (`_apply`, `rfl`). Lemmas: translations act by
`Circle.exp (⟪k, a⟫ₘ / ℏ)`, pure `ofSL2C` has no phase, at `q` with `L q = 1` a little-group `A`
acts by `D A`, unitary `D` keeps `‖ψ k‖` pointwise (`norm_inducedRepresentation_apply`), and
`L.mulRight R hR` is intertwined by `ψ k ↦ D (R k)⁻¹ (ψ k)` (`inducedRepresentation_mulRight`).
Helpers added beside their definitions: `wignerElement_one`, `momentumAction_smul_inv_smul`.
Docstrings must not use `Λ` for the Lorentz part unless defined; name
`toRestrictedLorentzGroup g⁻¹.lorentz • k` as in the code. Proof tips: `simp` on the bundled representation times out, use
`simp only`; `D ⟨x, hx⟩` with `x` changed is handled by `congr 2; ext1`, and `D` of a product by
`← mul_apply_eq_comp, ← map_mul`.

`SpaceAndTime/SpaceTime/PlaneWave.lean` (any `d`): `SpaceTime.planeWave ℏ k x =
exp(-i ⟪k, x⟫ₘ / ℏ)` (positive frequency in the mostly-minus metric), translation
(`planeWave_add`, `_sub`), Lorentz invariance (`planeWave_lorentzGroup_smul`), differentiability,
`deriv_planeWave` (`∂_ μ` gives `-(I/ℏ) * (η μ μ * k μ)`), `deriv_deriv_planeWave`,
`contDiff_planeWave`, and the Klein–Gordon equation
`dAlembertian (planeWave ℏ k) = (-(⟪k, k⟫ₘ / ℏ ^ 2)) • planeWave ℏ k` (`dAlembertian_planeWave`)
and for finite superpositions with equal `⟪k i, k i⟫ₘ` (`dAlembertian_sum_planeWave`).
`SpaceAndTime/SpaceTime/DAlembertian.lean`: `SpaceTime.dAlembertian f = ∑ μ, η μ μ • ∂_ μ (∂_ μ f)`
(any `d`, values in any real normed space; PhyslibAlpha's `minkowskiDalembertian` cannot be
imported), with `dAlembertian_apply`, `dAlembertian_const_smul` and `dAlembertian_finset_sum`
(for `ContDiff ℝ 2` fields, via `SpaceTime.deriv_finset_sum` in
`SpaceAndTime/SpaceTime/Derivatives.lean`). Reviewers reject wave equations written as a raw sum
over `μ` in statements: use `dAlembertian`. Reviewers want general derivative facts as separate
lemmas, not local `have`s. `TranslationPhase.lean` section C: `coe_translationPhase_eq_inv_planeWave` and
`coe_translationPhase_mul_planeWave` (`phase(g, p) * planeWave (g p) x = planeWave p (g⁻¹ • x)`).
`InducedRepresentation.lean` section D: spin zero (`Representation.trivial`) is `rfl`-equal to the
phase-times-pullback formula (`inducedRepresentation_trivial_apply`), so it does not depend on `L`.
`SL2C/Basic.lean` section B: `coe_toRestrictedLorentzGroup` (coercion is `toLorentzGroup`, not
`@[simp]`); use it instead of `rfl` for that coercion.
`Poincare/PlaneWaveExpansion.lean`: `ISL2C.planeWaveExpansion ℏ ψ x = ∑ᶠ k, ψ k * planeWave ℏ k x`
(finite superpositions; `∑ᶠ` is 0 for infinite support), scalar-field covariance under the spin-zero
induced representation (`planeWaveExpansion_inducedRepresentation_trivial`, for every `ψ`, via
`finsum_comp_equiv`), and the Klein–Gordon equation with mass term `⟪q, q⟫ₘ / ℏ²` for finitely
supported `ψ` (`dAlembertian_planeWaveExpansion`). Reference used: Bekaert–Boulanger §3.2 remark, cited as
`https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2` like the MassShell files (reviewers
called the `arxiv.org/html/...v2` link broken). `DAlembertian.lean` cites the same §3.2 link
beside Peskin–Schroeder: reviewers want an open-access source with a link next to any
closed-access one. Avoid `rfl` for `momentumAction.smul`; use
`momentumAction_smul`, `Subgroup.smul_def` and `coe_toRestrictedLorentzGroup`. Docstrings avoid
`η`, `c`, `m` symbols not in the statement; say "the square of the product of the mass and the
speed of light".

`Relativity/Fermions/Dirac/MomentumSpaceSolutions/Basic.lean`: `momentumSpaceSolutions c m p`, the kernel
of `gammaMatrix p - (m c) • 1` (the `u(p)`; `m < 0` gives the `v(p)`), `mem_..._iff`, nonzero only
on the shell (`minkowskiProduct_self_eq_of_mem_momentumSpaceSolutions`, `momentumSpaceSolutions_eq_bot`),
covariance (`rep_apply_mem_momentumSpaceSolutions_iff`, `map_rep_momentumSpaceSolutions`), the
lifted little group preserves it (`rep_apply_mem_momentumSpaceSolutions_of_mem_comap_stabilizer`),
at rest `u.left.val = u.dualRight.val` (`mem_momentumSpaceSolutions_restMomentum_iff`, `m ≠ 0`),
`momentumSpaceSolutionsRestMomentumEquiv c hm : … ≃ₗ[ℂ] LeftHandedWeyl` (`u ↦ u.1.left`), and
`finrank = 2` at rest and on `massShell c m`. Cites Steane §VI.A (`steane2013_spinors`, ar5iv
`#S6.SS1`) and Peskin–Schroeder §3.3. Tips: `Dirac`, `LeftHandedWeyl` have no ext lemma; use
`obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u` and `Dirac.mk.injEq`; for orbits use `MulAction.mem_orbit_iff` before
`obtain ⟨Λ, rfl⟩` (otherwise the beta-redex blocks `rw`).

`Relativity/Fermions/Dirac/MomentumSpaceSolutions/LittleGroupRep.lean` (now `LittleGroupRep/Basic.lean`) (the former
`Dirac/MomentumSpaceSolutions.lean` is now `MomentumSpaceSolutions/Basic.lean`, unchanged; reviewers
want a directory's key definition in its `Basic.lean`): `littleGroupRep c m p`,
the spin representation of the lifted little group of `p` on `momentumSpaceSolutions c m p`, built
as Mathlib's `Subrepresentation.toRepresentation` of `rep.comp (Subgroup.subtype _)`
(`coe_littleGroupRep_apply`, `rfl`); `momentumSpaceSolutionsRestMomentumEquiv_littleGroupRep_apply`
(the rest equivalence intertwines it with `LeftHandedWeyl.rep`, `rfl`; a lemma rather than a
second definition, to keep one definition per file);
`isIrreducible_littleGroupRep_restMomentum` (`m ≠ 0`, spin one-half; moved to
`LittleGroupRep/Irreducible.lean`);
`coe_littleGroupRep_mul_mul_inv_apply` (Lorentz covariance at `⟨A * B * A⁻¹, _⟩`, `⟨rep A u, _⟩`;
reviewers rejected passing these as hypotheses; lemma names must describe the left side), via the
new `Lorentz.SL2C.mul_mul_inv_mem_comap_stabilizer` in `SL2C/Basic.lean` (conjugation maps lifted
little groups to those of transformed four-vectors; reuse it).
`Relativity/SL2C/CayleyKlein.lean`: `coe_cayleyKlein` (its matrix, use instead of unfolding) and
`cayleyKlein_mem_specialUnitaryGroup`. `Relativity/Fermions/Weyl/LeftHanded.lean`: the π-rotation
lifts as Physlib's `cayleyKlein I 0` (z axis, `!![I, 0; 0, -I]`) and `cayleyKlein 0 (-1)` (y axis,
`!![0, 1; -1, 0]`), with their action on `basis 0`, `basis 1`
(`rep_cayleyKlein_I_zero_apply_basis_zero` / `_one`, `rep_cayleyKlein_zero_neg_one_apply_basis_zero`
/ `_one`), and `LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem`
(SU(2)-invariant subspaces are `⊥`/`⊤`; Physlib only has the `SL(2, ℂ)` version). Reviewers want
such rotation facts as named lemmas, not local `obtain`s in a long proof. Tips: for a bundled
Mathlib `Representation.Equiv` (none yet), `IntertwiningMap.isIntertwining` takes `ρ σ`
explicitly; `module` does not know `I ^ 2 = -1`: use `match_scalars <;> ring_nf <;> simp only
[I_sq] <;> ring`.

`Relativity/Fermions/Dirac/DiracOperator.lean`: `diracOperator ℏ ψ`, the position-space
`i ℏ γ^μ ∂_μ` on `SpaceTime 3 → Dirac`. Physlib's `Dirac` has no topology (so `∂_ μ` cannot act
on it directly); the derivative is taken in the chiral coordinates `chiralBasis.equivFun`
(`diracOperator_apply`, `rfl`). Lemmas: scalar fields times constant spinors
(`diracOperator_sum_smul`, via the new `SpaceTime.deriv_smul_const` in `SpaceTime/Derivatives.lean`),
plane waves (`diracOperator_planeWave_smul`, `diracOperator_sum_planeWave_smul`: `u ↦ k̸ u`,
`ℏ ≠ 0`), the Dirac equation `diracOperator ℏ ψ = (m c) • ψ` for a plane wave iff
`u ∈ momentumSpaceSolutions c m k` (`diracOperator_planeWave_smul_eq_iff`) and for finite
superpositions (`diracOperator_sum_planeWave_smul_eq_smul`), and Lorentz covariance for fields
with differentiable chiral components (`diracOperator_rep_apply`: the field
`rep A (ψ (Λ⁻¹ • x))`; `diracOperator_rep_apply_eq_smul` for solutions), via the new
`GammaMatrices.lean` lemma `rep_mul_gamma` (`rep A * γ^ν = (∑ μ, (Λ⁻¹).1 ν μ • γ^μ) * rep A`).
Cites Wikipedia's Dirac equation (`wikipedia_dirac_equation`, sections `#Covariant_formulation`,
`#Lorentz_transformations`, `#Plane_wave_solutions`). Proof tips: the coordinate action of `rep A`
as a continuous map is `(LinearMap.toContinuousLinearMap (equivFun ∘ₗ rep A ∘ₗ equivFun.symm))
.restrictScalars ℝ`, then Physlib's `deriv_clm_comp` and `deriv_comp_lorentz_action`.

`Relativity/Fermions/Dirac/MomentumSpaceSolutions/PlaneWaveExpansion.lean` (under
`MomentumSpaceSolutions/`, since `ψ` takes values in `momentumSpaceSolutions`; reviewers rejected
it directly in `Dirac/`): `Fermion.Dirac.planeWaveExpansion ℏ L ψ x =
∑ᶠ k, planeWave ℏ k x • rep (L k) (ψ k)` for `ψ : orbit q → momentumSpaceSolutions c m q` (the
spin space of `littleGroupRep c m q`); `planeWaveExpansion_eq_sum` (finite support), the Dirac equation for finitely supported `ψ` (`diracOperator_planeWaveExpansion`, `ℏ ≠ 0`),
and covariance for every `ψ` (`planeWaveExpansion_inducedRepresentation`: the expansion of
`inducedRepresentation ℏ L (littleGroupRep c m q) g ψ` at `x` is `rep g.lorentz` of the old
expansion at `g⁻¹ • x`). New helper in `MomentumSpaceSolutions/Basic.lean`:
`rep_apply_mem_momentumSpaceSolutions_of_smul_eq` (with `L.smul_eq k k.2` it shows the amplitudes
solve the Dirac equation at `k`; reviewers rejected a lemma about `L` and `ψ` in the expansion
file, since its statement does not mention the expansion). Proof tips: annotate the `∑ᶠ` binder with the
orbit type (otherwise `k` elaborates as a vector); push `rep A` through `∑ᶠ` with
`AddEquiv.map_finsum` on `(LinearEquiv.ofBijective (rep A) (rep.apply_bijective A)).toAddEquiv`
(no support hypothesis); remove the dependent little-group proof with
`simp only [inducedRepresentation_apply, Submodule.coe_smul, coe_littleGroupRep_apply, hk, hk']`
before rewriting.

Klein–Gordon for Dirac fields: `GammaMatrices.lean` section C,
`sum_sum_gamma_mul_gamma_apply` (`∑ μ ν, (γ^μ γ^ν) (v μ ν) = ∑ μ, η μ μ • v μ μ` for symmetric
`v`, from Physlib's `gamma_anticomm`). `DiracOperator.lean`: section B linearity
(`diracOperator_add`, `diracOperator_const_smul`, differentiable chiral components), section F
`diracOperator_diracOperator_apply` (`D (D ψ) x = -ℏ² • equivFun.symm (dAlembertian (coords ψ) x)`,
`ContDiff ℝ 2` coords, via Physlib's `deriv_commute`) and
`dAlembertian_eq_of_diracOperator_eq_smul` (solutions: `□ (coords ψ) = -((m c)² / ℏ²) • coords ψ`).
`MomentumSpaceSolutions/PlaneWaveExpansion.lean`: `dAlembertian_planeWaveExpansion` (finite
support). Proof tips: `rw` cannot rewrite `∂_ μ` under the `∑ μ` binder, use `simp only`; under
`open SpaceTime`, `deriv_fun_add` resolves to Mathlib's, write `SpaceTime.` explicitly; the
coordinate gamma as a real CLM is `(LinearMap.toContinuousLinearMap (c • (equivFun ∘ₗ gamma μ ∘ₗ
equivFun.symm))).restrictScalars ℝ`; `Module.End.mul_apply`/`one_apply` are deprecated, use
`mul_apply_eq_comp`/`one_apply_eq_self`.

`MassShell/MasslessMomentum/HelicityRep.lean`: `helicityRepresentation c hE n`, the one-dimensional
representation `A ↦ (helicityPhase A : ℂ) ^ n` of the lifted massless little group (helicity
`-n / 2`, photon `n = ± 2`), built as `Algebra.lsmul` composed with `Circle.coeHom`, `zpowGroupHom`
and `helicityPhase` (`helicityRepresentation_apply` is `rfl`). Lemmas: `helicityRepresentation_zero` (trivial),
`helicityRepresentation_nullRotation` (`= 1`), `helicityRepresentation_axialRotation`, `_masslessLittleGroupEquiv`
(only `x.right` matters), `_axialRotation_circleExp` (`exp(i n θ / 2)`), `_axialRotation_neg_one`
(`(-1) ^ n`), `norm_helicityRepresentation_apply` (unitary, fits `norm_inducedRepresentation_apply`),
`helicityRepresentation_injective`, `isIrreducible_helicityRepresentation`. `AxialRotation.lean` gained
`axialRotation_neg_one` (`= -1`) and `representation_apply_eq_representation_axialRotation_helicityPhase` (a
representation trivial on null rotations depends only on the helicity phase). Tip: inside a
`where` proof of `IsIrreducible`, write `IsSimpleOrder.eq_bot_or_eq_top` (the bare name is the
field). Reviewers want "representation" spelled out in new names (no `Rep`, no `rep_` for a
variable `D`). The file is `HelicityRep.lean`, not `HelicityRepresentation.lean`, because the
root import line would pass 100 characters (the style exceptions file cannot be changed).

`MassShell/MasslessMomentum/ContinuousSpinRep.lean`: `continuousSpinRepresentation c hE μ n` on
`Circle → ℂ` (direction `u` of `ξ = μ u`), built as an inline hom from the semidirect product
composed with `(masslessLittleGroupEquiv c hE).symm`: `(z, w)` sends `f` to
`u ↦ w ^ n * exp(i μ Re(u⁻¹ z)) * f (w⁻¹ ^ 2 * u)` (`u⁻¹` instead of `conj u`, so the cocycle
proof stays in `Circle`). Lemmas: `_apply` (via `helicityPhase` and `A.1.1 1 0`),
`_masslessLittleGroupEquiv`, `_nullRotation`, `_axialRotation`, `_axialRotation_circleExp`,
`_axialRotation_neg_one` (`(-1) ^ n`: single/double-valued), `_zero_nullRotation`,
`_nullRotation_eq_one_iff` (`μ ≠ 0`: only `z = 0` acts trivially; proof picks
`u = exp(i (arg z + arccos a))`), `_zero_apply_zpow` (at `μ = 0`, `u ^ k` is the
`helicityRepresentation` for `n - 2 k`), `norm_..._apply` (pointwise, up to the rotation),
`_add_two_apply_mul` (multiplying by `u` intertwines `n` and `n + 2`, so only parity matters, as
in Bekaert–Boulanger §5.3.2, ar5iv `#S5.SS3.SSS2`). Not irreducible on all functions (continuous
functions are invariant): irreducibility needs `L²(Circle)`. Tip: give `MonoidHom.comp` the
middle type `(N := …)`, otherwise the inline hom elaborates with unknown types.

`Relativity/LorentzAlgebra/PauliLubanski.lean`: `lorentzAlgebra.pauliLubanski p μ`, the
Pauli–Lubanski vector on states of fixed momentum `p` as an element of Physlib's `lorentzAlgebra`:
`W⁰ = ∑ p^i • rotation i`, `W^i = p⁰ • rotation i - p^{i+1} • boost (i+2) + p^{i+2} • boost (i+1)`
(Wikipedia's `W⁰ = J⃗·p⃗`, `W⃗ = p⁰ J⃗ - p⃗ × K⃗`; the sign is fixed by `W^μ p = 0`, no ε tensor).
Lemmas: `_add`, `_smul`, `pauliLubanski_mulVec_eq_zero`, `exp_smul_pauliLubanski_mem_stabilizer`,
`sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero` (`W·p = 0`), at rest `W⁰ = 0`, `W^i = (m c) •
rotation i`, `⁅W^i, W^{i+1}⁆ = m c W^{i+2}`; for `masslessMomentum c E 2`: `W⁰ = W³ = (E/c) •
rotation 2`, `W¹ = (E/c) • (rotation 0 + boost 1)`, `W² = (E/c) • (rotation 1 - boost 0)`, and
their `e(2)` brackets. `Relativity/LorentzAlgebra/ExponentialMap.lean`:
`exp_mem_stabilizer_of_mulVec_eq_zero` (a generator killing `p` exponentiates into its little
group). Proof tips: `open Lorentz.Vector` makes `smul_sub`, `smul_zero`, `add_smul` ambiguous, use
`_root_.`; matrix identities by `fin_cases μ <;> fin_cases ν <;> simp [rotation_val, boost_val,
rotationGenerator, boostGenerator, mulVec, dotProduct] <;> ring`; use `module` for linear algebra
in `lorentzAlgebra`.

Massless little group from the Pauli–Lubanski vector: `PauliLubanski.lean` section F (now imports
`AxialRotation.lean`): `exp_smul_pauliLubanski_masslessMomentum_inl` (`exp(t W⁰)` is the
`axialRotation` of `Circle.exp (t * E / c / 2)`),
`val_smul_add_smul_pauliLubanski_masslessMomentum_pow_three_eq_zero` (transverse combinations
cube to zero), `exp_smul_add_smul_pauliLubanski_masslessMomentum`
(`exp((c/E)(-z.im W_x + z.re W_y))` is `nullRotation z`; the truncation `exp A = 1 + A + A²/2`
is a local `have`: reviewers rejected it as a separate `lorentzAlgebra` lemma, being a general
Banach-algebra fact used once), and the one-parameter cases `_inr_zero`
(`nullRotation (-(t E / c) I)`) and `_inr_one` (`nullRotation (t E / c)`). Docstrings write
`W_x`, `W_y` for the transverse components (`W¹` would clash with the 0-based spatial indices).
Helpers: `LorentzAlgebra/ExponentialMap.lean` section B (Rodrigues' `exp_smul_rotation`, cites
Wikipedia `wikipedia_rodrigues_rotation_formula`
`#Matrix_notation`), the new `LorentzAlgebra/Basis.lean` (`rotation_pow_three`), and
`AxialRotation.lean` `toLorentzGroup_axialRotation_circleExp` (`= exp(θ J₂)`). Proof tips: exp
series via `NormedSpace.exp_eq_tsum ℝ` + `HasSum.tsum_eq` + `HasSum.even_add_odd` with
`Real.hasSum_cos`/`_sin` (needs `Mathlib.Analysis.SpecialFunctions.Trigonometric.Series`); no
normed-matrix instances needed for these, and the lemmas rewrite fine in files with or without
the local `linftyOp` instances.

Poincaré invariance of the d'Alembertian: `DAlembertian.lean` section C,
`dAlembertian_comp_sub` (translations), `dAlembertian_comp_lorentz_action` (any `d`, `ContDiff ℝ 2`,
pointwise like Physlib's `deriv_comp_lorentz_action`; proof via the new
`LorentzGroup.sum_minkowskiMatrix_mul_mul_eq` in `Relativity/LorentzGroup/Basic.lean` and
`SpaceTime.deriv_deriv_comp_lorentz_action` in `SpaceTime/Derivatives.lean`; reviewers wanted both
as separate lemmas, not local `have`s) and `dAlembertian_comp_lorentz_action_eq_smul`
(Klein–Gordon solutions stay solutions). `ISL2C.lean` section E (now imports `DAlembertian.lean`):
`ISL2C.dAlembertian_comp_smul` and `dAlembertian_comp_smul_eq_smul` for `x ↦ f (g • x)`.

`Relativity/SL2C/RotationAxis.lean`: `SL2C.rotationAxis i θ` (named like Physlib's
`SL2C.boostAxis`), the `SU(2)` lift of the rotation by `θ` about axis `i`, defined per axis as a
`cayleyKlein` element (x: `cos(θ/2), -sin(θ/2) I`; y: `cos, sin`; z: `cos - sin I, 0`); matrices
`coe_rotationAxis_zero/_one/_two`, `rotationAxis_mem_specialUnitaryGroup`, `rotationAxis_add`,
`rotationAxis_zero_angle`, `rotationAxis_neg`, `rotationAxis_two_pi` (`= -1`),
`rotationAxis_add_two_pi`, `toLorentzGroup_rotationAxis_inr_inr` (spatial block, the familiar
3×3 rotation matrices as `![Rx, Ry, Rz] i`), `toLorentzGroup_rotationAxis` (`= exp(θ J_i)`); the
Cayley–Klein condition is the shared `private` helper `normSq_cos_half_add_normSq_sin_half`
(reviewers rejected repeating the same norm proof per axis, and also a public trigonometric lemma
in `Lorentz.SL2C`; they also rejected the spatial block inside the `exp` proof). Linked:
`RestMomentum.lean` `rotationAxis_mem_comap_stabilizer_restMomentum`; `PauliLubanski.lean` section D
`exp_smul_pauliLubanski_restMomentum_inr` (`exp(t W^i) = rotationAxis i (t m c)` at rest);
`AxialRotation.lean` `axialRotation_circleExp_eq_rotationAxis` (and
`toLorentzGroup_axialRotation_circleExp` now follows from it). Proof tips: after `fin_cases i`
the axis is `⟨0, ⋯⟩` and the per-axis lemmas don't rewrite; use `match i with | 0 | 1 | 2 => ...`.
`simp` turns `((Real.cos x : ℝ) : ℂ)` into `Complex.cos ↑x`: add `-ofReal_cos, -ofReal_sin`
(and `-ofReal_div`). The docs avoid `exp(-i θ σ_i / 2)`: no lemma states the Pauli form.

`Relativity/Tensors/RealTensor/Vector/PolarizationSpace/Basic.lean` (any `d`): the type
`Lorentz.Vector.PolarizationSpace k`, a `def` for the quotient of `ker ⟪k, ·⟫ₘ` (Lorenz condition)
by the multiples of `k` (gauge modes), with `AddCommGroup`/`Module ℝ` instances; `mk k ε hε`
(write `PolarizationSpace.mk` inside `namespace Lorentz.Vector`: a bare `mk` is the `Vector`
constructor), `exists_mk_eq`, `mk_congr`, `mk_add`/`mk_smul` (`rfl`), `mk_eq_mk_iff`
(`ε' = ε + a • k`), `mk_eq_zero_iff`, `mk_add_smul`, and the number of polarizations: `d` for
`⟪k, k⟫ₘ ≠ 0` (`finrank_of_minkowskiProduct_self_ne_zero`), `d - 1` for nonzero null `k`
(`finrank_of_minkowskiProduct_self_eq_zero`). `PolarizationSpace/LittleGroupRep.lean`:
`PolarizationSpace.littleGroupRep k`, the representation of the lifted little group of `k`
(`d = 3`), built with Mathlib's `Representation.subrepresentation` and `Representation.quotient`
from `Vector.rep`, and `littleGroupRep_mk` (`[ε] ↦ [toLorentzGroup A • ε]`, proved by `exact` defeq, `rw` with
`Representation.quotient_apply` fails on the `def` type). `Vector/Representation.lean`:
`rep_apply_eq_smul` (`Vector.rep Λ v = Λ • v`). `SL2C/Basic.lean` section B:
`toLorentzGroup_smul_eq_of_mem_comap_stabilizer` (a lifted little-group matrix fixes its vector;
reuse it instead of `rw [← coe_toRestrictedLorentzGroup, ← Subgroup.smul_def]`, reviewers reject
repeating that) and `minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer`. Cites Bekaert–Boulanger §5.2 (`#S5.SS2`) and
§5.3.1 (`#S5.SS3.SSS1`, the gauge equivalence `ϕ ∼ ϕ + p ϵ`).

`MassShell/MasslessMomentum/LinearPolarization.lean`: `linearPolarization c E i` (`i : Fin 2`,
the class of `basis (Sum.inr i.castSucc)` in `PolarizationSpace (masslessMomentum c E 2)`;
`linearPolarization_eq_mk` is `rfl`), `linearIndependent_linearPolarization` (any `E`),
`span_range_linearPolarization` (`E ≠ 0`) and
`littleGroupRep_axialRotation_linearPolarization_zero/_one` (rotation by the angle of `w ^ 2`).
`littleGroupRep_nullRotation` (`= 1`: null rotations only add a gauge mode) is in
`NullRotation.lean` (now imports `PolarizationSpace/LittleGroupRep.lean`) and
`littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase` in `AxialRotation.lean`:
reviewers rejected them in `LinearPolarization.lean`, since they don't mention `linearPolarization`.
Helpers beside their definitions: `MasslessMomentum/Basic.lean` `minkowskiProduct_masslessMomentum`
(`= E / c * (p⁰ - p^i)`), `minkowskiProduct_masslessMomentum_self`,
`minkowskiProduct_masslessMomentum_basis_inr_of_ne`, `masslessMomentum_ne_zero`;
`NullRotation.lean` `toLorentzGroup_nullRotation_smul` (on `ε` with `⟪k, ε⟫ₘ = 0`: adds
`-(z.re ε¹ + z.im ε²) • (e0 + e3)`); `AxialRotation.lean`
`toLorentzGroup_axialRotation_smul_basis_inr_zero/_one`, and
`representation_apply_eq_representation_axialRotation_helicityPhase` now takes any commutative
semiring of scalars (it was `ℂ` only). Tips: give `PolarizationSpace.mk` the momentum
`masslessMomentum c E (2 : Fin 3)` explicitly (with `_` it elaborates as `Fin.last 2` and `rw`
fails); `by simp` proves the Lorenz condition for transverse combinations; under
`open Lorentz.Vector` write `_root_.smul_zero`. Reviewers reject `(mk_congr …).trans rfl`: merge
combinations of classes first with `← mk_smul _ _ (by simp)`, `← mk_add _ _ (by simp)`, then
`exact mk_congr _ _ h`.

`PolarizationSpace/ComplexLittleGroupRep.lean`: `PolarizationSpace.complexLittleGroupRep k`, the
little-group action on the complex polarizations `ℂ ⊗[ℝ] PolarizationSpace k` (base change of
`littleGroupRep` via Mathlib's `Module.End.baseChangeHom`; `_apply` is `rfl`), `_tmul`, and
`complexLittleGroupRep_eq_of_littleGroupRep_eq`. `MasslessMomentum/CircularPolarization.lean`:
`circularPolarization c E s` (`s : ℤˣ`, `1 ⊗ₜ e_x + (s I) ⊗ₜ e_y`); axial rotation of `w` acts by
`w ^ (-2 s)`, the rotation by `θ` by `exp(-i s θ)` (`_axialRotation_circleExp_`), any little-group
`A` by `helicityPhase A ^ (-2 s)`, and `complexLittleGroupRep_smul_circularPolarization` (the line
carries `helicityRepresentation (-2 s)`); for `E ≠ 0` the pair `![circ 1, circ (-1)]` is linearly
independent and spans (`Module.finrank_baseChange`). The circular polarization with sign `s` has helicity `s`. Tips: `Basis` is `Module.Basis`; the base-change basis is
`Algebra.TensorProduct.basis` (import `Mathlib.RingTheory.TensorProduct.Free`); case on the sign
with `Int.units_eq_one_or`, and `generalize (w : ℂ) ^ 2 = z` before `Complex.ext`/`simp` (simp
otherwise pushes `conj` through the power). Reviewers reject Lean terms such as
`helicityRepresentation c hE (-2 s) A` in docstrings where `c`, `hE` are not explained: say "the
helicity representation for `-2 s`" in words.

`Electromagnetism/Vacuum/HarmonicWave.lean` (beside Physlib's `Vacuum/HarmonicWave.lean`):
`ElectromagneticPotential.harmonicWave ℏ k a ε`, the real potential `Re(a planeWave ℏ k x) • ε`
(any `d`, complex amplitude `a`); `lorentzGroup_smul_harmonicWave` (`Λ • A` is the wave of
`Λ • k`, `Λ • ε`), `contDiff_harmonicWave`, `deriv_harmonicWave` (again a `harmonicWave`, amplitude
times `-(I/ℏ) η μ μ k μ`), `harmonicWave_add_smul` (`ε + b • k` is Physlib's `gaugeTransform`,
`ℏ ≠ 0`), `toFieldStrength_eval_harmonicWave` (`Re(-(I/ℏ) a planeWave) (k μ ε ν - k ν ε μ)`),
`toFieldStrength_harmonicWave_add_smul` and `_eq_of_mk_eq` (field strength depends only on the
`PolarizationSpace` class), `sum_deriv_toFieldStrength_eval_harmonicWave` (the divergence
`∑ μ, ∂_ μ F^{μν} = Re((-(I/ℏ))² a planeWave) (⟪k, k⟫ₘ ε ν - ⟪k, ε⟫ₘ k ν)`; reviewers wanted it as
its own lemma, reuse it for the converse) and `isExtrema_harmonicWave` (`⟪k, k⟫ₘ = 0`,
`⟪k, ε⟫ₘ = 0`: Maxwell in vacuum, via Physlib's `isExtrema_iff_toFieldStrength_eval`). Helper in `SpaceTime/PlaneWave.lean`:
`deriv_re_mul_planeWave`. Cites Wikipedia `wikipedia_electromagnetic_wave_equation`
(`#Covariant_form_of_the_homogeneous_wave_equation`). Proof tips: `deriv_clm_comp` is ambiguous
with Mathlib's, write `SpaceTime.deriv_clm_comp`; for real factors use `Complex.re_ofReal_mul` /
`re_mul_ofReal`; `rw [toFieldStrength_eq_sum_basis_eval]` needs `(A := …)` for each side.
Reviewers reject `rfl` for rewriting `⇑(harmonicWave …)` in proofs: use `funext x; simp
[harmonicWave_apply]`.

`HarmonicWave.lean` section F, the converse: `isExtrema_harmonicWave_iff` (`ℏ ≠ 0`, `a ≠ 0`:
Maxwell iff `⟪k, k⟫ₘ • ε = ⟪k, ε⟫ₘ • k`, no `k ≠ 0` needed), `_iff_of_minkowskiProduct_self_eq_zero`
(nonzero null `k`: iff Lorenz condition), `_iff_of_minkowskiProduct_self_ne_zero`
(`ε = (⟪k, ε⟫ₘ / ⟪k, k⟫ₘ) • k`) and `toFieldStrength_harmonicWave_eq_zero_of_isExtrema`
(non-null solutions have zero field strength). Section G: `contDiff_sum_harmonicWave`,
`isExtrema_sum_harmonicWave` (finite sums over `Finset`, via PhyslibFrontier's
`IsExtrema.add` in `Electromagnetism/Dynamics/IsExtrema.lean`, now imported). Helper in
`PlaneWave.lean`: `forall_re_mul_planeWave_eq_zero_iff` (`ℏ ≠ 0`, `k ≠ 0`: the real wave vanishes
everywhere iff `a = 0`). Tips: state `ContDiff` of a sum of potentials with the ascription
`(∑ … : ElectromagneticPotential d)`, otherwise it elaborates as a sum of functions; give
`IsExtrema.add` its `(B := …) (J := 0) (K := 0)` explicitly, else `contDiff_const` makes
`J` the function `fun x => {val := 0}`. Docs: reviewers reject "in both directions" for an iff
(it reads as a wave travelling both ways), and repeating one point twice in the overview.

`HarmonicWave.lean` section H (now imports Physlib's `Vacuum/HarmonicWave.lean` and
`MasslessMomentum/Basic.lean`): `harmonicWaveX_inr_succ` (transverse components of Physlib's
`harmonicWaveX`, API instead of unfolding it), `harmonicWaveX_eq_sum_harmonicWave` (`ℏ ≠ 0`, any
`κ`: sum over `i : Fin d` of `harmonicWave ℏ (masslessMomentum 𝓕.c (ℏ * 𝓕.c * κ) 0)
(-(I * (E₀ i / (c κ))) * exp(-(φ i) I)) (basis (inr i.succ))`) and the Doppler shift
`boostAxis_smul_harmonicWaveX` (`d = 2`: `boostAxis 0 t` divides `κ` and `E₀` by `t²`, phases
unchanged). New `Relativity/LorentzGroup/Boosts/Axis.lean`: `boostAxis_smul_basis_inr_of_ne`
(a boost fixes the other spatial basis vectors). New `Electromagnetism/Kinematics/EMPotential.lean`:
`ElectromagneticPotential.sum_apply` (a `Finset` sum of potentials evaluated at `x`; reviewers
wanted this API rather than an inline `map_sum` with a monoid hom). Tip: for the real part use
`Complex.exp_ofReal_mul_I_re`/`_im` after merging the exponentials into `exp(↑ψ * I)`. Docs: write
the imaginary unit as `I` when `i` is an index. Cites Wikipedia's Relativistic Doppler effect
(`#Relativistic_longitudinal_Doppler_effect`), Classical electromagnetism and special relativity
(`#E_and_B_fields`, for the amplitude scaling; reviewers rejected `#Motion_in_an_arbitrary_direction`
for it), Lorentz transformation (`#Vector_transformations`) and Electromagnetic four-potential.

`Electromagnetism/Vacuum/PlaneWaveExpansion.lean`: `ElectromagneticPotential.planeWaveExpansion
ℏ L s ψ` for a helicity wave function `ψ : orbit (masslessMomentum c E 2) → ℂ`, sign `s : ℤˣ`:
`∑ᶠ k, harmonicWave ℏ k (ψ k) (Λ_k e_x) + harmonicWave ℏ k (s I ψ k) (Λ_k e_y)` with
`Λ_k = toLorentzGroup (L k)` (the real potential of `Λ_k (e_x + i s e_y)`, i.e. of
`circularPolarization c E s` carried to `k`; it should carry `helicityRepresentation (-2 s)`).
Lemmas: `_eq_sum` (finite support), `_eq_harmonicWave_add_of_forall_ne_eq_zero` (only `ψ q` nonzero and `L q = 1`:
the circular wave along z), `contDiff_`, `isExtrema_planeWaveExpansion` (Maxwell, finite
support, via `isExtrema_sum_harmonicWave` over `t ×ˢ univ` with `![ψ, s I ψ]`) and
`_inducedRepresentation_ofTranslation_apply` (any `D`; finite support; new expansion at `x` is
the old at `x - a`). Helpers: `HarmonicWave.lean` `harmonicWave_zero` (zero amplitude) and
`harmonicWave_apply_sub` (translation by `y` multiplies the amplitude `a` by `(planeWave ℏ k y)⁻¹`;
in `HarmonicWave.lean` the letter `a` is the amplitude, so reviewers reject it for a translation);
`StandardLorentzTransformation.lean` `minkowskiProduct_toLorentzGroup_smul`
(`⟪p, toLorentzGroup (L p) • v⟫ₘ = ⟪q, v⟫ₘ`, Lorenz condition carried along the orbit). Tip: in
that proof do not `rw [← L.smul_eq p hp]` on the left side: it also rewrites the `p` in `L p` and
times out; rewrite `toLorentzGroup (L p) • q = p` instead. Docs: there is no `q` in the
photon expansion file; call it "the reference momentum `masslessMomentum c E 2`", and say what
`c` and `E` are in every docstring that uses it. Reviewers reject sentences that define several
letters at once: one short sentence per definition. Helicity: `e_x + i s e_y` has helicity `s`
(usual `exp(-i λ θ)` convention), so the `helicityRepresentation` label is minus twice the helicity.

Photon covariance (`Vacuum/PlaneWaveExpansion.lean` sections D, E): for finitely supported `ψ`,
`toFieldStrength_planeWaveExpansion_inducedRepresentation_ofTranslation` (any `D`; field strength
at `x` is the old at `x - a`), `_ofSL2C` (`hE`, `D = helicityRepresentation c hE (-2 s)`: field
strength at `x` is `toLorentzGroup A •` the old at `(toLorentzGroup A)⁻¹ • x`) and the general
`toFieldStrength_planeWaveExpansion_inducedRepresentation` (via `ofTranslation_mul_ofSL2C`). The
`_ofSL2C` proof reindexes the sum by `MulAction.toPerm`, uses `toFieldStrength_equivariant`, then per
term `Λ Λ_{L k} = Λ_{L (Λ k)} Λ_W` from `lorentz_eq_mul_wignerElement`, then the per-momentum
lemma `HarmonicWave.lean` section I
`toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul` (any `Λ` with `Λ q = p`: the
field strength of the circular wave with polarizations `Λ Λ_A e_x`, `Λ Λ_A e_y` is that with
`Λ e_x`, `Λ e_y` and amplitude `helicityPhase A ^ (-2 s) * a`; reviewers rejected it inline in the
covariance proof; HarmonicWave.lean now imports `AxialRotation.lean`). Helpers:
`AxialRotation.lean` `exists_toLorentzGroup_smul_eq_axialRotation_helicityPhase_smul_add` (on
Lorenz-condition `ε`, `Λ_A ε = Λ_{axialRotation (helicityPhase A)} ε + b q`) and its forms on
`e_x`, `e_y` after any `Λ`, `exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq` /
`_one_eq` (reviewers rejected a local `have` for the linearity of `Λ •`);
`WignerElement.lean` `toLorentzGroup_lorentz_smul_toLorentzGroup_smul` (the Wigner factorization
on four-vectors); `StandardLorentzTransformation.lean` `toLorentzGroup_smul_eq`
(`toLorentzGroup (L p) • q = p`, reuse it); `HarmonicWave.lean` `differentiable_harmonicWave`,
`differentiable_harmonicWave_add_harmonicWave`, `lorentzGroup_smul_harmonicWave_add_harmonicWave`
(reviewers rejected these as local `have`s), `toFieldStrength_harmonicWave_apply_sub`, section I
`harmonicWave_add_harmonicWave_eq_zpow_mul` (rotating `ε₁, ε₂` in their plane by the angle of
`w²` multiplies the circular wave's amplitude by `w ^ (-2 s)`; exact, needs only `s² = 1`); new
`Electromagnetism/Kinematics/FieldStrength.lean` (`toFieldStrength_zero`, `toFieldStrength_sum`
for differentiable potentials; cites Wikipedia Electromagnetic tensor `#Definition`);
`InducedRepresentation.lean` `inducedRepresentation_apply_eq_zero_iff`,
`support_inducedRepresentation` (preimage under `g⁻¹`), `finite_support_inducedRepresentation`,
`support_inducedRepresentation_ofTranslation`;
`TranslationPhase.lean` `coe_translationPhase_ofTranslation` (`= (planeWave ℏ p a)⁻¹`). Tips: in
this file `smul_add` is ambiguous (use `_root_.smul_add`); `Differentiable` of a sum of two
harmonic waves is `(differentiable_harmonicWave …).add (…)` by defeq; in `conv_lhs => rw [h]` with
`h : A = … ofSL2C A …` to avoid rewriting `A` inside the Wigner element.

Independence of the choice of standard transformations: `InducedRepresentation.lean` section D,
`inducedRepresentationEquiv ℏ L D L'` (a Mathlib `Representation.Equiv` from the induced
representation of `L` to that of `L'`, `ψ k ↦ D ((L' k)⁻¹ * L k) (ψ k)`; `_apply` is `rfl`),
`_apply_of_apply_eq`, `_self` (= `refl`), `_symm` (`rfl`, the swapped choices), `_trans`,
`norm_inducedRepresentationEquiv_apply`, `support_inducedRepresentationEquiv`.
`StandardLorentzTransformation.lean`: `ext` (section A, beside the structure; reviewers want it
there), section C `inv_mul_mem_comap_stabilizer`, `mulRight_inv_mul` (any two choices differ by
`mulRight`), `inv_mul_mul_wignerElement` (Wigner elements of two choices),
`representation_inv_mul_self_apply` and
`representation_inv_mul_apply_inv_mul_apply` (spin-frame turns `D ((L' p)⁻¹ * L p)`
compose; reviewers rejected repeating the `map_one`/`group` block, reuse these). Proof tips: build
with `Representation.Equiv.mk`; in its intertwining goal `ext ψ k` gets stuck on metavariables, use
`refine LinearMap.ext fun ψ => funext fun k => ?_`; `group` closes the `SL(2, ℂ)` identities.
The intertwining is `inducedRepresentation_mulRight` with `R p = (L p)⁻¹ * L' p`, rewritten by
`mulRight_inv_mul` and `simp only [mul_inv_rev, inv_inv]` (reviewers rejected re-proving it).

Linearity and injectivity of the plane-wave expansions: `SpaceTime/PlaneWave.lean` section D,
`planeWave_injective` (`ℏ ≠ 0`, via `deriv_planeWave` at `0`), `linearIndependent_planeWave`
(Mathlib's `linearIndependent_monoidHom` on `Multiplicative (SpaceTime d)`, moved to
`SpaceTime d → ℂ` by `LinearMap.funLeft`) and `forall_sum_planeWave_smul_eq_zero_iff`
(amplitudes in any complex vector space, injective momentum family; via
`Module.forall_dual_apply_eq_zero_iff`). Scalar (`Poincare/PlaneWaveExpansion.lean`) and Dirac
(`MomentumSpaceSolutions/PlaneWaveExpansion.lean`): `planeWaveExpansion_add`, `_sub` (finite
supports), `_smul` (complex, any `ψ`, via Mathlib's `smul_finsum`), and section D
`planeWaveExpansion_eq_zero_iff`, `planeWaveExpansion_inj` (`ℏ ≠ 0`, finite supports: the
wave function is determined by its field). Photon (`Vacuum/PlaneWaveExpansion.lean`):
`planeWaveExpansion_add` and `planeWaveExpansion_smul` (real `r`, any `ψ`; the potential
is only real-linear), via the new `HarmonicWave.lean` `harmonicWave_add` (amplitudes) and
`harmonicWave_ofReal_mul`. Photon injectivity (`Vacuum/PlaneWaveExpansion.lean` section F, `E > 0`,
`ℏ ≠ 0`, finite supports): `planeWaveExpansion_eq_zero_iff`, `planeWaveExpansion_inj`, via
`planeWaveExpansion_sub` and `planeWaveExpansion_apply_apply` (component `μ` is
`Re(∑ k ∈ t, ψ k * ((L k e_x) μ + s I (L k e_y) μ) * planeWave ℏ k x)`); helpers
`HarmonicWave.lean` `harmonicWave_apply_apply`, `PlaneWave.lean` `planeWave_neg` (conjugate) and
`forall_re_sum_mul_planeWave_eq_zero_iff` (real part of a finite superposition, injective momenta,
no two opposite; via `forall_sum_planeWave_smul_eq_zero_iff` on `s.disjSum s`), and
`Restricted/Basic.lean` `ne_neg_of_mem_orbit` (no two momenta of a positive-energy, non-spacelike
orbit are opposite; reviewers rejected this as a local `have`; its proof uses the new
`Vector/Basic.lean` `timeComponent_neg`, since reviewers reject `rw [timeComponent]`). Docs: `∀ i j, k i ≠ -k j` also
covers `i = j` (no zero momentum), so reviewers reject "no two opposite": write "no four-momentum
is minus any of them, itself included". Tips: in the
photon file `neg_apply`/`zero_apply` resolve to the potential's; write `Lorentz.Vector.neg_apply`;
a Lorentz vector's component as a linear map is Physlib's `coordCLM` (for `map_sum`); `⟪-k, x⟫ₘ`
unfolds with `map_neg, _root_.neg_apply`.
Tips: `_add` is `planeWaveExpansion_def` plus Mathlib's `finsum_add_distrib`
(finite summand supports from `hψ`, `hφ`); reviewers rejected a support-union block over
`(hψ.union hφ).toFinset` repeated across lemmas. `_sub` follows from `_add` and `_smul` with
`-1` (`neg_one_smul`, `Function.support_const_smul_subset`); `ElectromagneticPotential` has only `SMul ℝ` (no `Module`), so Mathlib's `smul_finsum` does
not apply; the photon `_smul` splits `r = 0` and, for `r ≠ 0`, pushes `A ↦ r • A` (an `AddEquiv`
built inline) through `∑ᶠ` with `AddEquiv.map_finsum` (no support hypothesis).

`ContinuousSpinRep.lean`: `continuousSpinRepresentationEquiv` multiplies by `u ^ k` to shift
the label by `2 * k`, preserving pointwise modulus. `nonempty_continuousSpinRepresentation_equiv_iff`
classifies the labels at fixed radius by parity using the lifted rotation by `2 π`.
`neg_one_zpow_eq_of_continuousSpinRepresentation_equiv` isolates preservation of this sign.

Continuous spin on `L²`: `ContinuousSpinRep.lean` section E (any measure `ν : Measure Circle` with
`[ν.IsMulLeftInvariant]`, e.g. Mathlib's `Measure.haar`, which is finite and `NeZero`; `Circle`
gets `MeasurableSpace`/`BorelSpace` from `Mathlib.MeasureTheory.Group.Circle`):
`continuousSpinRepresentation_ae_eq`, `aestronglyMeasurable_…`, `eLpNorm_…`, `memLp_…` (via
`measurePreserving_mul_left`), and the same four for `continuousSpinRepresentationEquiv` (no
invariance needed). New `MasslessMomentum/ContinuousSpinL2Rep.lean` (the name
`ContinuousSpinUnitaryRep` would push the root import line past 100 characters):
`continuousSpinL2Representation c hE μ n ν : Representation ℂ H (Lp ℂ 2 ν)`, `_apply` (`rfl`),
`coeFn_…` (a.e.), `coeFn_…_nullRotation`, `coeFn_…_axialRotation`, `_axialRotation_neg_one`
(`= (-1) ^ n • f` in `L²`), `_zero_nullRotation` (`= 1`), `norm_…`, `inner_…`;
`continuousSpinL2RepresentationEquiv c ν hE μ n k` (inverse is the function-level equivalence for
`-k` from label `n + 2 k`), `_apply`, `coeFn_…`, `norm_…`;
`neg_one_zpow_eq_of_continuousSpinL2Representation_equiv` and
`nonempty_continuousSpinL2Representation_equiv_iff` (`[IsFiniteMeasure ν] [NeZero ν]`, using the
nonzero state `Lp.const 2 ν 1`, `Lp.norm_const`, `measureReal_univ_pos`). Tips: the parity step
is `rw [neg_one_zpow_eq_ite, …] at h; rw [Int.even_sub]; split_ifs at h <;> norm_num at h <;>
tauto` (`Int.coe_negOnePow` gives a natural power, not `zpow`); in the intertwining proof of a
`Representation.Equiv.mk`, `simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
Function.comp_apply]` then `MemLp.toLp_congr` and `filter_upwards` with both a.e. equalities.

Continuous-spin one-particle states: `ContinuousSpinL2Rep.lean` section E
`continuous_continuousSpinL2Representation_apply` (`[IsFiniteMeasure ν]`: joint continuity in
the little-group element and the state, as `inducedUnitaryRepresentation` needs; the action is
written as Mathlib's `ContinuousLinearMap.holderL` (`L∞ × L² → L²`, `lsmul`) of
`ContinuousMap.toLp ⊤` of the curried phase and `DomMulAct.mk (w⁻¹ ^ 2) • f`, whose continuity is
Mathlib's `Lp.instContinuousSMulDomMulAct`; it needs a local `Fact ((2 : ℝ≥0∞) ≠ ⊤)`).
`HelicityPhase.lean` `continuous_helicityPhase` (+ unit check). New
`Poincare/InducedUnitaryRepresentationContinuousSpin.lean`:
`ISL2C.inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν` on `Lp (Lp ℂ 2 ν) 2 μ₀`
(`lightFrontBoost`, `masslessOrbitMeasure`), `coeFn_…`, `_ofTranslation`, `_eq_smul` (upper
triangular Lorentz part: the same `axialRotation w` at almost every momentum),
`_ofSL2C_rotationAxis_two` (axial rotation of `Circle.exp (θ / 2)`), `_rotationAxis_two_two_pi`
(`(-1) ^ n • f`), `_ofSL2C_boostAxis_two`, `norm_…`, `inner_…`. Tip: after
`rw [hk, inducedRepresentation_apply]; congr 2` the goal is `D ⟨W, _⟩ = D A`; close with
`refine congrArg _ (Subtype.ext ?_)` then the Wigner lemma (`Subtype.ext h` directly fails to
unify). Docs: reviewers want the integer label `n` named in every docstring that uses it, and
long conditions (upper triangular `g` with entry `r * w`) split into short sentences.

`Vector/Basic.lean` supplies Borel instances. `MassShell/OnShellMomentum.lean`:
`onShellMomentum q p = (√(‖p‖² + ⟪q, q⟫ₘ), p)` (defined on all spatial momenta; only
`⟪q, q⟫ₘ` matters), with the spatial Jacobian of a restricted `Λ` shared by the massive and
massless shells (hypotheses `0 ≤ ⟪q, q⟫ₘ`, pointwise `0 < ‖p‖² + ⟪q, q⟫ₘ`):
`det_fderiv_spatialPart_smul_onShellMomentum` (final over initial energy, via the augmented
matrix `mul_fromBlocks_fderiv_onShellMomentum`), `onShellMomentum_spatialPart_smul`,
`injOn_spatialPart_smul_onShellMomentum`, and the change of variables
`setLIntegral_image_spatialPart_smul_onShellMomentum` (`d³p / (2 p⁰)` invariant on any measurable
set avoiding the cone tip). Reuse it for any new orbit measure. `MassiveOrbitEquiv.lean`:
`massiveOrbitEquiv hm ht : P ≃ᵐ orbit` (its value is `onShellMomentum`,
`massiveOrbitEquiv_apply_val`); its Jacobian lemmas moved to `OnShellMomentum.lean` in
general form, and its section B keeps the global massive-shell facts
(`differentiable_massiveOrbitEquiv_val`, `bijective_spatialPart_smul_massiveOrbitEquiv`, …).
`MassiveOrbitMeasure.lean` / `MasslessOrbitMeasure.lean`: `massiveOrbitMeasure hm ht`
(`d³p / (2 p⁰)`) and `masslessOrbitMeasure hm ht` (`⟪q, q⟫ₘ = 0`, `0 < q⁰`; `d³p / (2 ‖p‖)` on
`{p // p ≠ 0}` via `Measure.comap Subtype.val`, then mapped by `masslessOrbitEquiv`, in
`MasslessOrbitEquiv.lean`), each with `SigmaFinite`, `NeZero` and `SMulInvariantMeasure`
instances; the invariance proofs only compute the image set and apply the change of variables.
`Restricted/Basic.lean`: `measurable_smul_orbit`, `timeComponent_pos_of_mem_orbit` (positive
energy is kept on non-spacelike orbits). Tips: for the subtype embedding write
`MeasurableEmbedding (Subtype.val : {p : P // p ≠ 0} → P) := .subtypeVal (measurableSet_singleton
0).compl` (without the ascription `comap_apply` fails to rewrite); do not `let e := …` before
rewriting with the measure's `_apply` lemma (the rewritten goal mentions the unfolded name);
`fderiv_fun_comp` (not `fderiv_comp'`) for pointwise component derivatives.

`Poincare/StandardBoost.lean`: `ISL2C.standardBoost c hm` (`0 < m`), an explicit
`StandardLorentzTransformation (restMomentum c m)`: on `massShell c m` the matrix
`(√⟪p + q, p + q⟫ₘ)⁻¹ • ∑ μ, (p + q) μ • (pauliSelfAdjoint' μ).1` (`q` the rest momentum, i.e.
`(P + m c) / √(2 m c (p⁰ + m c))`, the positive square root of `P / (m c)`), `1` off the shell.
Lemmas: `coe_standardBoost`, `standardBoost_of_notMem`, `conjTranspose_standardBoost`
(Hermitian, a pure boost), `standardBoost_restMomentum` (`= 1`), `mul_standardBoost_mul_inv`
(an `SU(2)` element `R` conjugates `L p` into `L (toLorentzGroup R • p)`) and
`wignerElement_standardBoost` (Wigner element of any `g` with rotation Lorentz part is
`g.lorentz`). Helpers: `PauliMatrices/SelfAdjoint.lean` section C (components
`Fin 1 ⊕ Fin 3 → ℝ`, since that file may not import `Lorentz.Vector`):
`sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix`. New `PauliMatrices/Basic.lean` (mirrors
Physlib's file defining `vectorMatrix`; reviewers want lemmas that mention only `σ` and
`vectorMatrix`, not `pauliSelfAdjoint'`, there): `vectorMatrix_zero`,
`sum_pauliMatrix_eq_smul_one_add_vectorMatrix` (use Physlib's `vectorMatrix_sq` for the square,
reviewers rejected a restatement). New
`Tensors/RealTensor/Vector/PauliMatrix.lean` (namespace `Lorentz.Vector`, `v : Vector 3`, with
`⟪v, v⟫ₘ` and `v.timeComponent`; reviewers rejected raw component sums, and rejected these in
`SL2C/Basic.lean` and in the `SL2C` namespace since they never mention `SL(2, ℂ)`):
`conjTranspose_sum_pauliSelfAdjoint'` (Hermitian), `sum_pauliSelfAdjoint'_injective`,
Cayley–Hamilton `sum_pauliSelfAdjoint'_mul_self`, `det_sum_pauliSelfAdjoint'` (`= ⟪v, v⟫ₘ`, via
`mul_adjugate`) and `det_inv_sqrt_smul_sum_pauliSelfAdjoint'` (`0 < ⟪v, v⟫ₘ`). Reviewers reject
unfolding `vectorMatrix` or `timeComponent` in proofs: use `vectorMatrix_zero` and
`timeComponent_eq_apply_inl_zero`. `RestMomentum.lean` section B
`minkowskiProduct_add_restMomentum_self` (`= 2 m c (p⁰ + m c)`), `_pos`; section C (the matrix of
the boost from rest) `sum_restMomentum_smul_pauliSelfAdjoint'` (`= (m c) • 1`),
`sum_add_restMomentum_smul_pauliSelfAdjoint'` (`X = P + m c`) and
`sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self` (`X * X = 2 (p⁰ + m c) P`) and
`inv_sqrt_smul_sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self` (`B * B = (m c)⁻¹ • P` for
`B = X / √⟪p + q, p + q⟫ₘ`; reviewers wanted `smul_eq` to be only a few rewrites, so all the
algebra is in these lemmas). Tip: after `match_scalars` the casts are `algebraMap ℝ ℂ`, and
`field_simp` ignores `(m : ℂ) ≠ 0` until `simp only [Complex.coe_algebraMap]`. Cites Steane §III eqs. (38), (41)
(ar5iv `#S3.E38`, `#S3.E41`) and Weinberg QFT 1 §2.5 (`weinberg1995_qft1`). Bekaert–Boulanger §1.1
does not write four-vectors as Hermitian matrices (the old `SL2C/Basic.lean` citation of it for that
is doubtful). Proof tips: build `SL(2, ℂ)` values with `Matrix.SpecialLinearGroup.mk M h`, not
`⟨M, h⟩` (inside `dite` the anonymous constructor gives a subtype-typed branch and `rw`/`dif_pos`
fail); `dif_pos` is deprecated, use `simp only [standardBoost, hp, ↓reduceDIte]`; for `SL`
equalities use `refine Subtype.ext ?_` (not `ext1`, which goes to entries with ill-typed coercions);
scalar algebra with `match_scalars`, `field_simp`, `linear_combination` after `generalize`-ing the
square root.

`Poincare/LightFrontBoost.lean`: `ISL2C.lightFrontBoost c hE` (`0 < E`), an explicit
`StandardLorentzTransformation (masslessMomentum c E 2)`: for `0 < p⁰ + p_z` the upper triangular
`!![s⁻¹, w / s; 0, s]`, `s = √(c (p⁰ + p_z) / (2 E))`, `w = (-p_x + p_y I) c / (2 E)` (the second
column is the spinor of `p`, by `toLorentzGroup_smul_masslessMomentum`); else for `0 < p⁰` (on the
shell: the ray along `-z`) `!![0, s; -s⁻¹, 0]`, `s = √(c p⁰ / E)`; else `1`. Lemmas:
`coe_lightFrontBoost`, `coe_lightFrontBoost_of_nonpos`, `lightFrontBoost_eq_one_of_nonpos_of_nonpos`,
`continuousOn_coe_lightFrontBoost` (on `{p | 0 < p⁰ + p_z}`),
`lightFrontBoost_toLorentzGroup_smul_masslessMomentum` (an upper triangular `A` with positive real
`A.1 1 1` is the light-front boost at `toLorentzGroup A • q`: uniqueness),
`lightFrontBoost_masslessMomentum_self` (`= 1`), `wignerElement_lightFrontBoost` (Wigner element
of a light-front boost is `1` where `0 < p⁰ + p_z`) and `_ofSL2C_boostAxis_two` (`t > 0`).
Physlib's convention makes light-front boosts upper (Polyzou et al., arXiv:1208.5840, lower)
triangular. Cites `polyzou2012_spin` (ar5iv `#S4.E64`, `#S5.E123`; `#S5.SS3` has no anchor).
Helpers (reviewers wanted them split out of `smul_eq` and the uniqueness proof):
`MasslessMomentum/Basic.lean` `toLorentzGroup_smul_masslessMomentum_eq_iff` (light-front form:
`A` moves `q` to `p` iff `2 (E/c) ‖A.1 1 1‖² = p⁰ + p_z`, `2 (E/c) ‖A.1 0 1‖² = p⁰ - p_z` and
`2 (E/c) A.1 0 1 * star (A.1 1 1) = -p_x + p_y I`; reuse it for any explicit standard
transformation), `toLorentzGroup_smul_masslessMomentum_eq_of_add_pos` / `_of_add_nonpos` (the
explicit second columns `(w / s, s)` and `(√(c p⁰ / E), 0)` give back `p`; `smul_eq` is just
these two, as reviewers want definitions' proofs to be a few rewrites);
`MassShell/Basic.lean` section C `apply_inl_zero_sq_eq_sum_sq_of_mem_massShell_zero`
(`(p⁰)² = ∑ i, (p^i)²`) and `apply_inr_eq_of_mem_massShell_zero_of_add_nonpos` (any `d`, axis
`i`: `p⁰ + p^i ≤ 0` forces the ray along `-e_i`), each with an `_isDimensionallyCorrect` lemma.
`WignerElement.lean`: `wignerElement_eq_one_iff` (`= 1` iff `L (g • p) = g.lorentz * L p`);
reviewers reject `rw [wignerElement]` outside that file, use this or `lorentz_eq_mul_wignerElement`.
Docs: one fact per sentence ("Here it is …. `c` is the speed of light."), and describe a boost
parameter physically (`boostAxis 2 t` is `diag(t, t⁻¹)`, rapidity `2 log t`).
Proof tips: `split_ifs` discharges the impossible branch from hypotheses in context; coordinates
are continuous via `(Vector.coordCLM _).continuous`.

Regularity of the explicit standard transformations (for the coming `L²` spaces):
`MassShell/Basic.lean` `measurableSet_massShell` (with unit check); `StandardBoost.lean` section D
`continuousOn_coe_standardBoost` (on `massShell c m`) and `measurable_coe_standardBoost` (on all
of `Vector 3`, via `ContinuousOn.measurable_piecewise`); `LightFrontBoost.lean`
`measurable_coe_lightFrontBoost` (all three branches; after rewriting the function as nested `if`s
of explicit matrices, `fun_prop` proves each branch measurable, with the coordinate maps
`(Vector.coordCLM μ).continuous.measurable` as a local `have`); `MasslessOrbitMeasure.lean`
`masslessOrbitMeasure_setOf_add_nonpos` (any axis `i`: `{k | k⁰ + k^i ≤ 0}` has measure zero; the
spatial momenta lie in the hyperplane `ker (EuclideanSpace.projₗ (i + 1))`, null by
`Measure.addHaar_submodule`) and `ae_masslessOrbitMeasure_add_pos`. `WignerElement.lean` `measurable_coe_wignerElement` (measurable
matrices `(L p).1` give a measurable Wigner element matrix for each `g`; proved entrywise with
`Matrix.measurable_iff`; at the time `Matrix` had no `SecondCountableTopology` instance, so
`Continuous.measurable2` with matrix products failed; the ForMathlib instances now exist). Matrices get their measurable space from
`Mathlib.Analysis.Matrix.MeasurableSpace`. Tips: the coercion of an orbit element is
`(k : Vector 3)`; `k.val μ` elaborates as Physlib's `Vector.val` and does not match;
`continuous_finset_sum` is now `continuous_finsetSum`, `measurable_subtype_coe` is
`measurable_subtypeVal`.

`Poincare/InducedUnitaryRepresentation.lean`: `ISL2C.inducedUnitaryRepresentation ℏ L hL D hD hD' μ
: Representation ℂ ISL2C (Lp E 2 μ)` (the one-particle Hilbert space; `E` an inner-product spin
space, `μ` any `SMulInvariantMeasure (restricted 3)` measure on the orbit, `hL : Measurable fun p
=> (L p).1`, `hD : Continuous fun x : H × E => D x.1 x.2` (joint continuity on the lifted little
group `H`, with Mathlib's subspace topology from `Matrix.SpecialLinearGroup`), `hD'` unitary).
Lemmas: `_apply` (`rfl`, the `toLp` of the transformed representative),
`coeFn_inducedUnitaryRepresentation` (a.e. the induced representation), `_ofTranslation`
(a.e. the plane-wave phase), `norm_…` and `inner_…` (unitary; via a `LinearIsometry` and
`inner_map_map`). `InducedRepresentation.lean` section F: `inducedRepresentation_ae_eq`,
`aestronglyMeasurable_inducedRepresentation`, `eLpNorm_inducedRepresentation` (any exponent),
`memLp_inducedRepresentation` (all via `measurePreserving_smul` and `MemLp.congr_norm`). Helpers:
`Restricted/Basic.lean` a `MeasurableConstSMul (restricted d) (orbit q)` instance (needed by
`measurePreserving_smul`); `TranslationPhase.lean` `continuous_translationPhase` (+ unit check);
`StandardLorentzTransformation.lean` section D `aestronglyMeasurable_wignerElement`
(its proof turns measurable matrices into an `AEStronglyMeasurable` little-group family via
`Topology.IsEmbedding.aestronglyMeasurable_comp_iff` and `SpecialLinearGroup.isClosedEmbedding_val`;
reviewers once rejected this as a separate lemma in `SL2C/Basic.lean` while it was single-use;
now that four lemmas use it, it is the public
`SL2C.aestronglyMeasurable_comap_stabilizer_of_measurable_coe` in `SL2C/Basic.lean`). Tips:
`eLpNorm_norm`, `eLpNorm_congr_norm_ae` and `eLpNorm_comp_measurePreserving` need
`AEStronglyMeasurable` hypotheses; for membership use `MemLp.congr_norm`,
`MemLp.comp_measurePreserving` and `MemLp.aestronglyMeasurable`; `Matrix` gets
`PseudoMetrizableSpace`/`SecondCountableTopology` from the ForMathlib
`Topology/Algebra/Group/Matrix.lean` instances (reviewers rejected local `inferInstanceAs` copies); `AEStronglyMeasurable.comp_measurePreserving` on `inducedRepresentation`
times out unless the function is first rewritten (`funext inducedRepresentation_apply`) as
`F ∘ (Λ • ·)`; `filter_upwards […] with k hk` must be on one line.

`Poincare/InducedUnitaryRepresentationEquiv.lean`: `ISL2C.inducedUnitaryRepresentationEquiv ℏ L hL
D hD hD' μ L' hL'`, the `Representation.Equiv` between the unitary induced representations of two
measurable choices (`toLp` of `inducedRepresentationEquiv`); `_apply` (`rfl`), `coeFn_…` (a.e.),
`_symm` (`rfl`, swapped choices), `norm_…`, `inner_…`, `_self` (= `refl`), `_trans`. Helpers:
`StandardLorentzTransformation.lean` section D `measurable_coe_inv_mul`, `aestronglyMeasurable_inv_mul`
(both share the embedding argument through the public helper
`Lorentz.SL2C.aestronglyMeasurable_comap_stabilizer_of_measurable_coe`, also used by
`aestronglyMeasurable_wignerElement`);
`InducedRepresentation.lean` section G (no invariant measure needed, so a separate `section`
to avoid the unused-instance linter): `inducedRepresentationEquiv_ae_eq`,
`aestronglyMeasurable_…`, `eLpNorm_…`, `memLp_inducedRepresentationEquiv`. Tips: in
`Representation.Equiv.mk` write the intertwining as `fun g => by refine LinearMap.ext fun f => ?_`
(a term-mode `LinearMap.ext fun f => by …` gets stuck on metavariables);
`IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v`; give `_apply` lemmas explicit
arguments when several instances of the equivalence occur in one goal.

`HelicityRep.lean`: `continuous_helicityRepresentation_apply` (joint continuity).
`Poincare/InducedUnitaryRepresentationHelicity.lean`: the massless helicity action on L² with
`lightFrontBoost` and `masslessOrbitMeasure`, a.e. phase formula, translations and unitarity.

The overview and action lemma identify the light-front boosts as the standard Lorentz transformations.

`Poincare/InducedUnitaryRepresentationSpinZero.lean`: massive scalar L² action using
`standardBoost` and `massiveOrbitMeasure`, a.e. formulas for the full group, momentum relabeling
by Lorentz transformations and the translation phase. The action preserves norms and inner products.

`MassShell/RestMomentum/` is now a directory (the old `RestMomentum.lean` moved unchanged to
`RestMomentum/Basic.lean`). `RestMomentum/SpinOneHalfRep.lean`: `spinOneHalfRepresentation c m`,
the lifted little group of `restMomentum c m` acting on the Hilbert space
`EuclideanSpace ℂ (Fin 2)` by `Matrix.toEuclideanCLM A.1.1` (no mass hypothesis in the definition);
`_apply`, `ofLp_…_apply` (`mulVec`), `ofLp_…_apply_eq_rep` (Physlib's `LeftHandedWeyl.rep`, `rfl`),
`continuous_…_apply`, `norm_…`/`inner_…` (`m ≠ 0`, via Mathlib's `Unitary.map_mem` and
`ContinuousLinearMap.norm_map_of_mem_unitary`), spin up/down along z
(`…_rotationAxis_two_single_zero`/`_one`: phases `exp(∓ I θ / 2)`), `…_rotationAxis_two_pi`
(`= -v`) and `isIrreducible_spinOneHalfRepresentation`. `Poincare/InducedUnitaryRepresentationSpinOneHalf.lean`:
the induced L² action with `standardBoost` and `massiveOrbitMeasure`, the a.e. formula with the
Wigner matrix, translations, rotations `R ∈ SU(2)` act by `R` on the spin at
`toRestrictedLorentzGroup R⁻¹ • k` (`…_ofSL2C_of_mem`, via `wignerElement_standardBoost`), the
rotation by `2 π` is `-1` on the whole Hilbert space, norm and inner product. Proof tips:
`Continuous (fun x => D x.1 x.2)` times out if Lean must unfold `D`; compose
`Matrix.continuous_uncurry_toEuclideanCLM` (as a `have` on `Matrix × EuclideanSpace`) with the
coordinate map and finish with `.congr` and the `_apply` lemma; to replace `w` in
`⟨w, h⟩ : H` use `exact congrArg (fun A : SL(2, ℂ) => …) hW` (`rw`/`simp` fail on the motive).

Massless helicity classification: `Mathematics/ForMathlib/Analysis/SpecialFunctions/Complex/Circle.lean`
`Circle.exists_eq_zpow_of_continuous` (continuous `Circle →* Circle` is `w ↦ w ^ n`; lift through
the covering `Circle.isCoveringMap_exp` with Mathlib's `existsUnique_continuousMap_lifts`, additivity
by uniqueness of lifts, then `map_real_smul`; `ℝ` needs `Mathlib.Topology.Algebra.Module.LocallyConvex`
for `LocallyPathConnectedSpace`). `AxialRotation.lean`: `continuous_axialRotation` (+ unit check;
file now imports `Mathlib.Topology.Algebra.Group.Matrix`). `HelicityRep.lean` section D:
`existsUnique_eq_helicityRepresentation` (`D` on `ℂ` with `Continuous fun A => D A 1`, unitary,
trivial on null rotations) and `exists_eq_helicityRepresentation_iff`. Tips: build `Circle` values
with `{ val := …, property := mem_sphere_zero_iff_norm.2 _ }` through a local `f` and `hf : (f w : ℂ)
= … := rfl` (an anonymous `⟨x, h⟩` inside a `MonoidHom` breaks `rw` with ill-typed terms); `map_one`
does not rewrite `D 1 v`, use `D.map_one` then `one_apply_eq_self`.

Upper triangular transformations in the light-front frame: `WignerElement.lean`
`wignerElement_eq_iff` (`= W` iff `L (g p) = g.lorentz * L p * W⁻¹`; use it instead of unfolding
`wignerElement`). `LightFrontBoost.lean` (now imports `AxialRotation.lean`) section C:
`wignerElement_lightFrontBoost_eq_axialRotation` (`g.lorentz.1 1 0 = 0`,
`g.lorentz.1 1 1 = r * w`, `0 < r`, `w : Circle`: Wigner element is `axialRotation w` where
`0 < p⁰ + p_z`); `wignerElement_lightFrontBoost` is now its `w = 1` case;
`wignerElement_lightFrontBoost_ofSL2C_rotationAxis_two` (`= rotationAxis 2 θ`). Entry lemmas in
`SL2C/RotationAxis.lean`: `coe_rotationAxis_two_one_zero` (`= 0`), `coe_rotationAxis_two_one_one`
(`= exp((θ / 2) I)`; reviewers rejected repeating its `Complex.ext` proof).
`InducedUnitaryRepresentationHelicity.lean` section B: `_eq_zpow_mul` (a.e. phase `w ^ n` times the
translation phase), `_ofSL2C_rotationAxis_two` (`exp(i n θ / 2)`), `_rotationAxis_two_two_pi`
(`= (-1) ^ n • f` in `L²`), `_ofSL2C_boostAxis_two` (pure relabelling). The a.e. condition at the
pulled-back momentum comes from `(measurePreserving_smul _ μ).quasiMeasurePreserving.ae
(ae_masslessOrbitMeasure_add_pos _ _ 2)`. Tips: a `let p := …` in a statement blocks `rw` on the
`have` it becomes; state formulas without `let`, or `dsimp only at hk` first.

Lorentz covariance of the Pauli–Lubanski vector: `PauliLubanski.lean` section G.
`minkowskiProduct_sum_smul_pauliLubanski_mulVec` (`⟪w, (∑ μ, (η μ μ * u μ) • W^μ(p)) v⟫ₘ` is
`Vector.basis.det (Sum.elim (fun _ => u) ![p, w, v])`, the Levi-Civita form `ε_{0123} = 1`),
`sum_smul_val_pauliLubanski_lorentzGroup_smul` (contracted form: at `Λ • p`, `Λ • u` it is
`det Λ • Λ (…) Λ⁻¹`, any `Λ`), `val_pauliLubanski_lorentzGroup_smul`
(`W^μ(Λ p) = det Λ • ∑ ν, Λ μ ν • Λ W^ν(p) Λ⁻¹`, pseudovector), `_of_isProper`, the inverse
form `mul_val_pauliLubanski_mul_inv` (`Λ W^ν(p) Λ⁻¹ = det Λ • ∑ μ, (Λ⁻¹) ν μ • W^μ(Λ p)`) and
its little-group case `mul_val_pauliLubanski_mul_inv_of_smul_eq` (`Λ • p = p`). Helpers in
`Vector/Representation.lean` section B: `det_rep` (`LinearMap.det (rep Λ) = Λ.1.det`) and
`basis_det_lorentzGroup_smul` (via Mathlib's `Basis.det_comp`). Cites Wikipedia Determinant
(`wikipedia_determinant`, `#Determinant_of_an_endomorphism`). Proof tips: the 4×4 determinant
over `Fin 1 ⊕ Fin 3` expands with `← Matrix.det_reindex_self finSumFinEquiv`, then
`simp only [det_succ_row_zero, Fin.sum_univ_succ, det_unique]` and `rfl` facts for
`finSumFinEquiv.symm 0..3`; matrices are equal once their `⟪w, ⟨M *ᵥ v⟩⟫ₘ` agree
(`Matrix.ext_iff_mulVec`, `Vector.mk.inj`, `minkowskiProduct_eq_zero_forall_iff`); inside
`namespace lorentzAlgebra`, write `Lorentz.Vector.basis` (bare `basis` is the algebra's basis).

`Relativity/LorentzAlgebra/PauliLubanskiSquare.lean`: `lorentzAlgebra.pauliLubanskiSquare ρ p =
∑ μ, η μ μ • (ρ W^μ * ρ W^μ)` for any `ρ : lorentzAlgebra →ₗ⁅ℝ⁆ A` (`A` a real associative
algebra; needs `attribute [local instance 100] LieRing.ofAssociativeRing` and
`LieAlgebra.ofAssociativeAlgebra`, which are no longer global in Mathlib). Lemmas: `_eq`
(`W⁰² - ∑ W^i²`), `_smul` (`a ^ 2`), `_restMomentum` (`-(m c)² ∑ ρ(J_i)²`; real generators, so
spin `s` gives `+(m c)² s(s+1)`), `_masslessMomentum` (only `J₀ + K₁`, `J₁ - K₀`). Defining
representation `LieSubalgebra.incl lorentzAlgebra`: `_incl_mulVec` (`W² v = 2⟪p,p⟫ v - 2⟪p,v⟫ p`,
brute force `ext; fin_cases; simp; ring`), `_incl_mulVec_self` (spin zero along `p`),
`_of_mem_massShell` (spin one: `2 (m c)²` on `⟪p, v⟫ = 0`), the null cases, and
`_incl_lorentzGroup_smul` (conjugation by `Λ`, from the formula and `minkowskiProduct_invariant`).
Docs: reviewers reject `i` as both an index and the imaginary unit (write "the imaginary unit",
index `j`), want `ρ` introduced in each docstring, and want the exact scalar factor (`-(E / c)²`).

`Relativity/LorentzAlgebra/LeftHandedWeylRepresentation.lean`:
`lorentzAlgebra.leftHandedWeylRepresentation : lorentzAlgebra →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ`,
`X ↦ -(a⃗·σ⃗ + I b⃗·σ⃗) / 2` with `a⃗ = boostCoordinates X` and `b⃗ = rotationCoordinates X`
(linear maps `lorentzAlgebra →ₗ[ℝ] (Fin 3 → ℝ)` in their own file `LorentzAlgebra/Coordinates.lean`
(reviewers rejected them as a section of `Basis.lean`), built
from `basis.repr`; reviewers rejected writing `fun i => basis.repr X (0, i)` by hand: use these,
with `_apply` (`rfl`; then Physlib's `basis_repr_boost` for the matrix entry), the `@[simp]` values on `boost i` /
`rotation i`, and `map_add`/`map_smul` for linearity), so `J_i ↦ -(I/2) σ_i`,
`K_i ↦ -(1/2) σ_i` (`_boost`, `_rotation`, `_apply` is `rfl`), traceless
(`trace_leftHandedWeylRepresentation`), and the sign check against Physlib's `toLorentzGroup`
(`_mul_add_mul_conjTranspose`: `ρX P(v) + P(v) ρXᴴ = P(X v)`, `P(v) = ∑ μ, v μ •
pauliSelfAdjoint' μ`). Pauli–Lubanski: `_rotation_mul_self` (`-(1/4) • 1`),
`pauliLubanskiSquare_leftHandedWeylRepresentation_restMomentum` (`(3/4 (m c)²) • 1`, spin one
half) and `_masslessMomentum` (`= 0`). Helpers: `LorentzAlgebra/Coordinates.lean`
(`mulVec_inl_zero`, `mulVec_inr`, for `v : Lorentz.Vector 3` and `⟨X.1 *ᵥ v.val⟩`, as reviewers
want four-vectors rather than raw components: `X (v⁰, v⃗) = (a⃗·v⃗, v⁰ a⃗ + b⃗ × v⃗)`; `boostCoordinates_lie`
`= a × b' + b × a'`, `rotationCoordinates_lie` `= b × b' - a × a'`; proofs: `space_comps` for
the three pairs, `diag_comp`, `time_comps`, `fin_cases`, `simp`, `ring`);
`PauliMatrices/Basic.lean` `vectorMatrix_add/_sub/_smul/_single`, `trace_vectorMatrix`,
`conjTranspose_vectorMatrix`. Proof tips: the Lie bracket in `Matrix` needs the local
`LieRing.ofAssociativeRing` instance, then `rw [Ring.lie_def]`; expand products in a local
`have key (A B …)` on abstract matrices, apply Physlib's `vectorMatrix_commutator` /
`_anticommutator`, then `match_scalars <;> ring_nf <;> simp only [I_sq, I_pow_three] <;> ring`.
Steane §III eq. (40) (ar5iv `#S3.E40`) writes boosts as `exp(-ρ σ/2)` but with four-vectors
`t + x⃗·σ⃗`, so his signs differ; the sign here is fixed by the covariance lemma. The Coordinates lemmas
cite Bekaert–Boulanger §1.2 eq. (1) (`#S1.E1`); Wikipedia's Representation theory of the Lorentz
group page could not be checked for the explicit Weyl matrices.

`W²` at every four-momentum in the spinor representations: `LeftHandedWeylRepresentation.lean`
section C `pauliLubanskiSquare_leftHandedWeylRepresentation` (`= ((3/4) ⟪p, p⟫ₘ) • 1`, now from
the one-chirality lemma `pauliLubanskiSquare_of_boost_eq_smul_rotation`, no brute force),
`_of_mem_massShell` (`(3/4)(m c)²`), `_eq_zero` (`⟪p, p⟫ₘ = 0`: `= 0`); the same three in
`DualRightHandedWeylRepresentation.lean` (via `pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose`,
`W²_R = (W²_L)ᴴ`) and `DiracRepresentation.lean` (via the block lemma). The three `_masslessMomentum`
and three `_restMomentum` lemmas are now one-line corollaries (reviewers rejected keeping the
duplicated block proofs), the latter via the new `RestMomentum/Basic.lean`
`minkowskiProduct_restMomentum_self` (`= (m c)²` for every `m`, with unit check; reuse it).

`Relativity/LorentzAlgebra/DualRightHandedWeylRepresentation.lean`:
`lorentzAlgebra.dualRightHandedWeylRepresentation`, `X ↦ (a⃗·σ⃗ - I b⃗·σ⃗) / 2` (`J_i ↦ -(I/2) σ_i`,
`K_i ↦ +(1/2) σ_i`). Named "dual right-handed" because Physlib's `RightHandedWeyl.rep` is the
conjugate `M ↦ M̅`, while `DualRightHandedWeyl.rep` is `(M⁻¹)ᴴ`, the second block of
`Dirac.rep_toMatrix`. Lemmas: `_apply` (`rfl`), `_eq_neg_conjTranspose` (`= -(ρ_L X)ᴴ`),
`conjTranspose_dualRightHandedWeylRepresentation` (`= -ρ_L X`; reviewers rejected repeating the
`star (I / 2) = -(I / 2)` `have`s, rewrite with this instead), traceless,
`_boost`, `_rotation`, the sign check `_mul_add_mul_conjTranspose` on `∑ μ, v μ • σ μ`
(`v⁰ + v⃗·σ⃗`, the adjugate of the left-handed `v⁰ - v⃗·σ⃗`), and `W²` at rest (`(3/4)(m c)²`, via
`← leftHandedWeylRepresentation_rotation`) and for `masslessMomentum c E 2` (`0`). Cites Wikipedia
Bispinor `#Choosing_Dirac_matrices` (the two blocks share rotations, boosts have opposite signs).
The conjugate (Physlib "right-handed") one, `X ↦ conj (ρ_L X)`, is not done (needs
`(vectorMatrix a).map star`, with `σ_y` changing sign).

`Relativity/LorentzAlgebra/DiracRepresentation.lean`: `lorentzAlgebra.diracRepresentation :
lorentzAlgebra →ₗ⁅ℝ⁆ Module.End ℂ Dirac`, `Matrix.toLin chiralBasis` of the chiral block matrix
`fromBlocks ρ_L 0 0 ρ_R'` (reindexed by `finSumFinEquiv.symm`, as in Physlib's `gammaMatrix`).
Lemmas: `_toMatrix`, `_apply_mk` (acts on `⟨ψ, χ⟩` componentwise), `_boost`
(`(1/2) γ⁰ γ^i`), `_rotation` (`(1/2) γ^{i+1} γ^{i+2}`), the infinitesimal covariance
`diracRepresentation_mul_gammaMatrix_sub_gammaMatrix_mul` (`[ρX, v̸] = (X v)̸`, from the two Weyl
`_mul_add_mul_conjTranspose` lemmas) and `_mul_gamma_sub_gamma_mul` (`[ρX, γ^ν] = -∑ μ, X ν μ γ^μ`,
via Physlib's `diag_comp`, `time_comps`, `space_comps`), `_mul_gamma5_eq_gamma5_mul` (chirality kept),
`pauliLubanskiSquare_diracRepresentation_toMatrix` (blocks are the Weyl `W²`), `_restMomentum`
(`(3/4)(m c)²`), `_masslessMomentum` (`0`). Helpers: `GammaMatrices.lean` section D
`gamma_toMatrix_eq_fromBlocks` (`γ^μ` = blocks `σ μ` upper right, `η μ μ • σ μ` lower left; use it
instead of Physlib's explicit `gamma_toMatrix` for block products); `PauliMatrices/Basic.lean`
section C `pauliMatrix_inr_add_one_mul_inr_add_two` (`σ_{i+1} σ_{i+2} = I σ_i`). Proof pattern for
chiral matrix identities: `toMatrix` injectivity, block lemmas, then
Mathlib's `(reindex (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv …).symm).injective
(ext ?_)` and `rintro (a | a) (b | b) <;> simp` (reviewers rejected a Fin-4 matrix ext lemma in
`Fermions/Dirac/Basic.lean` as a little math result). Name commutation lemmas `_eq_` (e.g.
`a_mul_b_eq_b_mul_a`), not after the left side only. `GammaMatrices.lean` also gained
`gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis` (reviewers rejected repeating it as a `have`). Cites Wikipedia Bispinor `#Gamma_matrices`
(eq. (C2)) and Weinberg §5.4. The general textbook form `ρ(X) = (1/8) X_{μν} [γ^μ, γ^ν]` for every
`X` is not stated (only on the generators); it would follow from Physlib's `eq_sum_generators`.

Finite spin transformations from the Weyl generators: `LeftHandedWeylRepresentation.lean` section D
`exp_leftHandedWeylRepresentation_smul_rotation` (`exp(ρ_L(θ • rotation i)) = (rotationAxis i θ).1`)
and `_smul_boost` (`exp(ρ_L(η • boost i)) = (SL2C.boostAxis i (Real.exp (-η / 2)) _).1`);
`DualRightHandedWeylRepresentation.lean` section D `exp_dualRightHandedWeylRepresentation`
(`= (exp(ρ_L X))⁻¹ᴴ` for every `X`, Physlib's `DualRightHandedWeyl.rep` form, via Mathlib's
`Matrix.exp_neg`, `exp_conjTranspose`, `conjTranspose_nonsing_inv`), `_smul_rotation` (same
`rotationAxis`) and `_smul_boost` (`boostAxis i (exp (η / 2))`). Shared series argument (reviewers
rejected copying the even/odd `HasSum` proof): new
`Mathematics/ForMathlib/Analysis/Normed/Algebra/Exponential.lean`,
`NormedSpace.exp_smul_of_pow_three_eq_self` (`A³ = A`: `1 + sinh t A + (cosh t - 1) A²`) and
`_eq_neg` (`A³ = -A`: `1 + sin t A + (1 - cos t) A²`), for any real topological algebra
(reviewers reject any physics, even boosts, spinors or Pauli matrices, in ForMathlib docs: use
mathematical examples such as the cross-product matrix for Rodrigues' formula);
`exp_smul_rotation` (Rodrigues) and the new `exp_smul_boost` (`ExponentialMap.lean` section C) are
now one-liners from them, and the spinor proofs apply them to `σ_i` and `I • σ_i` (complex
matrices as a real algebra). Helpers: `PauliMatrices/Basic.lean` section D
`pauliMatrix_inr_zero/_one/_two` (explicit matrices, `rfl`; use them instead of unfolding
`pauliMatrix`) and `pauliMatrix_pow_three`; `SL2C/RotationAxis.lean`
`coe_rotationAxis_eq_smul_one_sub_smul_pauliMatrix` (`cos(θ/2) - I sin(θ/2) σ_i`); new
`SL2C/BoostAxis.lean` `coe_boostAxis_eq_smul_one_add_smul_pauliMatrix` (reviewers rejected it in
`LorentzGroup/Boosts/Axis.lean`, which must keep one namespace); `Basis.lean` `boost_val_apply`
(entries of `boost i`; use it with `simp [..., boost_val_apply, -boost_val]` instead of unfolding
`boostGenerator`) and `boost_pow_three` (`K³ = K`); `LorentzGroup/Boosts/Axis.lean`
`coe_boostAxis_exp_neg_div_two_eq_exp_smul_boost` (`boostAxis i (exp(-η/2)) = exp(η K_i)`, so
Physlib's `t` is `exp(-rapidity / 2)`; `exp(η K_i)` takes rest to motion along `+i`, while
Physlib's `LorentzGroup.boost i (tanh η)` has tangent `-K_i`). Docs: write `exp(ρ(θ J_i))`, as
the Lean statement has `ρ (θ • rotation i)`; write the imaginary unit as `I` where `i` is an axis
(RotationAxis.lean now does so throughout); `SL2C.rotationAxis` is ours, not Physlib's (only
`SL2C.boostAxis` is Physlib's): reviewers reject calling it "Physlib's". Physlib defines
`LorentzGroup.boostAxis i t` as `toLorentzGroup (SL2C.boostAxis i t)` (no separate lemma); say so
when relating spinor and Lorentz boosts. Reviewers want every symbol in a docstring explained
(e.g. "`σ_i` the Pauli matrix of the axis `i`", "`A` an element of the algebra, `t` real") and
reject loose phrases like "the parameter carries half the rapidity": write `t = exp(-η / 2)`.
Proof tip: mixed real/complex scalars close with `← Complex.coe_smul`, then
`match_scalars <;> ring`.

Spin lift of every `exp X`: `LeftHandedWeylRepresentation.lean` section E.
`det_exp_leftHandedWeylRepresentation` (via Physlib's `Matrix.det_exp_of_fintype`),
`exp_leftHandedWeylRepresentation_mul_mul_conjTranspose` (`exp ρ V(v) (exp ρ)ᴴ = V(exp X v)`;
proof: `t ↦ exp(tρ) V(exp(-tX) u) exp(tρᴴ)` has derivative zero, then
`is_const_of_deriv_eq_zero`; local `linftyOp` instances inside a `section`). `V` is the new
`Lorentz.Vector.toHermitianMatrix : Vector 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ` in
`Vector/PauliMatrix.lean` section A (`toHermitianMatrix_apply` is the raw sum, `@[simp]`; the
older lemmas there still use the raw sum, reviewers asked for the bundled map to avoid a local
linear map with `rfl` restatements); the covariance in its terms is
`toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose` (section A,
applied to `-X` in the proof). The curve's derivative is the term
`(LinearMap.toContinuousLinearMap (toHermitianMatrix ∘ₗ (valLinearEquiv 3).symm.toLinearMap ∘ₗ
LinearMap.applyₗ u ∘ₗ Matrix.toLin'.toLinearMap)).hasFDerivAt.comp_hasDerivAt t …`, accepted by
defeq (`simp` cannot unfold it: the matrix topology instances differ syntactically),
`toLorentzGroup_exp_leftHandedWeylRepresentation` (`toLorentzGroup (SpecialLinearGroup.mk (exp ρ)
_) = ⟨exp X, _⟩`, via `sum_pauliSelfAdjoint'_injective`), `..._mem_comap_stabilizer_of_mulVec_eq_zero`
and `exp_leftHandedWeylRepresentation_smul_pauliLubanski_mem_comap_stabilizer`. Cites Wikipedia
Matrix exponential (`wikipedia_matrix_exponential`). Tips: write the `SL(2, ℂ)` element with
`Matrix.SpecialLinearGroup.mk` (the anonymous constructor gives a subtype and `Subgroup.mem_comap`
fails); `one_mulVec` is needed in the final `simp only` (not defeq in a `module` file);
`HasDerivAt.congr_deriv` avoids `convert` goals on the function.

Massless Weyl spinors and helicity: `Fermions/Weyl/LeftHanded.lean` section D (now imports
`HelicityRep.lean`; the SU(2) irreducibility proof is in section C):
`rep_apply_basis_one_eq_helicityPhase_smul` (the lifted massless little group
of `masslessMomentum c E 2` multiplies `basis 1` by the helicity phase),
`rep_apply_smul_basis_one_eq_helicityRepresentation_smul` (its line carries
`helicityRepresentation c hE 1`), `rep_nullRotation_apply_basis_zero` (`basis 0 + z • basis 1`)
and `eq_bot_or_eq_span_basis_one_or_eq_top_of_forall_rep_apply_mem` (the only invariant
subspaces are `⊥`, that line, `⊤`). New `Fermions/Weyl/DualRightHanded.lean` (mirrors Physlib's
file; little group in section B): the same for `DualRightHandedWeyl` with `basis 0`, phase
`star w`, `helicityRepresentation c hE (-1)`, and `rep_nullRotation_apply_basis_one` (`-star z • basis 0 + basis 1`); `(A⁻¹)ᴴ` is
computed with Physlib's `SL2C.inverse_coe`, `SpecialLinearGroup.coe_inv`, `adjugate_fin_two`.
Spinor helpers in section A of both files: `eq_basis_zero_add_basis_one`,
`eq_top_of_basis_zero_mem_of_basis_one_mem`, `eq_bot_or_eq_span_basis_one_of_forall_val_zero_eq_zero`
(dual: `..._basis_zero_of_forall_val_one_eq_zero`); and `rep_nullRotation_apply_sub_self`, in
section D (left-handed) and section B (dual right-handed) beside the null-rotation lemmas
(reviewers rejected these as repeated inline steps; reuse them). Docstrings: one fact per
sentence; reviewers reject inserted clauses such as "the null rotation by `z`, an element of …,
sends …". Helicity convention, now used in
every docstring (reviewers rejected two conventions side by side): a state of helicity `λ` picks
up `exp(-I λ θ)` under the rotation by `θ` about its direction of motion, so
`helicityRepresentation c hE n` has helicity `-n / 2` (docs of `HelicityRep.lean`,
`HelicityPhase.lean`, `ContinuousSpinRep.lean`, `InducedUnitaryRepresentationHelicity.lean` were
changed to say so; the photon files already used it). Left-handed `basis 1` is `-1/2`, matching
Wikipedia's Weyl equation `#Helicity` (`wikipedia_weyl_equation`; left-handed
`(E + σ⃗·p⃗) χ = 0`). Tip: `push_neg` is deprecated, use `push Not`.

Massless helicity from the Pauli–Lubanski vector (Lie-algebra side): `LeftHandedWeylRepresentation.lean`
section F (now imports `Fermions/Weyl/LeftHanded.lean`) and `DualRightHandedWeylRepresentation.lean`
section E (imports `Fermions/Weyl/DualRightHanded.lean`). Matrices of `ρ(W^μ)` at
`masslessMomentum c E 2`: `_pauliLubanski_masslessMomentum_inl`/`_inr_two`
(`(E / c) • !![-(I/2), 0; 0, I/2]`, both chiralities), `_inr_zero`/`_inr_one` (left
`!![0,0;-I,0]`, `!![0,0;1,0]`; dual right `!![0,-I;0,0]`, `!![0,-1;0,0]`).
`I_smul_…_pauliLubanski_masslessMomentum_mulVec_basis_one` (left, `I ρ(W^μ) = -(1/2) p^μ` on
`basis 1`) and `_mulVec_basis_zero` (dual right, `+(1/2) p^μ` on `basis 0`), and the converse
`forall_I_smul_…_mulVec_eq_smul_iff` (`E ≠ 0`, `ψ ≠ 0`: `I ρ(W^μ) ψ = h p^μ ψ` for all `μ` iff
`h = ∓1/2` and `ψ ∈ span {basis _}`). Reviewers require the `forall_` prefix for a left side
quantified over `μ`. To stay within 100 characters, the dual right-handed name sits on its own
line after `lemma`, its key-results entry ends with the bare name, and key-results entries have
no `lorentzAlgebra.` prefix. Cites Wikipedia Pauli–Lubanski
`#Helicity_representations` (subsection 4.2 of "Massless fields", which states `W^μ = λ P^μ`;
a reviewer doubted this subsection exists, so the entries name both section and subsection;
Bekaert–Boulanger never writes `W = λ p`). Tips: matrix lemmas by
`congr 1; ext a b; fin_cases a <;> fin_cases b; all_goals simp; all_goals ring_nf; all_goals
norm_num [I_sq]`; after `simp [mulVec, dotProduct] at h'` the component equation may or may not
be split into `… ∨ ψ.val _ = 0`; for the negated form multiply out with `linear_combination` and
use `mul_eq_zero` twice. `Fermions/Weyl/LeftHanded.lean` and `DualRightHanded.lean` section A
gained `@[simp] val_smul` (`(a • ψ).val = a • ψ.val`): reviewers rejected a local `rfl` `have`
for it as a disguised `change`; rewrite with it. Section A also gained (reviewers rejected
rebuilding them from `eq_basis_zero_add_basis_one` inline): `eq_val_one_smul_basis_one_of_val_zero_eq_zero`
(dual: `eq_val_zero_smul_basis_zero_of_val_one_eq_zero`), `eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero`
(both files) and `mem_span_basis_one_iff` (`↔ ψ.1 0 = 0`; dual: `mem_span_basis_zero_iff`,
`↔ ψ.1 1 = 0`). Use these for any "zero component" spinor argument.

Massless Dirac solutions and helicity (group side): `GammaMatrices.lean` section E
`gammaMatrix_apply_mk` (`v̸ ⟨ψ, χ⟩ = ⟨⟨(∑ η v σ) *ᵥ χ.val⟩, ⟨(∑ v σ) *ᵥ ψ.val⟩⟩`; reuse it for
component computations instead of the `4 × 4` chiral matrix) and `gamma5_apply_mk`
(`⟨-ψ, χ⟩`). `Dirac/Basic.lean` section C `mk_eq_zero_iff`, `smul_mk`; both Weyl files section
A `val_zero`, `mk_eq_zero_iff` (`⟨v⟩ = 0 ↔ v = 0`), and `LeftHanded.lean` `val_neg`
(`GammaMatrices.lean` now imports `Weyl/LeftHanded.lean` for it). For `-ψ = ψ → ψ = 0` use
Mathlib's `neg_eq_self` after `have := HasUniqueDiv.of_isTorsionFree ℂ LeftHandedWeyl` (Weyl
spinors have no torsion-free instance by default; reviewers rejected a per-type copy of the
lemma in each Weyl file). `MomentumSpaceSolutions/Basic.lean`
(now imports both frontier Weyl files): section C `finrank_momentumSpaceSolutions_toLorentzGroup_smul`
(reuse it for orbit dimension arguments; reviewers rejected copying the `equivMapOfInjective`
block); section F `mk_mem_momentumSpaceSolutions_zero_iff` (massless
equation splits into two Weyl equations), `gamma5_apply_mem_momentumSpaceSolutions_zero`,
`mem_momentumSpaceSolutions_masslessMomentum_iff` (`E ≠ 0`: `u.left.val 0 = 0 ∧
u.dualRight.val 1 = 0`), `momentumSpaceSolutionsMasslessMomentumEquiv c hE : … ≃ₗ[ℂ] ℂ × ℂ`
(`u ↦ (u.left.val 1, u.dualRight.val 0)`, amplitudes of helicity `-1/2`, `+1/2`; reviewers wanted
it named, not an inline `let`), `finrank_momentumSpaceSolutions_masslessMomentum` (`= 2`) and
`_of_mem_massShell_zero`. `LittleGroupRep/Basic.lean` (was `LittleGroupRep.lean`) section D:
`coe_littleGroupRep_masslessMomentum_apply` (`⟨w • u.left, star w • u.dualRight⟩`, `w` the
helicity phase) and `coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq` (`s : ℤˣ`,
`γ⁵ u = s u`: acts by `helicityRepresentation c hE (-s) A 1`, helicity `s / 2`). Tips: `simp` closes the
massless component computation after `gammaMatrix_apply_mk` with `Fintype.sum_sum_type`,
`Fin.sum_univ_three`, `masslessMomentum_apply_inr`, the explicit Pauli matrices and
`← Complex.coe_smul`. Wikipedia's Weyl equation page states the Dirac = two Weyl fermions coupled
by mass only in its introduction (no anchor); Gamma matrices `#Weyl_(chiral)_basis` has
`γ⁵ = diag(-1, 1)`.

Massless Dirac helicity (Lie-algebra side): new `Fermions/Dirac/MomentumSpaceSolutions/Helicity.lean`
(imports `MomentumSpaceSolutions/Basic.lean` and `LorentzAlgebra/DiracRepresentation.lean`;
reviewers rejected these lemmas in `DiracRepresentation.lean`, since importing the solution
spaces there inverts the hierarchy): `Fermion.Dirac.I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_of_mem`
(`E ≠ 0`, `u` a massless solution at `masslessMomentum c E 2`: `(I • ρ_D(W^μ)) u = ((1/2) p^μ) • γ⁵ u`,
from the two Weyl `I_smul_…_basis_one/_zero` lemmas) and
`forall_I_smul_diracRepresentation_pauliLubanski_masslessMomentum_apply_eq_iff` (`u ≠ 0`:
definite helicity `h` for all `μ` iff `h = -1/2 ∧ γ⁵ u = -u` or `h = 1/2 ∧ γ⁵ u = u`; named
`_apply_eq_iff`, not `_apply_eq_smul_iff`, so its full name fits one key-results line, which
reviewers want with the `Fermion.Dirac.` prefix). Helper
`GammaMatrices.lean` section F `eq_one_or_eq_neg_one_of_gamma5_apply_eq_smul` (`γ⁵ u = a u`,
`u ≠ 0` gives `a = ±1`; reviewers wanted it split out of the helicity proof, reuse it). Only for
the reference momentum along z; a general massless `p` needs the finite covariance
`rep A * ρ_D(X) * rep A⁻¹ = ρ_D(Λ X Λ⁻¹)`, not yet proved. Proof tips: Weyl spinors have no ext
lemma; state the component identity as a `have` on `I • (M *ᵥ ψ.val)` and close with
`congrArg₂ Dirac.mk (congrArg LeftHandedWeyl.mk hl) (congrArg DualRightHandedWeyl.mk hr)` (a `by`
block inside `congrArg` elaborates against the unfolded `toFin2ℂAddEquiv` and `rw` fails); the
Weyl lemmas have real scalars, so `← Complex.coe_smul` then `match_scalars; ring`.

Massless Dirac spin representation is reducible: `GammaMatrices.lean` section F
`gamma5_apply_eq_neg_iff` (`γ⁵ u = -u ↔ u.dualRight = 0`), `gamma5_apply_eq_self_iff`
(`↔ u.left = 0`) and `rep_mul_gamma5_eq_gamma5_mul_rep` (Lorentz transformations keep chirality);
`Dirac/Basic.lean` `neg_mk` (`rfl`, reuse instead of `show … from rfl`);
`MomentumSpaceSolutions/Basic.lean` `exists_ne_zero_mem_momentumSpaceSolutions_gamma5_apply_eq`
(`p ∈ massShell c 0`, `s : ℤˣ`: a nonzero solution of chirality `s`, transported from the z axis),
`gamma5_coe_eq_neg_iff_dualRight_val_zero_eq_zero` and `gamma5_coe_eq_self_iff_left_val_one_eq_zero`
(z axis: chirality `∓1` iff the other helicity amplitude vanishes; reviewers wanted these named,
not local `have`s). `LittleGroupRep/Basic.lean` (was `LittleGroupRep.lean`) section D
`momentumSpaceSolutionsMasslessMomentumEquiv_littleGroupRep_apply` (diagonal action
`(w a, star w b)` on the helicity amplitudes; reuse it), section C
`gamma5_coe_littleGroupRep_apply_of_gamma5_apply_eq` (any `m`, `p`; reviewers wanted this general
fact in section C, not just above its massless use), section E
`momentumSpaceSolutionsMasslessMomentumEquiv_symm_fst_mem_and_snd_mem` (an invariant subspace
containing amplitudes `x` contains `(x.1, 0)` and `(0, x.2)`: the lifted rotation by `π`, phase
`I`; reviewers rejected it as a local `have`), `…_symm_one_zero_mem_of_fst_ne_zero` and
`…_symm_zero_one_mem_of_snd_ne_zero` (a nonzero amplitude of one helicity in `W` puts the state
of definite helicity, `(1, 0)` / `(0, 1)`, in `W`; reviewers rejected these as local `have`s too,
and reject "pure state" for it, since every solution is pure; keep docstrings to short sentences),
`not_isIrreducible_littleGroupRep_of_mem_massShell_zero` (every massless `p`; the invariant
subspace is `(Module.End.eigenspace gamma5 (-1)).comap subtype`, built inline; now in
`LittleGroupRep/Irreducible.lean`) and
`eq_bot_or_eq_top_or_exists_forall_mem_iff_gamma5_apply_eq` (z axis, `E ≠ 0`: every
subrepresentation is `⊥`, `⊤` or `{u | γ⁵ u = s u}`; the proof only combines the lemmas above
through the equivalence to `ℂ × ℂ`). Reviewers reject "chirality lines" as non-standard: write
"the solutions of one definite chirality". Tips: `field_simp` closes
`I`-identities to `x * 2 = x * (1 + 1)`, finish with `ring`; `Subrepresentation` is `SetLike`, so
`u ∈ W` works and `W.toSubmodule.smul_mem` accepts it; `h.eq_bot_or_eq_top W` for
`h : IsIrreducible`; `Submodule.mem_bot` on `x ∈ ⊥` after `rw [h'] at hx`.

Dirac exponentials: `DiracRepresentation.lean` section E. `exp_toMatrix_diracRepresentation`
(`exp (toMatrix (ρ_D X)) = toMatrix (rep (SpecialLinearGroup.mk (exp ρ_L X) _))`, in the chiral
basis since `Dirac` has no topology), `_smul_rotation` (`rep (rotationAxis i θ)`), `_smul_boost`
(`rep (boostAxis i (exp (-η / 2)))`), `_two_pi_smul_rotation` (`= -1`) and
`exp_toMatrix_diracRepresentation_mul_toMatrix_gammaMatrix` (`S v̸ = (exp X v)̸ S`). Helpers:
new ForMathlib `Analysis/Normed/Algebra/MatrixExponential.lean` (`Matrix.exp_submatrix_equiv_self`,
`Matrix.exp_fromBlocks_zero_zero`, via `map_exp` with `open scoped Norms.Operator`, needs
`set_option backward.isDefEq.respectTransparency false in` as in Mathlib; a general
topological-ring `exp_fromBlocks` is false without summability); `Dirac/Basic.lean` `rep_neg_one`
(`rep (-1) = -1`); `LeftHandedWeylRepresentation.lean` section E
`mk_exp_leftHandedWeylRepresentation_smul_rotation` / `_smul_boost` (the `SL(2, ℂ)` elements are
`rotationAxis` / `boostAxis`; reuse them). Tip: `congr` into `SpecialLinearGroup.mk` unfolds
`rotationAxis`; rewrite with these `mk_` lemmas instead.

Finite covariance of the spinor representations: new `LorentzAlgebra/AdjointAction.lean`,
`lorentzAlgebra.adjointAction Λ : lorentzAlgebra →ₗ⁅ℝ⁆ lorentzAlgebra` (`X ↦ Λ X Λ⁻¹`, any
`Λ : LorentzGroup 3`; `mul_mul_inv_mem`, `coe_adjointAction_apply` (`rfl`), `adjointAction_mulVec`
(`(Λ X Λ⁻¹)(Λ v) = Λ (X v)`), `_one_apply`, `_mul_apply`,
`exp_adjointAction` via Mathlib's `Matrix.exp_conj`). `PauliLubanski.lean`
`pauliLubanski_lorentzGroup_smul_of_isProper` (the covariance in the Lorentz algebra, via
`adjointAction`). `LeftHandedWeylRepresentation.lean` section A (beside the infinitesimal
covariance, of which it is the converse; reviewers rejected it in section G above its use):
`eq_leftHandedWeylRepresentation_of_trace_eq_zero` (a traceless `M` with
`M V(v) + V(v) Mᴴ = V(X v)` for all `v` is `ρ_L X`; reuse it for any finite covariance); section G:
`leftHandedWeylRepresentation_adjointAction` (`= A ρ_L X A⁻¹` for `Λ = toLorentzGroup A`),
`_pauliLubanski_toLorentzGroup_smul`; same pair in `DualRightHandedWeylRepresentation.lean`
section F (`(A⁻¹)ᴴ ρ_R X Aᴴ`) and `DiracRepresentation.lean` section F
(`rep A * ρ_D X * rep A⁻¹`, one `simp only` on blocks). `Vector/PauliMatrix.lean`
`toHermitianMatrix_basis`. `MomentumSpaceSolutions/Helicity.lean`: the iff proof is now the shared
`forall_I_smul_diracRepresentation_pauliLubanski_apply_eq_iff_of_apply_eq` (hypothesis: the
`(1/2) p^μ γ⁵` formula and `p⁰ ≠ 0`); section C
`I_smul_diracRepresentation_pauliLubanski_apply_of_mem_massShell_zero` (every massless `p`) and
`forall_…_apply_eq_iff_of_mem_massShell_zero`. Tips: `SL(2, ℂ)` needs `open MatrixGroups`;
`mul_apply_eq_comp` is root-level; `LinearMap.sum_apply` for sums of linear maps; `rw` with
`← (rep A).map_smul` (not bare `map_smul`) to avoid a timeout.

Massless Weyl helicity at every massless `p`: `LeftHandedWeylRepresentation.lean` section G
`forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff` and
`DualRightHandedWeylRepresentation.lean` section F (same with `dualRight…`): helicity is Lorentz
invariant (`∀ μ, I ρ(W^μ(Λ_A p)) (rep A ψ) = h (Λ_A p)^μ (rep A ψ)` iff the same at `p` for `ψ`;
proof proves one direction via `suffices` and applies it to `A⁻¹`). `MomentumSpaceSolutions/Helicity.lean`
section D (Weyl equation = `⟨ψ, 0⟩` resp. `⟨0, χ⟩` in `momentumSpaceSolutions c 0 p`):
`I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_of_mem` (`-(1/2) p^μ`, from the Dirac
lemma by taking `.left.val`), `I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_of_mem`
(`+(1/2)`), and the iffs `forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff`
/ `forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_mulVec_eq_iff` (nonzero spinor:
definite helicity `h` iff `h = ∓1/2` and the Weyl equation holds; via covariance and the z-axis
iff). Tips: `simp only [LeftHandedWeyl.rep_apply]` (not `rw`, which leaves `{val := …}.val`);
`Lorentz.SL2C.inverse_coe` turns `A.1⁻¹` into `(A⁻¹).1`; `⟨rep A ψ, 0⟩` is
`Dirac.rep A ⟨ψ, 0⟩` by `← map_zero (DualRightHandedWeyl.rep A), ← rep_apply_mk`. Names here
are near 100 characters: the dual right-handed z-axis iff fits only at column 3 inside `rw [`.
New `MasslessMomentum/Basic.lean` section E `exists_toLorentzGroup_smul_masslessMomentum_eq`
(`0 < E`, `p ∈ massShell c 0`: `∃ A : SL(2, ℂ), toLorentzGroup A • masslessMomentum c E 2 = p`,
with unit check; the file now imports `SL2C/Basic.lean`). Reviewers rejected repeating the
orbit/surjectivity block; use `obtain ⟨A, rfl⟩ := exists_toLorentzGroup_smul_masslessMomentum_eq
one_pos hp` (now used in `Helicity.lean` and `MomentumSpaceSolutions/Basic.lean`).

Photon wave function from its field strength: `Vacuum/PlaneWaveExpansion.lean` section G
(`E > 0`, `ℏ ≠ 0`, finite supports): `toFieldStrength_eval_planeWaveExpansion` (component `μ ν`
is `Re(∑ k ∈ t, -(I/ℏ) ψ k (k μ ε ν - k ν ε μ) planeWave ℏ k x)`, `ε = L k (e_x + s I e_y)`),
`toFieldStrength_planeWaveExpansion_eq_zero_iff`, `toFieldStrength_planeWaveExpansion_inj` and
`eq_of_planeWaveExpansion_eq_gaugeTransform` (gauge-equivalent expansions come from the same wave
function; `χ` is `ContDiff ℝ 2`, via Physlib's `toFieldStrength_gaugeTransform`). Helpers:
`Kinematics/FieldStrength.lean` `toFieldStrength_eval_sum` (`toFieldStrength_sum` then
`simp only [map_sum]`); `PolarizationSpace/Basic.lean` section B
`mk_eq_zero_iff_forall_apply_mul_eq` (`k ≠ 0`: pure gauge iff all `k μ ε ν = k ν ε μ`, i.e. no
field strength) and `mk_ne_zero_of_minkowskiProduct_self_ne_zero` (null `k`, `⟪ε, ε⟫ₘ ≠ 0`);
`StandardLorentzTransformation.lean` (now imports `PolarizationSpace/Basic.lean`)
`exists_apply_mul_toLorentzGroup_smul_ne` (null nonzero `q`, `⟪q, v⟫ₘ = 0`, `⟪v, v⟫ₘ ≠ 0`: some
`p μ (L p v) ν ≠ p ν (L p v) μ`); `MasslessMomentum/Basic.lean` (now imports
`LorentzGroup/Restricted/Basic.lean`) `ne_neg_of_mem_orbit_masslessMomentum` (`0 < E`, any `d`,
with unit check; section F's proof now uses it too). Reviewers rejected both as local `have`s.
Tips: `open TensorSpecies Tensor` makes `basis` ambiguous with `Tensor.basis`; open only
`TensorSpecies.Tensor (toScalar)`; the evaluation of the zero tensor closes by
`simp only [map_zero]` (`rw` needs three `map_zero`). Cites Wikipedia Gauge fixing `#Gauge_freedom`
(`wikipedia_gauge_fixing`; Wikipedia's Electromagnetic tensor page never mentions gauge
invariance).

Spin one-half on `ℂ²` and the Dirac equation: new `Poincare/InducedRepresentationCongr.lean`,
`ISL2C.inducedRepresentationCongr ℏ L e` (`e : D.Equiv D'`, applies `e` at each momentum; a
`Representation.Equiv` of the induced representations), `_apply` (`rfl`), `_symm`, `_refl`,
`_trans` (all `rfl`), `inducedRepresentationCongr_inducedRepresentation` (intertwining, unbundled),
`support_…`, `inducedRepresentationEquiv_trans_inducedRepresentationCongr` (commutes with changing
`L`). New `Fermions/Dirac/MomentumSpaceSolutions/SpinOneHalfEquiv.lean`:
`Fermion.Dirac.spinOneHalfEquiv c hm : (littleGroupRep c m (restMomentum c m)).Equiv
(spinOneHalfRepresentation c m)` (`u ↦ u.left` coordinates; intertwining is `rfl`),
`ofLp_spinOneHalfEquiv_apply`, `coe_spinOneHalfEquiv_symm_apply` (`ξ ↦ (ξ, ξ)`),
`spinOneHalfEquiv_littleGroupRep_apply`. (File name kept short: `SpinOneHalfRepresentationEquiv`
pushes the root import line past 100 characters.) `MomentumSpaceSolutions/PlaneWaveExpansion.lean`
section E (any `e : D.Equiv (littleGroupRep c m q)`): covariance
`planeWaveExpansion_inducedRepresentationCongr_inducedRepresentation`, the Dirac equation
`diracOperator_planeWaveExpansion_inducedRepresentationCongr`, injectivity `_inj`, and the explicit
`ℂ²` formula `planeWaveExpansion_inducedRepresentationCongr_spinOneHalfEquiv_symm`
(`rep (L k) ⟨⟨ξ⟩, ⟨ξ⟩⟩`). Tip: in that file `restMomentum` is not in scope; without
`open Lorentz.Vector (restMomentum) in` the statement times out at `isDefEq` instead of failing
with an unknown identifier. Docs: these results are for plain (often finitely supported) functions
on the orbit, not for the `L²` one-particle space; reviewers reject calling them "one-particle
states" or saying they cover `inducedUnitaryRepresentationSpinOneHalf`.

Massless Dirac = two helicities: new `Fermions/Dirac/MomentumSpaceSolutions/HelicityEquiv.lean`,
`Fermion.Dirac.helicityEquiv c hE : (littleGroupRep c 0 (masslessMomentum c E 2)).Equiv
((helicityRepresentation c hE 1).prod (helicityRepresentation c hE (-1)))` (Mathlib's
`Representation.prod`; the linear map is `momentumSpaceSolutionsMasslessMomentumEquiv`),
`helicityEquiv_apply`, `coe_helicityEquiv_symm_apply` (both `rfl`),
`helicityEquiv_littleGroupRep_apply` and `gamma5_coe_helicityEquiv_symm_apply` (`γ⁵` is
`(-a.1, a.2)` on the amplitudes). `InducedRepresentation.lean` section F (old F, G are now G, H):
`inducedRepresentation_prod_apply` (`rfl`: the induced representation of `D.prod D'` acts
componentwise, so helicities are never mixed). `MomentumSpaceSolutions/PlaneWaveExpansion.lean`
section F (any `L`, no finite support needed): `gamma5_planeWaveExpansion` (`m = 0`: `γ⁵` of the
field is the expansion of `γ⁵ ψ`; via `AddEquiv.map_finsum` on `LinearEquiv.ofInvolutive gamma5`
and `rep_mul_gamma5_eq_gamma5_mul_rep`), the explicit formula
`planeWaveExpansion_inducedRepresentationCongr_helicityEquiv_symm` (`rfl`), the helicity form
`gamma5_planeWaveExpansion_inducedRepresentationCongr_helicityEquiv_symm` and its `_eq_neg`
(`∀ k, (ψ k).2 = 0`: left-handed field) and `_eq_self` (`(ψ k).1 = 0`: right-handed).
Tips: `Representation.prod_apply` is `Function.prod_apply`; use `Representation.prod_apply_apply`;
after `IntertwiningMap.isIntertwining` the two coercions of the equivalence differ, close by `rfl`;
`neg_smul` does not rewrite on Weyl spinors inside `Dirac.mk`, use
`congrArg₂ Dirac.mk (neg_smul a.1 _).symm rfl`.

Spin-zero field as an integral (not only finite sums): new `Poincare/PlaneWaveIntegral.lean`,
`ISL2C.planeWaveIntegral ℏ ν ψ x = ∫ k, ψ k * planeWave ℏ k x ∂ν` (`ν` any measure on the orbit;
`_def` is `rfl`). Lemmas: `integrable_mul_planeWave`, `norm_planeWaveIntegral_le` (`≤ ∫ ‖ψ‖`),
`_add` (integrable), `_smul`; covariance for every `ψ` with `[SMulInvariantMeasure]`
(`planeWaveIntegral_inducedRepresentation_trivial`, via Mathlib's `integral_smul_eq_self`, same
per-momentum step as the finite version) and for L² states
(`planeWaveIntegral_inducedUnitaryRepresentation_trivial`, by `integral_congr_ae`);
`hasFDerivAt_planeWaveIntegral` and `deriv_planeWaveIntegral` (`ψ`, `‖k‖ ‖ψ k‖` integrable:
factor `-(I/ℏ) (η μ μ k μ)`, via `hasFDerivAt_integral_of_dominated_of_fderiv_le` with bound
`‖minkowskiProduct‖ |ℏ|⁻¹ ‖k‖ ‖ψ k‖`), `deriv_deriv_planeWaveIntegral` (factor `-(k μ / ℏ)²`)
and the Klein–Gordon equation `dAlembertian_planeWaveIntegral` (`ψ`, `‖k‖² ‖ψ k‖` integrable).
The step from `‖k‖² ‖ψ k‖` to `‖k‖ ‖ψ k‖` integrable is the general
`MeasureTheory.Integrable.mul_norm_of_integrable_sq_mul_norm` (any measure, real weight `g`,
normed-group-valued `f`) in the new ForMathlib `MeasureTheory/Function/L1Space/Integrable.lean`
(cites Wikipedia Lp space `#Embeddings`); reviewers rejected an orbit/`ℂ`-only version in the
physics file, reuse the general one for the Dirac and photon integrals. They also rejected a
single-use private integrability lemma: it is now a `have` in `dAlembertian_planeWaveIntegral`.
Every docstring must say what `ψ` (the wave function) and `k` (the four-momentum on the orbit) are
before using `‖k‖ * ‖ψ k‖`. Docs must not call `planeWaveIntegral` of an L² state its field: the
mass-shell measure `d³p / (2 p⁰)` is infinite, so L² states need not be integrable (then the
integral is 0). Reviewers reject "the orbit measures are infinite" (the orbit of 0 is a point)
and calling the finite sums a special case except for the counting measure.
`‖k‖` is Physlib's Euclidean norm on `Lorentz.Vector`; `abs_component_le_norm` bounds components.
Helpers in `PlaneWave.lean`: `norm_planeWave` (`= 1`, `@[simp]`), `continuous_planeWave_momentum`.
Cites Wikipedia Klein–Gordon equation `#Plane-wave_solutions` (`wikipedia_klein_gordon_equation`).
Proof tips: `HasFDerivAt.const_mul` as a term against an expected type times out; use
`have h := …; exact h`; give `integral_finsetSum` its `(f := fun μ (k : orbit) => …)`, then
`beta_reduce` before rewriting inside the integrand; the orbit binder needs the type ascription
`fun k : MulAction.orbit (restricted 3) q => ‖(k : Vector 3)‖ * ‖ψ k‖` (else `k` is a vector).

`Relativity/Fermions/Dirac/MomentumSpaceSolutions/PlaneWaveIntegral.lean`:
`Fermion.Dirac.planeWaveIntegral ℏ L ν ψ x = chiralBasis.equivFun.symm (∫ k, planeWave ℏ k x •
chiralBasis.equivFun (rep (L k) (ψ k)) ∂ν)` (the integral is taken in the chiral coordinates
`Fin 4 → ℂ`, since `Dirac` has no topology). Lemmas: `chiralBasis_equivFun_planeWaveIntegral`,
`integrable_planeWave_smul`, `chiralBasis_equivFun_planeWaveIntegral_apply` (component `i` is the
scalar `Lorentz.ISL2C.planeWaveIntegral` of component `i`, via Mathlib's `eval_integral`), `_add`,
`_smul`, covariance `planeWaveIntegral_inducedRepresentation` (every `ψ`, invariant `ν`; `rep
g.lorentz` is pulled through the integral as a `ContinuousLinearEquiv` on coordinates, so no
integrability needed), `deriv_planeWaveIntegral` (componentwise from the scalar lemma with
`fderiv_pi`; wave function times `-(I/ℏ) η μ μ k μ`) and the Dirac equation
`diracOperator_planeWaveIntegral` (`ℏ ≠ 0`), and Klein–Gordon for the chiral components
`dAlembertian_planeWaveIntegral` (componentwise from the scalar one; `‖k‖ ^ 2 * ‖…‖` integrable).
Hypotheses: `Integrable (fun k => equivFun (rep (L k) (ψ k))) ν` and `‖k‖ * ‖that‖` integrable;
helpers `chiralBasis_equivFun_comp_planeWaveIntegral` (the coordinate field as the family of
scalar integrals; reuse it), `integrable_chiralBasis_equivFun_rep_smul`. Componentwise weighted
integrability is the general ForMathlib `MeasureTheory.Integrable.mul_norm_apply_of_mul_norm`
(`MeasureTheory/Function/L1Space/Integrable.lean` section B; reviewers rejected an orbit/Dirac
version). Scalar `PlaneWaveIntegral.lean` gained the public `differentiable_planeWaveIntegral`,
`integrable_neg_I_div_mul_mul` and `integrable_norm_mul_norm_neg_I_div_mul_mul` (the derivative's
wave function is integrable, and differentiable again; reuse them rather than rebuilding from
`hasFDerivAt_planeWaveIntegral`).
`SpaceTime/Derivatives.lean` section D: `SpaceTime.deriv_pi` (`∂_ μ` of a field with
differentiable components is componentwise; follow it with `beta_reduce`).
Tips: give `(ψ := fun k : orbit => … • ψ k)` explicitly when feeding
`integrable_chiralBasis_equivFun_rep_smul` to a lemma (higher-order unification times out); in
`diracOperator_apply` goals, `simp only [deriv_planeWaveIntegral …]` must run before unfolding
`planeWaveIntegral_def` (simp rewrites inside first); the gamma and Lorentz actions on chiral
coordinates commute with the integral by `ContinuousLinearMap.integral_comp_comm` /
`ContinuousLinearEquiv.integral_comp_comm`.
Named chiral-coordinate maps (reviewers rejected building them inline; reuse them for the `ℂ²`,
helicity and photon integrals): `Dirac/Basic.lean` section B `Fermion.Dirac.repCoordCLE A`
(`rep A` on `Fin 4 → ℂ` as a `≃L[ℂ]`; `repCoordCLE_apply` is `rfl`,
`rep_chiralBasis_equivFun_symm` moves `rep A` inside `equivFun.symm`); `GammaMatrices.lean`
section G `gammaCoordCLM μ` (`gammaCoordCLM_apply`, `gamma_chiralBasis_equivFun_symm`) and
`I_mul_smul_sum_smul_gamma_apply` (`ℏ ≠ 0`: `(I ℏ) • ∑ μ, (-(I/ℏ) η μ μ k μ) • γ^μ u = k̸ u`, the
Dirac operator on a plane wave; used by `diracOperator_sum_planeWave_smul` and
`diracOperator_planeWaveIntegral`). `DiracOperator.lean` now builds its real coordinate maps as
`restrictScalars ℝ` of these. `Restricted/Basic.lean` `aestronglyMeasurable_norm_orbit ν`
(`k ↦ ‖k‖` on any orbit; reviewers rejected rebuilding it inline). Docs: every docstring that
writes `rep (L k) (ψ k)` must say what `ψ`, `k` and `L k` are, in separate short sentences, and
`I` (not `i`) is the imaginary unit where `i` is a chiral index.

`MomentumSpaceSolutions/PlaneWaveIntegral.lean` sections D, E (the integral versions of the
finite expansion's sections E, F; the file now imports `HelicityEquiv`, `SpinOneHalfEquiv`,
`InducedRepresentationCongr`, `InducedUnitaryRepresentationSpinOneHalf`): for any
`e : D.Equiv (littleGroupRep c m q)`, covariance
`planeWaveIntegral_inducedRepresentationCongr_inducedRepresentation` (invariant `ν`, any `ψ`), the
L² version `planeWaveIntegral_inducedRepresentationCongr_inducedUnitaryRepresentation` (any state
of `inducedUnitaryRepresentation`, via `coeFn_inducedUnitaryRepresentation` and
`integral_congr_ae`), its spin-one-half case `planeWaveIntegral_inducedUnitaryRepresentationSpinOneHalf`
(`standardBoost`, the massive orbit measure written with a `local notation "μₘ"` in a `section`, as
in the `InducedUnitaryRepresentation*` files), the explicit `ℂ²` formula
`planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm` (`rfl`), the Dirac equation
`diracOperator_planeWaveIntegral_inducedRepresentationCongr` (integrability of
`rep (L k) (e (ψ k))`); massless: `gamma5_planeWaveIntegral` (any `ψ`, any `ν`, no integrability),
the helicity formula `planeWaveIntegral_inducedRepresentationCongr_helicityEquiv_symm` (`rfl`),
`gamma5_…_helicityEquiv_symm`, `_eq_neg`, `_eq_self`. Helper: `GammaMatrices.lean` section G
`gamma5CoordCLE` (`γ⁵` on chiral coordinates as a `≃L[ℂ]`, built with
`LinearEquiv.ofLinearMap gamma5 gamma5 gamma5_mul_self gamma5_mul_self`), `gamma5CoordCLE_apply`,
`gamma5_chiralBasis_equivFun_symm`. Tip: `rfl` for anything that unfolds through Physlib's
`gamma5 = I • (γ⁰ γ¹ γ² γ³)` hits the maximum recursion depth (`ofInvolutive`, `ofBijective` and
`toContinuousLinearMap` all fail); prove `_apply` by `rw [gamma5CoordCLE,
LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply, LinearEquiv.trans_apply,
LinearEquiv.coe_ofLinearMap]`. In integral proofs add `beta_reduce` after
`integral_congr_ae (ae_of_all _ fun k => ?_)` before `rw [map_smul]`. Docs: for `f : Lp H 2 ν`,
call `f` the state and `⇑f` its wave function (reviewers reject "wave function `f`"); avoid
"such" pointing back several sentences.

Fields determine wave functions (massive, integrals): `MassiveOrbitMeasure.lean` section C
`integral_massiveOrbitMeasure` (`∫ f dν = ∫ (1 / (2 √(‖p‖² + ⟪q, q⟫ₘ))) • f (massiveOrbitEquiv p) dp`),
`integrable_massiveOrbitMeasure_iff`, `ae_massiveOrbitMeasure_iff` (reuse these for any massive
orbit integral). `PlaneWave.lean` `planeWave_of_timeComponent_eq_zero` (time zero: `exp(⟪k⃗, x⃗⟫ / ℏ * I)`).
Scalar `Poincare/PlaneWaveIntegral.lean`: `planeWaveIntegral_sub`, section D
`ae_eq_zero_of_planeWaveIntegral_eq_zero` (`ℏ ≠ 0`, integrable `ψ`, field zero at every event of
time component zero gives `ψ =ᵐ 0`; via the ForMathlib `Integrable.ae_eq_zero_of_fourier_eq_zero`
and `Real.fourier_eq'`, at the event `⟨Sum.elim 0 fun i => -(2 π ℏ) * w i⟩`),
`planeWaveIntegral_eq_zero_iff`, `planeWaveIntegral_inj`. Dirac
`MomentumSpaceSolutions/PlaneWaveIntegral.lean`: `planeWaveIntegral_sub`, section F, the same
three (componentwise via `chiralBasis_equivFun_planeWaveIntegral_apply`, `ae_all_iff` over
`Fin 4`, then `rep` injective). Cites Wikipedia Fourier transform `#Lebesgue_integrable_functions`.
Tips: after `integral_congr_ae (ae_of_all _ fun p => ?_)` use `beta_reduce`; write
`∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂…` with the binder type, else `k` is a vector;
`MeasurableEmbedding.ae_map_iff` (there is no `MeasurableEquiv.ae_map_iff`).

Fields determine wave functions (massless, integrals): `MasslessOrbitMeasure.lean` section C
`ae_masslessOrbitMeasure_iff` (`∀ᵐ p, ∀ hp : p ≠ 0, r (masslessOrbitEquiv ⟨p, hp⟩)`),
`integrable_masslessOrbitMeasure_iff`, `integral_masslessOrbitMeasure` (integrand
`if hp : p = 0 then 0 else (1 / (2 ‖p‖)) • f (masslessOrbitEquiv ⟨p, hp⟩)` on all of `P`; reuse
these for any massless orbit integral). `PlaneWave.lean`
`exists_timeComponent_eq_zero_forall_planeWave_eq` (`ℏ ≠ 0`, any `d`: an event of time zero where
every plane wave is the Fourier kernel `exp(-2π I ⟪k⃗, w⟫)`; both the massive and massless
injectivity proofs now use it). Scalar `PlaneWaveIntegral.lean` section E (sections D, E are
`section MassiveOrbit` / `MasslessOrbit`, since both name the shell hypothesis `hm`):
`ae_eq_zero_of_planeWaveIntegral_masslessOrbitMeasure_eq_zero`, `_eq_zero_iff`, `_inj`. Dirac
`MomentumSpaceSolutions/PlaneWaveIntegral.lean` section F: the same three, and the massive and
massless versions share the private `ae_eq_zero_of_forall_ae_chiralBasis_equivFun_eq_zero`.
Tips: `{p : P // p ≠ 0}` and `↥({0}ᶜ : Set P)` are defeq but `rw` with Mathlib's subtype lemmas
(`map_comap_subtypeVal`, `integral_subtype_comap`, `integrableOn_iff_comap_subtypeVal`) fails;
use them through `.trans` / a `have` with the type written out.

`W²` is a Casimir of the little algebra (any `ρ`): `PauliLubanski.lean` section H
`lie_pauliLubanski` (`⁅X, W^ν(p)⁆ = W^ν(⟨X.1 *ᵥ p.val⟩) - ∑ μ, X.1 ν μ • W^μ(p)`, any `X`, `p`),
`lie_pauliLubanski_of_mulVec_eq_zero` (`X p = 0`) and `lie_pauliLubanski_pauliLubanski`
(`⁅W^μ, W^ν⁆ = -∑ σ, (W^μ).1 ν σ • W^σ`: the components close); section B gained
`pauliLubanski_zero`. `PauliLubanskiSquare.lean` section D:
`mul_pauliLubanskiSquare_sub_pauliLubanskiSquare_mul` (commutator with `ρ X` only sees the moved
momentum), `commute_pauliLubanskiSquare_of_mulVec_eq_zero` and
`commute_pauliLubanski_pauliLubanskiSquare`. Helpers: `Coordinates.lean`
`eq_of_boostCoordinates_eq_of_rotationCoordinates_eq` (ext by coordinates), new
`LorentzAlgebra/Basic.lean` `minkowskiMatrix_mul_apply_eq_neg` (`η νν X ν μ = -(η μμ X μ ν)`;
proved via `minkowskiMatrix.as_diagonal`, reviewers reject unfolding `minkowskiMatrix`) and
`sum_sum_minkowskiMatrix_mul_smul_eq_zero` (contraction with any symmetric family `S μ ν` in an
ℝ-module vanishes; reviewers wanted it out of the `W²` proof; reuse it); cites Wikipedia Lorentz
group `#Lie_algebra`. `Vector/Basic.lean` `val_eq_zero_iff` (`v.val = 0 ↔ v = 0`; use
`(val_eq_zero_iff ⟨X.1 *ᵥ p.val⟩).1 h`, reviewers rejected a repeated `have`; the name
`mk_eq_zero_iff` clashes with `PolarizationSpace.mk_eq_zero_iff` where that is opened). Proof tip: brute-force `4 × 4` bracket identities
with a general `X` time out entrywise (even per generator); compare boost/rotation coordinates
instead (`boostCoordinates_lie`, `rotationCoordinates_lie`, a first `simp only` pushing the
linear maps through and using the generator values, then `simp` with `basis_repr_boost`,
`basis_repr_rotation`, `space_comps`; ~1 s). `rw [Finset.sum_comm]` rewrites both sides of
`T = -T`; use `conv_lhs`. `set W := fun μ => …` does not abstract under binders: rewrite the
`have`s back with `simp only [hW] at …` before the final `simp`.

Contraction forms of the spinor generators for every `X`: frontier `LorentzAlgebra/Basis.lean`
section C `eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation` (a real-linear `f` on
`lorentzAlgebra` equals `X ↦ ∑ μ ν, (η μμ X μ ν) • S μ ν` once it does on `boost i`, `rotation i`;
reuse it for any formula of the form `X_{μν} S^{μν}`), and section A `rotation_val_apply` (entries
of `rotation i` with the cyclic axes `i + 1`, `i + 2`; use it with `-rotation_val` instead of
unfolding `rotationGenerator`, reviewers reject the unfolding). `LeftHandedWeylRepresentation.lean` section
B `leftHandedWeylRepresentation_eq_sum` (`(1/4 : ℝ) • ∑∑ (η μμ X μ ν) • (σ μ * (η νν • σ ν))`),
`DualRightHandedWeylRepresentation.lean` section B `dualRightHandedWeylRepresentation_eq_sum`
(`(η μμ • σ μ) * σ ν`), `DiracRepresentation.lean` section B `diracRepresentation_eq_sum`
(`γ^μ γ^ν`) and `diracRepresentation_eq_sum_mul_sub_mul` (`(1/8) (γ^μ γ^ν - γ^ν γ^μ)`, via
`sum_sum_minkowskiMatrix_mul_smul_eq_zero`; reviewers rejected the name `_eq_sum_commutator`,
since `commutator` is not in the statement and is a group notion in Mathlib). Real scalars (`ℝ`), no casts. Cites Peskin–Schroeder
§3.2 and Wikipedia Bispinor `#Gamma_matrices` (`σ^{μν} = -(i/4)[γ^μ, γ^ν]`). Proof tips: apply the
helper to `ρ.toLinearMap` (needs the local `LieRing.ofAssociativeRing` instance for matrices);
move `1/4` inside with `rw [Finset.smul_sum]; simp_rw [Finset.smul_sum, smul_comm (1/4 : ℝ)]`;
boosts: `simp [Fintype.sum_sum_type, boost_val_apply, -boost_val, minkowskiMatrix.inl_0_inl_0,
minkowskiMatrix.inr_i_inr_i]` then `gamma_mul_gamma_of_ne` / `pauliMatrix_inl_zero_eq_one` and
`module`; rotations: `fin_cases i`, `rotation_val_apply`, the explicit Pauli matrices, closing with
`(try constructor) <;> ring_nf <;> simp only [I_sq] <;> ring`.

Massive spin `j` (first step): `Relativity/SL2C/HomogeneousPolynomialRepresentation/Basic.lean`,
`Lorentz.SL2C.homogeneousPolynomialRepresentation n : Representation ℂ SL(2, ℂ)
(MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n)` (spin `n / 2`, the `(n / 2, 0)` representation;
`A` substitutes `X i ↦ ∑ j, A j i • X j`, built as `(aeval _).toLinearMap.restrict`, so degree one
is `ψ ↦ A ψ`); `coe_…_apply` (`rfl`), `coe_…_X_pow_mul_X_pow` (monomials of degree `a + b`, with
membership `(isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)`), `_zero_apply` (trivial),
`_neg_one_apply` (`(-1) ^ n`, via Mathlib's `IsHomogeneous.aeval_smul`), `_rotationAxis_two_X_pow_mul_X_pow`
(phase `exp(I (b - a) θ / 2)`, spin component `(a - b) / 2`), `_rotationAxis_two_pi_apply`.
`HomogeneousPolynomialRepresentation/HelicityRep.lean`: `_smul_X_one_pow` (the massless little
group acts on the line of `X 1 ^ n` by `helicityRepresentation c hE n`, helicity `-n / 2`);
reviewers rejected it in `Basic.lean`, since it made that `SL2C` base file import the mass-shell
hierarchy. `OneEquiv.lean` (named after its definition; reviewers rejected `LeftHandedWeylEquiv`):
`homogeneousPolynomialRepresentationOneEquiv : LeftHandedWeyl.rep.Equiv (… 1)` (`basis i ↦ X i`,
from `Module.Basis.span (linearIndependent_X (Fin 2) ℂ)` and Mathlib's
`homogeneousSubmodule_one_eq_span_X`; intertwining closes by `simp`), `_basis`, `coe_…_apply`
(`∑ i, ψ.val i • X i`), `_rep_apply`. `RotationAxis.lean` gained `coe_rotationAxis_two_zero_zero`
(`exp(-(θ/2) I)`) and `_zero_one`. Cites Wikipedia Representation theory of SU(2)
`#Action_on_polynomials` (it substitutes `U⁻¹ z`, an equivalent convention). Tips: `MvPolynomial.coeff`
is not visible under `module`, write `p.coeff 0`; `linearIndependent_X` takes `σ R` explicitly;
`totalDegree_zero_iff_isHomogeneous` takes `σ` explicitly; `Basis` is `Module.Basis`.

Massive spin `j`, the `2 j + 1` states: the basis of monomials is the ForMathlib
`MvPolynomial.homogeneousSubmoduleFinTwoBasis R n : Module.Basis (Fin (n + 1)) R
(homogeneousSubmodule (Fin 2) R n)` (any commutative ring; vector `k` is `X 0 ^ (n - k) * X 1 ^ k`;
`coe_…`, `_zero` (`X 0 ^ n`), `_last` (`X 1 ^ n`)) in `RingTheory/MvPolynomial/Homogeneous.lean`,
with `MvPolynomial.linearIndependent_X_pow_mul_X_pow`,
`homogeneousSubmodule_fin_two_eq_span_X_pow_mul_X_pow` (any commutative semiring; via Mathlib's
`homogeneousSubmodule_eq_finsupp_supported`, `AddMonoidAlgebra.supported_eq_span_single`,
`basisMonomials`) and `finrank_homogeneousSubmodule_fin_two` (`n + 1 = 2 j + 1`, any field).
Reviewers rejected the basis as a `Lorentz.SL2C` definition (it never uses the representation),
the bare polynomial facts in the physics namespace, and a physics wrapper restating the finrank.
The physics is in `HomogeneousPolynomialRepresentation/Basic.lean` section D (vector `k` has spin
component `n / 2 - k`): z rotations on it
(`homogeneousPolynomialRepresentation_rotationAxis_two_homogeneousSubmoduleFinTwoBasis`, phase
`exp(((2 k - n) θ / 2) I)`), diagonal in it (`toMatrix_homogeneousPolynomialRepresentation_rotationAxis_two`),
on coordinates (`homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_rotationAxis_two`:
coordinate `l` times its phase; reuse it, e.g. for `SU(2)` irreducibility; reviewers rejected
the computation inline), and one-dimensional weight spaces
(`forall_homogeneousPolynomialRepresentation_rotationAxis_two_apply_eq_smul_iff`: phase for every
`θ` iff a multiple of vector `k`; proof evaluates at `θ = π / (l - k)`). Tips: `monomial_mul` is
deprecated (`monomial_mul_monomial`), `Set.mem_setOf_eq` is `Set.mem_ofPred_eq`,
`Finsupp.smul_apply` is root `smul_apply`; give `LinearMap.toMatrix_mulVec_repr` both bases
explicitly (else `DecidableEq ?m` is stuck); a 92-character lemma name fits a line only at
column 8 (`have h1 :=` then the name on its own line).

Massive spin `j`, irreducibility: `HomogeneousPolynomialRepresentation/Basic.lean` section D
`homogeneousSubmoduleFinTwoBasis_repr_rotationAxis_two_pi_div` (rotation by `π / (l - k)`:
coordinate `l` gets minus the phase of `k`; the iff proof now uses it, reuse it rather than
redoing the `hphase` computation; the name drops `homogeneousPolynomialRepresentation` because
the full name passes 100 characters even at column 8); section E
`homogeneousPolynomialRepresentation_homogeneousSubmoduleFinTwoBasis_zero` (`A` on `X 0 ^ n`:
amplitudes `choose n l * A00 ^ (n - l) * A10 ^ l`, via `add_pow`, `Finset.sum_range`,
`smul_eq_C_mul`, `ring`) and
`homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply_zero` (amplitude
of `A (b k)` on `X 0 ^ n` is `A00 ^ (n - k) * A01 ^ k`, via the new ForMathlib
`MvPolynomial.homogeneousSubmoduleFinTwoBasis_repr_apply_zero_eq_eval`: coordinate along
`X 0 ^ n` = value at `(1, 0)`; reviewers rejected `_repr_zero` and `..._representation_zero`,
which read as the zero polynomial / the `n = 0` representation). New
`HomogeneousPolynomialRepresentation/Irreducible.lean` (reviewers wanted irreducibility, a named
property, in its own file rather than a section of `Basic.lean`):
`repr_smul_homogeneousSubmoduleFinTwoBasis_mem_of_forall_rotationAxis_two` (a subspace kept by
z rotations contains `repr f l • b l` for each of its `f`; strong induction on
`(b.repr f).support.card`),
`eq_bot_or_eq_top_of_forall_homogeneousPolynomialRepresentation_rotationAxis_apply_mem` (kept by
y and z rotations: `⊥` or `⊤`; uses `rotationAxis 1 (π / 2)`), the `SU(2)` version
`eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_homogeneousPolynomialRepresentation_apply_mem`
(name on its own line after `lemma`, exactly 100 characters) and
`isIrreducible_homogeneousPolynomialRepresentation` (`SL(2, ℂ)`; needs a `Nontrivial` instance
from `(homogeneousSubmoduleFinTwoBasis ℂ n).ne_zero 0`, and the import
`Mathlib.RepresentationTheory.Irreducible`). Tips: `set b := homogeneousSubmoduleFinTwoBasis ℂ n`
blocks `simp` with lemmas stated on the full name; add `b` (and any `set` angle `θ`, phase `p`)
to the `simp only` list; `Finsupp.sub_apply` is deprecated, use root `sub_apply`.

Massive spin `j`, unitarity: `HomogeneousPolynomialRepresentation/SpinStateBasis.lean`,
`Lorentz.SL2C.spinStateBasis n` (vector `k` is `X 0 ^ (n - k) * X 1 ^ k / √((n - k)! k!)`, the
`|j, n/2 - k⟩`; Mathlib's `Basis.unitsSMul` of the monomial basis), `spinStateBasis_apply`,
`_zero`, `spinStateBasis_repr_apply` (coordinate = `√((n - k)! k!)` times the monomial one), z
phases (`homogeneousPolynomialRepresentation_rotationAxis_two_spinStateBasis`), rotated spin-up
amplitudes `√(choose n l) A00 ^ (n - l) A10 ^ l`, their overlap `((star A.1 * B.1) 0 0) ^ n` (any
`SL(2, ℂ)` matrices), `span_homogeneousPolynomialRepresentation_spinStateBasis_zero_eq_top`
(rotated spin-up states span, via the `SU(2)` irreducibility lemma, so no Vandermonde argument),
`star_spinStateBasis_equivFun_dotProduct_homogeneousPolynomialRepresentation` (SU(2) keeps
`star f ⬝ᵥ g` in these coordinates; two `LinearMap.ext_on` on the sesquilinear form
`((innerₛₗ ℂ).comp φ).compl₂ φ`, `φ` the coordinates in `EuclideanSpace`) and
`toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup`. The inner product is `n!` times
the Bombieri inner product (Wikipedia Bombieri norm, `wikipedia_bombieri_norm`). Tips: the
coherent-overlap lemma name is 95 characters, use it through a local `have hov :=` with the name
on its own line; the `SU(2)` irreducibility lemma name only fits alone at column 4
(`rcases` then the name on the next line); `Module.End.mul_apply`/`one_apply` are deprecated, use
`mul_apply_eq_comp`/`one_apply_eq_self`; `LinearMap.mk₂'ₛₗ_apply` failed to rewrite a local
`mk₂'ₛₗ` form (instance mismatch), so the form is built from `innerₛₗ` and unfolded by `simp only`
with `innerₛₗ_apply_apply`, `WithLp.coe_symm_linearEquiv`, `EuclideanSpace.inner_toLp_toLp`.

Massive spin `j` little-group representation: `MassShell/RestMomentum/SpinRep.lean`,
`Lorentz.Vector.spinRepresentation c m n` (lifted little group of `restMomentum c m` on
`EuclideanSpace ℂ (Fin (n + 1))`, `A ↦ Matrix.toEuclideanCLM (LinearMap.toMatrix (spinStateBasis n)
(spinStateBasis n) (homogeneousPolynomialRepresentation n A.1))`; no mass hypothesis in the
definition). Lemmas: `_apply` (`rfl`), `ofLp_…_apply` (`Matrix.mulVec`; write it, not `*ᵥ`, which
is ambiguous with Physlib's `CoMod`/`ContrMod` notation under `namespace Lorentz`),
`spinRepresentation_toLp_equivFun` (acts on `spinStateBasis` coordinates of polynomials; reuse it
to move between the two pictures), `continuous_spinRepresentation_apply` (joint, as
`inducedUnitaryRepresentation` needs), `norm_…`, `inner_…` (`m ≠ 0`, via
`toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup` and `Unitary.map_mem`), `…_rotationAxis_two_single` (phase `exp(((2k - n) θ / 2) I)`),
`…_rotationAxis_two_pi` (`(-1) ^ n • v`), `isIrreducible_spinRepresentation` (`m ≠ 0`, via the
`SU(2)` lemma) and `spinRepresentation_one_apply_eq_spinOneHalfRepresentation_apply` (`n = 1`;
reviewers read a bare `_one` as evaluation at the identity, so say `n = 1` in the name). Helpers:
`SpinStateBasis.lean` section D `continuous_toMatrix_homogeneousPolynomialRepresentation` and
section E `toMatrix_homogeneousPolynomialRepresentation_one_eq_coe` (`= A.1`); ForMathlib
`MvPolynomial.homogeneousSubmoduleFinTwoBasis_repr_apply` (coordinate = coefficient of
`single 0 (n - k) + single 1 k`) and the new `Mathematics/ForMathlib/Topology/Algebra/MvPolynomial.lean`
`MvPolynomial.continuous_coeff_aeval` (coefficients of `aeval (f t) p` are continuous when those of
`f t i` are; induction on `p`). Tips: Mathlib's `coeff` now takes the polynomial first
(`p.coeff s`); `coeff_add`/`coeff_smul` are `AddMonoidAlgebra.coeff_add`/`coeff_smul_apply`;
`if_neg`, `ite_cond_eq_false`, `LinearEquiv.coe_coe`, `continuous_subtype_val` are deprecated
(use `simp only [h, ↓reduceIte]`, `LinearEquiv.coe_toLinearMap`, `continuous_subtypeVal`).
`EuclideanSpace ℂ (Fin 2)` and `Fin (1 + 1)` unify, so `n = 1` statements typecheck directly.

Massive spin `j` on `L²`: `Poincare/InducedUnitaryRepresentationSpin.lean`,
`ISL2C.inducedUnitaryRepresentationSpin ℏ c hm n` (`standardBoost`, `massiveOrbitMeasure` via the
same `local notation "μₘ"` as the spin one-half file, `spinRepresentation c m n`). Lemmas:
`coeFn_…` (a.e. the induced representation), `_eq_smul` (Wigner matrix in `spinStateBasis`),
`_ofTranslation`, `_ofSL2C_of_mem` (an `SU(2)` element acts by `spinRepresentation`),
`_ofSL2C_rotationAxis_two_pi` (`= (-1) ^ n • f`), `norm_…`, `inner_…`, and
`inducedUnitaryRepresentationSpin_one_eq_inducedUnitaryRepresentationSpinOneHalf` (`n = 1` is `inducedUnitaryRepresentationSpinOneHalf`).
All proofs copy the spin one-half ones with the `spinRepresentation` lemmas.

Massive spin `j`, Lie-algebra side: `Relativity/LorentzAlgebra/HomogeneousPolynomialRepresentation.lean`,
`lorentzAlgebra.homogeneousPolynomialRepresentation n : lorentzAlgebra →ₗ⁅ℝ⁆ Module.End ℂ
(homogeneousSubmodule (Fin 2) ℂ n)`, `f ↦ ∑ i, ∑ k, (ρ_L Y) k i • (X k * pderiv i f)` (Mathlib's
`pderiv`; the Lorentz-algebra element is `Y`, since `X` is the polynomial variable). Lemmas:
`coe_…_apply`, `_zero_apply` (`n = 0` acts by zero),
`homogeneousPolynomialRepresentationOneEquiv_leftHandedWeylRepresentation_mulVec` (`n = 1` is
`ρ_L` through `OneEquiv`), `_rotation_two_homogeneousSubmoduleFinTwoBasis` (`J_z` on basis vector
`k` is `-I (n/2 - k)`, via Mathlib's `X_mul_pderiv_monomial`),
`sum_…_rotation_mul_self` (`∑ ρ(J_j)² = -(n/2)(n/2+1)`, via the Euler operator and Mathlib's
`IsHomogeneous.sum_X_mul_pderiv`), `pauliLubanskiSquare_…_restMomentum` (`(n/2)(n/2+1)(m c)²`)
and `_masslessMomentum` (`0`). Not proved: that it is the derivative of the group representation
(the docs say so). Proof tips: expand with `simp [..., Fin.sum_univ_two, pderiv_X, smul_eq_C_mul,
pderiv_comm 1 0 f (as h), div_eq_mul_inv]`, then `ring_nf`, rewrite with local `have`s
`C I ^ 4 = 1` (`← map_pow, I_pow_four, map_one`) and `C I ^ 2 = -1`, `ring` (`ring` cannot see
`C I * C I = -1` otherwise; reviewers rejected these as private lemmas in the physics file, a
little math result); for the scalar at the end
rewrite the target scalar by `show … = -(1/4) * (n * n + 2 * n) by ring` and push `C` through with
`map_mul`, `map_natCast`; `ext f` on `Module.End` of a submodule goes down to coefficients, use
`LinearMap.ext fun f => Subtype.ext ?_`.

Unitary spin equivalences on `L²`: `Poincare/InducedUnitaryRepresentationCongr.lean`,
`ISL2C.inducedUnitaryRepresentationCongr ℏ L hL e he hD hD' hD₂ hD₂' μ` (`e : D.Equiv D'` with
`he : ∀ v, ‖e v‖ = ‖v‖`; built as Mathlib's `ContinuousLinearMap.compLpₗ` of the
`LinearIsometry` of `e`, no `toLp`), `coeFn_…` (a.e. `inducedRepresentationCongr`),
`_inducedUnitaryRepresentation` (unbundled intertwining), `_symm` (`rfl`, takes any norm proof
for `e.symm`), `norm_…`, `inner_…`, `_refl`, `_trans`, and
`inducedUnitaryRepresentationEquiv_trans_inducedUnitaryRepresentationCongr`. The argument order
puts `e` before `hD` so `D` is inferred (passing `continuous_snd` for the trivial `D` works).
`RestMomentum/SpinZeroEquiv.lean`: `Lorentz.Vector.spinZeroEquiv c m` (`Representation.trivial`
on `ℂ` ≅ `spinRepresentation c m 0` on `ℂ¹`, via `LinearEquiv.funUnique` and `WithLp.linearEquiv`),
`_apply`, `_symm_apply` (`rfl`), `norm_spinZeroEquiv_apply`. `SpinRep.lean` section F
`spinRepresentation_zero_apply` (trivial). `InducedUnitaryRepresentationSpin.lean` section E
(now imports `…SpinZero` and `…Congr`): `coeFn_inducedUnitaryRepresentationSpin_zero_eq_smul` and
`inducedUnitaryRepresentationSpin_zero_inducedUnitaryRepresentationCongr` (spin `0` = scalar action
through `spinZeroEquiv`).

The explicit massive Dirac spinors: `StandardBoost.lean` section B gained
`conjTranspose_coe_standardBoost_inv`, `coe_standardBoost_mul_self` (`= (m c)⁻¹ • P`),
`coe_standardBoost_inv` (`(L p)⁻¹ = s⁻¹ • ∑ (p + q) μ • σ μ`, via `SpecialLinearGroup.coe_inv`,
Mathlib's `adjugate_smul` and `adjugate_sum_pauliSelfAdjoint'`) and
`coe_standardBoost_inv_mul_self` (`= (m c)⁻¹ • P̄`, via `adjugate_mul_distrib`). New
`Fermions/Dirac/MomentumSpaceSolutions/USpinor.lean`: `Fermion.Dirac.uSpinor c hm p :
EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] Dirac` (`0 < m`; `rep (standardBoost c hm p)` of
`(spinOneHalfEquiv c hm.ne').symm ξ`, i.e. `(ξ, ξ)` boosted; no `√(m c)` factor, so `u = (ξ, ξ)` at
rest), `uSpinor_apply` (`rfl`), `uSpinor_restMomentum`, `uSpinor_mem_momentumSpaceSolutions`,
`existsUnique_uSpinor_eq` (every solution at `p` is `u(p)` of one spin state),
`uSpinor_apply_eq_mk` (`(B ξ, B⁻¹ ξ)` for every `p`), `uSpinor_apply_of_mem_massShell`
(`(X ξ / s, X̄ ξ / s)` with the `(p + q)` Pauli sums, Peskin–Schroeder's form up to `√(m c)`),
`rep_uSpinor_apply` (an `SU(2)` rotation gives
the spinor at the rotated momentum with the rotated spin state), `star_left_dotProduct_dualRight_uSpinor`
(`ψ†χ = ‖ξ‖²` at every `p`, so `ū u = 2 ‖ξ‖²`) and
`star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor` (`u†u = 2 p⁰/(m c) ‖ξ‖²`).
Cites Steane eqs. (80), (82), (92) (ar5iv `#S6.E80`, `#S6.E82`, `#S6.E92`). Tips: `inner_self_eq_norm_sq_to_K`
gives an `RCLike.ofReal` cast; rewrite with `RCLike.ofReal_eq_complex_ofReal` before
`Complex.ofReal_pow`; in this file `smul_add` is ambiguous, use `_root_.smul_add`; `Matrix.smul_mulVec`
for `(a • M) *ᵥ v`. Positive definiteness of the boost matrices (so they are *the* positive square
roots in Mathlib's sense, e.g. `CFC.sqrt`) is not proved. Reviewers want docs to write `‖ξ‖²`
(as the Lean statements do), not `ξ†ξ`, and each key-results entry to describe exactly the
statement of the lemma it names.

The antiparticle spinors `v(p)`: `MomentumSpaceSolutions/Basic.lean` section F (old F is now G)
`gamma5_apply_mem_momentumSpaceSolutions_neg_iff` (`γ⁵ u` solves the equation for `-m` iff `u`
solves it for `m`; the massless `gamma5_apply_mem_momentumSpaceSolutions_zero` is now its
corollary). New `MomentumSpaceSolutions/VSpinor.lean`: `Fermion.Dirac.vSpinor c hm p :=
-(gamma5 ∘ₗ uSpinor c hm p)` (`0 < m`), `vSpinor_apply` (`rfl`), `vSpinor_apply_eq_rep` (boost of
`(η, -η)` from rest), `vSpinor_restMomentum`, `vSpinor_mem_momentumSpaceSolutions` (mass `-m`),
`existsUnique_vSpinor_eq`, `vSpinor_apply_eq_mk` (`(B η, -B⁻¹ η)`), `vSpinor_apply_left` /
`_dualRight` (`= u.left`, `= -u.dualRight`; reuse them for bilinears),
`vSpinor_apply_of_mem_massShell`, `rep_vSpinor_apply` (rotations, `η` turns by
`spinOneHalfRepresentation`), `star_left_dotProduct_dualRight_vSpinor` (`-‖η‖²`, so `v̄ v = -2 ‖η‖²`),
the density `v†v = 2 p⁰/(m c) ‖η‖²` and the orthogonality `ū v = 0`
(`star_left_dotProduct_dualRight_add_star_dualRight_dotProduct_left_uSpinor_vSpinor`; its key-results
entry drops the `Fermion.Dirac.` prefix to fit 100 characters). Helpers: `GammaMatrices.lean`
section F `gamma5_gamma5_apply` (`γ⁵ (γ⁵ u) = u`, `@[simp]`; now used for `LinearEquiv.ofInvolutive
gamma5` and the definite-chirality lemma, reuse it), `Weyl/DualRightHanded.lean` section A
`val_neg`, `neg_mk` (`-⟨v⟩ = ⟨-v⟩`, use it instead of a closing `rfl`). Cites Steane §VI after
Table IV (ar5iv `#S6.T4`: `ϕ_R = -χ_L` at rest are the antiparticle half). Tip: in
`MomentumSpaceSolutions/Basic.lean`, `neg_smul` resolves to the Lorentz-vector one, write
`_root_.neg_smul`.

Spin matrices in the orthonormal basis: `LorentzAlgebra/HomogeneousPolynomialRepresentation.lean`
(now imports `SpinStateBasis.lean`) section E: `toMatrix_homogeneousPolynomialRepresentation_rotation_zero_apply`
/ `_one_apply` / `_two_apply` (entries of `LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
(ρ (rotation i)) l k`; x and y only for `l + 1 = k` or `k + 1 = l`, with
`√(n/2 (n/2+1) - (n/2 - k)(n/2 - l))` = `√(j(j+1) - m m')`; `I` times them are Wikipedia's spin
matrices, Spin (physics) `#Higher_spins`, `wikipedia_spin_physics`, `a = l + 1`, `b = k + 1`),
`conjTranspose_toMatrix_homogeneousPolynomialRepresentation_rotation` (anti-Hermitian) and
`isHermitian_I_smul_toMatrix_…`. The x/y proofs share the private
`toMatrix_homogeneousPolynomialRepresentation_apply_of_diag_eq_zero` (any `Y` whose Weyl matrix has zero
diagonal; the factorial/square-root identity is one inline `have key`, used for both neighbours).
ForMathlib `RingTheory/MvPolynomial/Homogeneous.lean` section C:
`coeff_X_zero_mul_pderiv_one_homogeneousSubmoduleFinTwoBasis` (`if l + 1 = k then k`) and
`coeff_X_one_mul_pderiv_zero_…` (`if k + 1 = l then n - k`). Tips: `MvPolynomial.coeff` is
`AddMonoidAlgebra.coeff`, and `AddMonoidAlgebra.coeff_add`/`coeff_smul_apply` leave terms that
lemmas stated with `.coeff p m` no longer match; push linear combinations through
`← lcoeff_apply ℂ`, `map_smul`, `map_add` instead; inside `namespace lorentzAlgebra`, write
`Matrix.neg_apply` (bare `neg_apply` fails); `rw` of `n` in a goal with `k : Fin (n + 1)` fails
(motive), rewrite the real cast `(n : ℝ)` with `exact_mod_cast` instead.

`W²` at every four-momentum in representations of one chirality: `PauliLubanskiSquare.lean`
section E `pauliLubanskiSquare_of_boost_eq_smul_rotation` (any `ρ` into a ring with `[Algebra ℂ A]`
besides `[Algebra ℝ A]`, `a : ℂ` with `a ^ 2 = -1`, `ρ (boost i) = a • ρ (rotation i)`:
`W²(p) = (-⟪p, p⟫ₘ) • ∑ j, ρ(J_j)²`; no commutation relations needed, the mixed terms cancel
as anticommutators). The chirality lemmas: `leftHandedWeylRepresentation_boost_eq_smul_rotation`
(`a = -I`), `dualRightHandedWeylRepresentation_boost_eq_smul_rotation` (`a = I`),
`homogeneousPolynomialRepresentation_boost_eq_smul_rotation` (`a = -I`, section A). The left-handed
`W²` brute-force proof is now a corollary. `HomogeneousPolynomialRepresentation.lean` section D:
`pauliLubanskiSquare_homogeneousPolynomialRepresentation` (`(n/2 (n/2+1) ⟪p, p⟫ₘ) • 1` at every
`p`), `_of_mem_massShell`, `_eq_zero`; `_restMomentum` and `_masslessMomentum` are now one-line
corollaries (the null-rotation block proof is gone). Cites Wikipedia Representation theory of the
Lorentz group `#(m,_n)-representations_of_so(3;_1)`
(`wikipedia_representation_theory_of_the_lorentz_group`; `π(K_i) = -i π(J_i)` on `(m, 0)`). Proof
tips: in `A` keep ℝ- and ℂ-scalars apart (no `IsScalarTower` needed): `generalize p⁰ • S i = U`,
then `mul_smul_comm a`, `smul_mul_assoc a`, `smul_mul_smul_comm`, `← sq a`, `module`; on
`Module.End` finish with `LinearMap.ext`, `one_apply_eq_self`, `← Complex.coe_smul`.

Massive spin one on polarization vectors: `MassShell/RestMomentum/SpinOneRep/Basic.lean` (was
`SpinOneRep.lean`, moved unchanged),
`Lorentz.Vector.spinOneRepresentation c hm` (`hm : m ≠ 0` is an argument of the definition: for
`m = 0` the little group is all of `SL(2, ℂ)` and the spatial block is not multiplicative) on
`EuclideanSpace ℂ (Fin 3)`, `A ↦ Matrix.toEuclideanCLM (Matrix.of fun i j => ((toLorentzGroup
A.1).1 (inr i) (inr j) : ℂ))` (write `Matrix.of`: a bare `fun i j` makes `*` pointwise). Lemmas:
built on `RestMomentum/Basic.lean` section D `littleGroupToRotations c hm` (the bundled hom
`A ↦ ⟨toLorentzGroup A.1, _⟩` from the lifted little group to `Rotations 3`,
`coe_littleGroupToRotations` is `rfl`; reviewers rejected rebuilding that subtype in proofs) and
`of_toLorentzGroup_inr_inr_eq_map` (`rfl`: the spatial block is
`(ofSpecialOrthogonal.symm (littleGroupToRotations c hm A)).1.map Complex.ofRealHom`; reviewers
wanted it in `Basic.lean`, since it does not mention the representation; `map_one'`/`map_mul'`
come from it, `map_one`/`map_mul` and `Matrix.map_mul`, as reviewers rejected an entrywise
proof; reuse both; reviewers want the docstring of a definition with no standard name, such as
`littleGroupToRotations`, to say why it is needed and which familiar map it is, here the
`SU(2) → SO(3)` covering restricted to the lifted little group),
`_apply`, `ofLp_…_apply` (`rfl`), `spinOneRepresentation_toLp_ofReal_spatialPart` (on real vectors
it is `toLorentzGroup A • v` on the spatial part, via the new `LorentzGroup/Rotations.lean`
`spatialPart_rotation_smul`), `continuous_…_apply`, `norm_…`, `inner_…` (via
`RestMomentum/Basic.lean` section D `of_toLorentzGroup_inr_inr_mem_unitaryGroup`, public, also
from the `_eq_map` lemma; reviewers rejected it as a private lemma in `SpinOneRep.lean`, since it
does not mention the representation),
`_rotationAxis_two_single_two`
(`J_z = 0`), `_rotationAxis_two_toLp` (`toLp ![1, s * I, 0]`, `s : ℤˣ`, phase `exp(-(s θ) I)`,
`J_z = s`), `_rotationAxis_two_pi` (`= v`, bosonic). Helper `SL2C/Basic.lean`
`continuous_toLorentzGroup` (entries via Physlib's `toLorentzGroup_eq_trace`; reuse it). Cites
Wikipedia Spherical basis `#Basis_definition` (`wikipedia_spherical_basis`). The overview relates it
to `PolarizationSpace.complexLittleGroupRep (restMomentum c m)` (equivalent by
`polarizationEquiv`, see below). Tips: `rw [OneMemClass.coe_one]` inside `⟨toLorentzGroup (1 : H).1, proof⟩` fails
(motive), so go through `littleGroupToRotations` and its `map_one`;
`spatialPart` is an `abbrev`, so `simp` unfolds it before `spatialPart_rotation_smul` fires: use
`exact_mod_cast` with that lemma; real to complex matrices with `Matrix.map Complex.ofRealHom`
(`Matrix.map_mul` needs a ring hom).

Spin one, vectors = spin states: `RestMomentum/SpinOneEquiv.lean`,
`Lorentz.Vector.spinOneEquiv c hm : (spinOneRepresentation c hm).Equiv (spinRepresentation c m 2)`,
the `Unitary.linearIsometryEquiv` of `Matrix.toEuclideanCLM sphericalBasisMatrix`.
New `Mathematics/Modules/SphericalBasisMatrix.lean` (namespace `Matrix`, like Physlib's
`crossProductMatrix`; reviewers rejected it in `RestMomentum/`, since no statement mentions the
rest momentum, and in `PauliMatrices/`, since the matrix is not built from Pauli matrices):
`Matrix.sphericalBasisMatrix` (Cartesian to spherical components
`-(w 0 - I w 1)/√2`, `w 2`, `(w 0 + I w 1)/√2`, the amplitudes of `J_z = 1, 0, -1`),
`sphericalBasisMatrix_mulVec`, `_mem_unitaryGroup`, `conjTranspose_sphericalBasisMatrix_mulVec`
(explicit inverse; reviewers rejected the name `_mulVec_inverse` for a statement without an
inverse), `sphericalBasisMatrix_mulVec_conjTranspose_mulVec`, `_mulVec_one_I_zero`,
`_mulVec_one_neg_I_zero` (mathematical docs only, no physics); and in
`PauliMatrices/Basic.lean` section E `PauliMatrix.smul_sum_pauliMatrix_mul_pauliMatrix_inr_one`
(the spinor `(I/2) (w⃗·σ⃗) σ_y` has entries the spherical components over `√2` or `2`; that
file now imports the mathematics one). `√2² = 2` is done
inline with Mathlib's `← ofReal_pow`, `Real.sq_sqrt zero_le_two` (reviewers rejected a private
helper for it, a little math result). Lemmas in `SpinOneEquiv.lean`:
`ofLp_spinOneEquiv_apply` (`rfl`), `spinOneEquiv_apply` (components),
`spinOneEquiv_symm_apply`, `norm_…`, `inner_…`, `spinOneEquiv_single_two` (`e_z ↦ single 1 1`),
`spinOneEquiv_toLp_one_I_zero` (`e_x + I e_y ↦ -√2 • single 0 1`) and `_one_neg_I_zero`
(`e_x - I e_y ↦ √2 • single 2 1`). Reviewers wanted the definition's proof short: the
intertwining writes `w` as that spinor and uses these helpers (`σ_y Aᵀ = Aᴴ σ_y` on the lifted
little group is a local `have` there, from `SL2C.mul_pauliMatrix_inr_one_mul_transpose` and
unitarity: reviewers rejected it as a single-use lemma in `RestMomentum/Basic.lean`),
`HomogeneousPolynomialRepresentation/Basic.lean`
`coe_homogeneousPolynomialRepresentation_two_of_eq_sum_smul_X_mul_X` (`A` acts on the matrix of a
quadratic polynomial by `A N Aᵀ`), `SpinStateBasis.lean` section F
`coe_spinStateBasis_two_equivFun_symm` (coordinates `v` give `N = !![v0/√2, v1/2; v1/2, v2/√2]`),
and `RestMomentum/Basic.lean` (now imports frontier `SL2C/Basic.lean`)
`mul_sum_pauliMatrix_mul_conjTranspose` (`A (w⃗·σ⃗) Aᴴ = (R w⃗)·σ⃗` for complex `w`, `R` the spatial
block). Tips: `Unitary.coe_linearIsometryEquiv_apply` is an equality of CLMs; apply it with
`DFunLike.congr_fun`; docstrings of lemmas: one plain sentence, no proof sketch, no inserted
clauses (put the placement of matrix entries in the overview); there is no
`Representation.Equiv.symm_apply_eq`, use `congrArg e.symm h` and `symm_apply_apply`.

Spin one irreducible and on `L²`: new ForMathlib `RepresentationTheory/Irreducible.lean`,
`Representation.Equiv.isIrreducible_iff` (equivalent representations are irreducible together;
via `irreducible_iff_isSimpleModule_asModule`, `IntertwiningMap.equivLinearMapAsModule` and
`IsSimpleModule.congr`; reuse it for any irreducibility through an equivalence; cites Wikipedia
Irreducible representation, `wikipedia_irreducible_representation`).
`RestMomentum/SpinOneRep/Irreducible.lean` `isIrreducible_spinOneRepresentation` (`m ≠ 0`;
`SpinOneRep.lean` became the directory `SpinOneRep/` with `Basic.lean`, since reviewers rejected
the lemma in `SpinOneEquiv.lean` and the proof needs `spinOneEquiv`, which imports `Basic.lean`;
named properties get their own file, like `HomogeneousPolynomialRepresentation/Irreducible.lean`).
New `Poincare/InducedUnitaryRepresentationSpinOne.lean`:
`ISL2C.inducedUnitaryRepresentationSpinOne ℏ c hm` (`standardBoost`, `massiveOrbitMeasure` via
the same `local notation "μₘ"`, `spinOneRepresentation c hm.ne'`), `coeFn_…`, `_eq_smul`
(spatial block of `toLorentzGroup` of the Wigner element), `_ofTranslation`, `_ofSL2C_of_mem`,
`_ofSL2C_rotationAxis_two_pi` (`= f`, bosonic), `norm_…`, `inner_…`, and
`inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr` (mapping by
`spinOneEquiv` at each momentum intertwines it with `inducedUnitaryRepresentationSpin ℏ c hm 2`;
`Fin (2 + 1)` and `Fin 3` unify, so the statement typechecks directly). Proofs copy the spin `j`
file with the `spinOneRepresentation` lemmas.

Proca polarizations at rest = spin one: `RestMomentum/Basic.lean` section A (now imports
`PolarizationSpace/Basic.lean`) `bijective_lift_spatialCLM_restMomentum` (`m ≠ 0`: the spatial
part `lift (spatialCLM 3) _` is a bijection from real polarizations at rest; reviewers wanted it
out of the definition body, and then out of `PolarizationEquiv.lean`, since its statement never
mentions `polarizationEquiv`). New `RestMomentum/PolarizationEquiv.lean` (starts with its
definition): `Lorentz.Vector.polarizationEquiv c hm : (PolarizationSpace.complexLittleGroupRep (restMomentum c
m)).Equiv (spinOneRepresentation c hm)` (`a ⊗ [ε] ↦ a • (spatial part of ε)`; built as
`LinearEquiv.baseChange` of that `ofBijective` and `WithLp.linearEquiv`, then Mathlib's
`TensorProduct.piScalarRight` and `WithLp.linearEquiv`), `polarizationEquiv_tmul_mk`,
`_tmul_mk_basis_inr` (`↦ a • single i 1`), `_symm_apply` (`v ↦ ∑ i, v i ⊗ₜ mk (basis (inr i))`),
`_one_tmul_mk_add_tmul_mk` (circular `e_x + s I e_y ↦ ![1, s I, 0]`, `J_z = s`).
New `RestMomentum/PolarizationIrreducible.lean`: `isIrreducible_complexLittleGroupRep_restMomentum`
(reviewers rejected it inside `SpinOneRep/`, since its statement never mentions
`spinOneRepresentation`, and in `PolarizationEquiv.lean`, since a named property gets its own
file). Docs: say that `e_x`, `e_y` stand for
`basis (Sum.inr 0)`, `basis (Sum.inr 1)` before using them.
Helpers: `PolarizationSpace/Basic.lean` `PolarizationSpace.lift f hf` (linear maps on four-vectors
vanishing on `k` descend; `lift_mk` is `rfl`; use it instead of `Submodule.liftQ`, which gives the
quotient type and instance mismatches with `PolarizationSpace`), `RestMomentum/Basic.lean`
`minkowskiProduct_restMomentum_left` (`= m c v⁰`) and `minkowskiProduct_restMomentum_eq_zero_iff`
(`m ≠ 0`: Lorenz condition at rest iff `v⁰ = 0`), each with a unit check. Cites Wikipedia Proca
action `#Equation` (`wikipedia_proca_action`). Tips: `simp`/`rw` with
`LinearEquiv.ofBijective_apply` does not fire on the base-changed equivalence; close intertwining
goals with `exact` and defeq (as in `polarizationEquiv_tmul_mk`); give the
`baseChange` the type `PolarizationSpace …` only via `lift` (explicit `M :=` fails to synthesize
the module instance); `mk_eq_zero_iff` and `lift_mk` are ambiguous here (`Vector.mk_eq_zero_iff`,
`TensorProduct.lift_mk`): qualify with `PolarizationSpace.`.

Photon plane-wave integral: new directory `Relativity/Poincare/MomentumSpacePotential/` (reviewers
moved it out of `Electromagnetism/Vacuum/`: it is built only from `StandardLorentzTransformation`
and Lorentz vectors, not from `ElectromagneticPotential`). `Basic.lean` holds the definition,
`_def` and the Lorenz condition; `HasFiniteMoments.lean` holds the named property, its accessors
and the two derivative-integrability lemmas (reviewers want a named property in its own file,
not beside its definition). Definition:
`Lorentz.ISL2C.momentumSpacePotential L s ψ k μ = ψ k * ((Λ • e_x) μ + s I (Λ • e_y) μ)`
with `Λ = toLorentzGroup (L k)` (`_def` `rfl`; reviewers reject writing `L k (e_x + …)` in docs,
since `L k` is in `SL(2, ℂ)`: name `Λ` as in the code) and the Lorenz condition
`sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero` (`∑ μ, (η μ μ k μ : ℂ) * Ã k μ = 0`;
reviewers asked for this named object instead of writing the component wave function out in every
statement, and in its own file, one definition per file). The photon file opens these names
selectively (`open Lorentz.ISL2C (…)`; a full open would clash `planeWaveIntegral`). Docs say
"finite moments" (`‖k‖ ^ n` times each component integrable for every `n`), not "falls off faster
than any power" (reviewers: it is a moment condition). `HasFiniteMoments.lean` section A names
the condition `momentumSpacePotential.HasFiniteMoments L s ρ ψ` (reviewers rejected repeating the
four-line hypothesis in six lemmas). The whole file is in the one namespace
`Lorentz.ISL2C.momentumSpacePotential` (reviewers rejected opening and closing a nested
`HasFiniteMoments` namespace), and every lemma is named `HasFiniteMoments.…` for dot notation:
accessors `hψ.integrable μ` and `hψ.integrable_pow_mul_norm n μ` (`‖k‖ ^ n * ‖Ã k μ‖`), and in
section B (the file imports the scalar `Poincare/PlaneWaveIntegral.lean`)
`hψ.integrable_neg_I_div_mul_mul ℏ μ ν` and `hψ.integrable_norm_mul_norm_neg_I_div_mul_mul ℏ μ ν`
(the derivative's amplitude and its first moment are integrable; reuse them; reviewers wanted two
lemmas, not an `∧`, and here, not in the integral file, since they never mention
`planeWaveIntegral`). Inside these, call the scalar lemmas as `ISL2C.integrable_neg_I_div_mul_mul`
(the bare name would resolve to the lemma being defined). Reviewers also rejected the module
overview reading the divergence formula aloud term by term, and docs using `n` or `c`, `E`
unexplained (write "for every natural number `n`", "`c` the speed of light, `E` the energy of
the photon" in every overview and docstring that uses them; likewise "the spacetime index `μ`" or
"along the coordinate `μ`" in every docstring with `μ`, even in a contraction). The style check rejects a key-results
line starting with ` :`; its entries drop the `Lorentz.ISL2C.` prefix to fit. New
`Electromagnetism/Vacuum/PlaneWaveIntegral.lean`: `ElectromagneticPotential.planeWaveIntegral ℏ L ρ
s ψ` (measure `ρ` on the orbit of `masslessMomentum c E 2`; `ν` is kept for field-strength
indices), component `μ` is `Re (Lorentz.ISL2C.planeWaveIntegral ℏ ρ (fun k => Ã k μ) x)`
(`planeWaveIntegral_apply_apply`, `rfl`), `contDiff_planeWaveIntegral`
(`ContDiff ℝ ∞`), `deriv_planeWaveIntegral_apply`,
`deriv_toFieldStrength_eval_planeWaveIntegral` (two-term
`D_σ D_μ` form), the divergence `sum_deriv_toFieldStrength_eval_planeWaveIntegral`
(`Re PWI((-(I/ℏ))² (⟪k, k⟫ₘ Ã ν - k ν ∑ η k Ã))`, as for `harmonicWave`) and Maxwell
`isExtrema_planeWaveIntegral` (reviewers wanted the long Maxwell proof split this way; their
docstrings give the physical content in one or two sentences, reviewers rejected reading the
formula aloud term by term). `HasFiniteMoments` unfolds to
`∀ n μ, Integrable (fun k => ‖k‖ ^ n • Ã k μ) ρ` (the `•` form, since the norm form gives no
measurability; the norm form is `integrable_pow_mul_norm`). Polarization
components `(L k e_x) μ` are not bounded on the orbit, so the hypothesis is on `Ã`, not on `ψ`.
Scalar helpers in `Poincare/PlaneWaveIntegral.lean`: `planeWaveIntegral_finsetSum`,
`deriv_re_planeWaveIntegral` and `contDiff_planeWaveIntegral` (`∀ n ≤ N`, `‖k‖ ^ n * ‖ψ k‖`
integrable gives `C^N`; via Mathlib's `VectorFourier.contDiff_fourierIntegral` on
`ν.map Subtype.val` with `Function.extend Subtype.val ψ 0` and `L = (2 π ℏ)⁻¹ • minkowskiProduct`,
which also covers `ℏ = 0`). That needs `Restricted/Orbit.lean` `measurableSet_orbit` (`d = 3`, from
`mem_orbit_iff`, with unit check) for `MeasurableEmbedding.subtypeVal`; reuse it to move any orbit
integral to `Vector 3`. Tips: `η μ μ * η μ μ = 1` in `ℂ` without a `have`:
`linear_combination (norm := (push_cast; ring)) e * congrArg Complex.ofReal
(minkowskiMatrix.η_apply_mul_η_apply_diag μ)` (reviewers rejected repeating the `exact_mod_cast`
`have`); in the photon file `sub_apply`/`smul_apply` resolve to the potential's, write `_root_.`;
`∑ μ, a - b` parses the difference as the summand, parenthesize; annotate `fun k : MulAction.orbit
… =>` binders in `calc` steps; `simp` expands `∑` over `Fin 1 ⊕ Fin 3` before using a sum lemma,
so use `simp only` with it first.

Photon plane-wave integral, linearity, field strength and translations: `MomentumSpacePotential/Basic.lean`
`momentumSpacePotential_add`, `_smul` (complex `a`); `HasFiniteMoments.lean` section A
`HasFiniteMoments.add`, `.const_smul`, `.inducedRepresentation_ofTranslation` (any `D`, via
Mathlib's `Integrable.bdd_mul` with the bounded continuous `translationPhase`). Scalar
`Poincare/PlaneWaveIntegral.lean` section B `planeWaveIntegral_inducedRepresentation_ofTranslation`
(any `L`, any `D` on `ℂ`, any measure: field at `x - a`; no invariance or integrability needed).
Photon `Vacuum/PlaneWaveIntegral.lean`: `planeWaveIntegral_add` (integrable components),
`planeWaveIntegral_smul` (real `r`), `toFieldStrength_eval_planeWaveIntegral` (component `μ ν` is
`Re PWI(-(I/ℏ) (k μ Ã ν - k ν Ã μ))`, finite moments) and section D
`planeWaveIntegral_inducedRepresentation_ofTranslation` (potential at `x - a`, every `ψ`, via the
scalar lemma with `D = Representation.trivial`). Tips: `ext x μ` on potentials gives
`.val 3 x).val 3 μ` goals, which `rw [ElectromagneticPotential.add_apply, Vector.apply_add,
planeWaveIntegral_apply_apply]` still matches (`Vector.apply_smul` for `r •`); close a component
with `exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_add …) x)` (defeq, no `show`);
in the photon file `toRestrictedLorentzGroup` is not opened: an unknown name there times out at
`isDefEq` in the statement, write `SL2C.toRestrictedLorentzGroup`. Docs: reviewers reject the
shorthand `Ã` in Lean docstrings (no Lean code uses it): write `momentumSpacePotential L s ψ k ν`,
and name both indices `μ`, `ν` before using them.

Photon plane-wave integral, Poincaré covariance of the field strength: `MomentumSpacePotential/Basic.lean`
(now imports `InducedRepresentation.lean` and `HelicityRep.lean`) section C
`exists_momentumSpacePotential_inducedRepresentation_ofSL2C_add_mul` (`hE`, any `A : SL(2, ℂ)`:
the new momentum-space potential at `k` plus `b * k μ` is `∑ ν, Λ μ ν * Ã(Λ⁻¹ k) ν`, `Λ =
toLorentzGroup A`; from `toLorentzGroup_lorentz_smul_toLorentzGroup_smul` and the two
`exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_*_eq`, and the new `HelicityRep.lean`
`helicityRepresentation_neg_two_mul_apply`: label `-2 s` multiplies by `(w²).re - s I (w²).im`,
`w` the helicity phase; reuse it) and `mul_momentumSpacePotential_inducedRepresentation_ofSL2C_sub_mul` (the momentum-space
field strength `k μ Ã ν - k ν Ã μ` transforms with `Λ μ α Λ ν β`; via `Finset.sum_mul_sum`).
`HasFiniteMoments.lean` `HasFiniteMoments.integrable_mul` (`k μ * Ã k ν` integrable).
`Vector/Representation.lean` `sum_ofReal_mul_ofReal_eq_ofReal_smul_apply` (`∑ ν, (Λ μ ν : ℂ) *
(v ν : ℂ) = ((Λ • v) μ : ℂ)`; reviewers rejected repeating `smul_eq_sum; push_cast; rfl` as local
`have`s, reuse it for complex combinations of Lorentz vectors).
`Vacuum/PlaneWaveIntegral.lean` (imports `MatrixGroups`; write `SL2C.toLorentzGroup`, the bare
name is not open there) end of section D
`toFieldStrength_planeWaveIntegral_inducedRepresentation_ofTranslation` (any `D`, `hψ`) and new
section E `toFieldStrength_planeWaveIntegral_inducedRepresentation_ofSL2C` (`hE`,
`[SMulInvariantMeasure]`, finite moments of `ψ` and of the transformed `ψ`: `F'(x) = Λ • F(Λ⁻¹ x)`)
and `toFieldStrength_planeWaveIntegral_inducedRepresentation` (any `g`; hypotheses on `ψ` and on
`g ψ`; the intermediate `ofSL2C g.lorentz` moments come from `ofTranslation (-a) * g = ofSL2C
g.lorentz` and `HasFiniteMoments.inducedRepresentation_ofTranslation`). The finite moments of the
transformed wave function are a hypothesis: the gauge term `b` involves the null-rotation part of
the Wigner element, not controlled for a general measurable `L`. Proof pattern: Physlib's
`toFieldStrength_equivariant` and `toFieldStrength_eval_equivariant`, then compare components
via `toFieldStrength_eq_sum_basis_eval (A := …)` on both sides; the new integrand is
`inducedRepresentation … (Representation.trivial ℂ _ ℂ) (ofSL2C A)` of a double sum, so the
scalar `planeWaveIntegral_inducedRepresentation_trivial` does the change of variables. Tips:
`congr 1` on `r • basis μ ⊗ₜ basis ν` hits max recursion, use
`congrArg (fun r : ℝ => r • basis μ ⊗ₜ[ℝ] basis ν)`; the sum of functions needs
`integrable_finsetSum'` (the unprimed one is pointwise); the Wigner element inside
`inducedRepresentation_ofSL2C_apply` is at `toRestrictedLorentzGroup A⁻¹ • (k : Vector 3)`, so a
local `W` built at the orbit point needs an `rfl` bridge (`hW`) before rewriting. Docs: reviewers
reject `Λ⁻¹ k` for the momentum the statement writes as `toRestrictedLorentzGroup A⁻¹ • k`; name
it with the Lean expression (or at least write the action with `•`).

Photon plane-wave integral determines the wave function: scalar `Poincare/PlaneWaveIntegral.lean`
section F (inside `section MasslessOrbit`): `ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero`
(reviewers want `_neg` in the name, since `add_conj` alone reads as `ψ + conj ψ`; real part zero at time zero gives `ψ(p) + conj ψ(-p) = 0` a.e. in spatial coordinates; via the
new ForMathlib `FourierInjective.lean` section B: `Real.fourier_conj_comp_neg` (reviewers want it
in Mathlib's `Real` Fourier namespace, declared there with `_root_.`),
`Integrable.ae_add_conj_comp_neg_eq_zero_of_re_fourier_eq_zero`; reviewers rejected these
Fourier facts as local `have`s; additivity of `𝓕` on integrable functions is Mathlib's
`VectorFourier.fourierIntegral_add (L := innerₗ V) Real.continuous_fourierChar continuous_inner`,
defeq to `𝓕`, reviewers rejected a restated `Integrable.fourier_add`) and `ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero` (real
part zero everywhere, `ψ` and `‖k‖ ‖ψ k‖` integrable: the `∂_0` derivative gives
`-(I/ℏ) ‖p‖ (ψ(p) - conj ψ(-p)) = 0`; reuse it for any real field on the light cone).
`MomentumSpacePotential/Basic.lean` section A: `momentumSpacePotential_sub`,
`forall_momentumSpacePotential_eq_zero_iff`, `forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff`
(`E ≠ 0`; momentum-space field strength zero iff `ψ k = 0`). `HasFiniteMoments.lean`:
`HasFiniteMoments.sub`, `.integrable_norm_mul_norm_mul`, `.integrable_norm_mul_norm_neg_I_div_mul_sub`
(first moment of `-(I/ℏ)` times the momentum-space field strength; reviewers rejected it inline). Photon `Vacuum/PlaneWaveIntegral.lean`
(now imports `Kinematics/FieldStrength.lean`): `planeWaveIntegral_sub`, sections F, G in
`section MasslessOrbit` with `local notation "μ₀"` (`0 < E`, `ℏ ≠ 0`, finite moments):
`planeWaveIntegral_eq_zero_iff`, `planeWaveIntegral_inj`,
`toFieldStrength_planeWaveIntegral_eq_zero_iff`, `toFieldStrength_planeWaveIntegral_inj`,
`ae_eq_of_planeWaveIntegral_eq_gaugeTransform`. Tips: `𝓕` needs `open scoped FourierTransform`;
integrability of `exp(r I) • G` by `hG.norm.mono'` with `Complex.norm_exp_ofReal_mul_I`;
`Integrable.comp_neg` exists, there is no `Integrable.conj` (use `mono'` with
`Complex.continuous_conj.comp_aestronglyMeasurable`); `simp` needs `map_ofNat` for `conj 2`.

Photon one-particle states (L²) and their fields: `Vacuum/PlaneWaveIntegral.lean` (now imports
`InducedUnitaryRepresentationHelicity.lean`) section A `planeWaveIntegral_congr_ae` (wave
functions equal a.e. give the same potential; reuse it to pass from `⇑(U g f)` to the induced
formula), section H (inside `section MasslessOrbit`, `μ₀`, `lightFrontBoost`, label `-2 * s`):
`planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofTranslation` (no hypotheses),
`toFieldStrength_…_ofTranslation` (finite moments of `⇑f` only),
`toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity` (finite moments of
`⇑f` and of `⇑(U g f)`), and `planeWaveIntegral_coeFn_inj` / `toFieldStrength_planeWaveIntegral_coeFn_inj`
(any `L`: states equal iff fields equal, via `Lp.ext_iff`). `HasFiniteMoments.lean`
`HasFiniteMoments.congr` (a.e.-equal wave functions). Maxwell for a state is
`isExtrema_planeWaveIntegral` applied to `⇑f` directly (no separate lemma). Each proof is
`planeWaveIntegral_congr_ae` with `coeFn_inducedUnitaryRepresentationHelicity`, then the
wave-function lemma.

Photon states under upper triangular Lorentz transformations: `MomentumSpacePotential/Basic.lean`
section C `momentumSpacePotential_inducedRepresentation_ofSL2C_of_wignerElement_eq` (if the Wigner
element at `toRestrictedLorentzGroup A⁻¹ • k` is `(axialRotation c hE w).1`, the new momentum-space
potential is exactly `∑ ν, Λ μ ν * Ã(p) ν`, no gauge mode; proof as the `exists_…_add_mul` lemma
but with `toLorentzGroup_axialRotation_smul_basis_inr_zero/_one` and
`smul_comm (toLorentzGroup _) (_ : ℝ) (_ : Vector 3)` to pull scalars out of `Λ •`). Shared
helper `SL2C/Basic.lean` `toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul`
(`toLorentzGroup A • ↑(toRestrictedLorentzGroup A⁻¹ • k) = k` on an orbit; reviewers rejected
repeating the `coe_toRestrictedLorentzGroup`/`smul_inv_smul` chain, reuse it). Shared lemmas
both Lorentz-transformation proofs now use (reviewers rejected the repeated `have`s, reuse them):
`MomentumAction.lean` `momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul`
(`momentumAction.smul (ofSL2C A) ↑(toRestrictedLorentzGroup A⁻¹ • k) = k`),
`MomentumSpacePotential/Basic.lean` section C `sum_lorentzGroup_mul_momentumSpacePotential`
(`∑ ν, Λ μ ν * Ã k ν = ψ k * ((Λ Λ_{L k} e_x) μ + s I (Λ Λ_{L k} e_y) μ)`, any `Λ`), and
`HelicityRep.lean` `helicityRepresentation_neg_two_mul_apply_mul_add` (label `-2 s` on
`v * (x + s I y)` turns `(x, y)` by the angle of `w²`; holds the `s * s = 1` step, so the
proofs close with `push_cast; ring`). Docs must gloss "Wigner element" in each overview using it
(the little-group element a Lorentz transformation induces at a momentum, the analogue of the
Wigner rotation).
`HasFiniteMoments.lean` (now imports `InducedUnitaryRepresentationHelicity.lean`) section C:
`HasFiniteMoments.inducedRepresentation_ofSL2C` (invariant `ρ`, `∀ᵐ k, ∃ w, wignerElement … =
axialRotation w`; bound `‖Λ v‖ ≤ ‖actionCLM Λ‖ ‖v‖` via `ContinuousLinearMap.le_opNorm`, then
`MeasurePreserving.integrable_comp_of_integrable` with `measurePreserving_smul`) and
`HasFiniteMoments.inducedUnitaryRepresentationHelicity` (`lightFrontBoost`, `μ₀`, `g` with
`g.lorentz.1 1 0 = 0`, `g.lorentz.1 1 1 = r * w`; via `ofTranslation_mul_ofSL2C` and
`wignerElement_lightFrontBoost_eq_axialRotation`). Photon `Vacuum/PlaneWaveIntegral.lean` section H:
`toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two` and
`…_ofSL2C_boostAxis_two` (field-strength covariance with finite moments of `⇑f` only). Tips: in
section H of the photon file `ℏ` is an implicit variable; dot notation on a multi-line `refine
(…).` fails to parse, write `HasFiniteMoments.inducedRepresentation_ofTranslation (…) ℏ _ _`.
Key-results entries for 94-character names: "- `name`:" then the description on the next line.

Continuous-spin one-particle spaces by parity: new
`Poincare/InducedUnitaryRepresentationContinuousSpinEquiv.lean`,
`ISL2C.inducedUnitaryRepresentationContinuousSpinEquiv ℏ c hE μ n ν k` (labels `n` and
`n + 2 * k`; `inducedUnitaryRepresentationCongr` of `continuousSpinL2RepresentationEquiv`),
`coeFn_…`, the intertwining lemma, `norm_…`, `inner_…`, and
`nonempty_inducedUnitaryRepresentationContinuousSpin_equiv_iff` (`↔ Even (m - n)`). Its converse
half is `InducedUnitaryRepresentationContinuousSpin.lean` section B
`neg_one_zpow_eq_of_inducedUnitaryRepresentationContinuousSpin_equiv` (reviewers placed it there,
since it is about any equivalence, not the new one; `[NeZero ν]`; nonzero state
`indicatorConstLp 2 ht _ (Lp.const 2 ν 1)` on a set of finite positive `μ₀`-measure from Mathlib's
`Measure.exists_subset_measure_lt_top`, then the `2 π` rotation lemma). Reuse the
nonzero-state argument for any other induced space on an infinite orbit measure.

Tachyonic little group, Lorentz side: new `Relativity/LorentzGroup/InsertAxis.lean`,
`LorentzGroup.insertAxis i : LorentzGroup d →* LorentzGroup (d + 1)` (`i : Fin (d + 1)`; acts as
`Λ` on time and the other axes, identity on axis `i`; matrix `(fromBlocks Λ 0 0 1).submatrix E E`
with `E` the index reordering putting `inr i` last, a `local notation "𝓔[" i "]"` built from
`finSuccEquiv' i`, `optionEquivSumPUnit`, `sumAssoc`; the def is `@[no_expose]` because its body
uses private lemmas, and a public def body may not mention private declarations). Lemmas:
`insertAxis_val_apply_inr_self` / `_inr_self_apply` (column/row `i` are the identity's),
`insertAxis_val_map_map` (entries at `Sum.map id i.succAbove`), `insertAxis_injective`,
`det_insertAxis`, `isProper_/isOrthochronous_insertAxis_iff`, `insertAxis_mem_restricted_iff`,
`insertAxis_smul_basis_inr_self`, `exists_insertAxis_eq_of_smul_basis_inr_self`,
`mem_range_insertAxis_iff`, `map_insertAxis_restricted` (restricted stabilizer of
`basis (inr i)`, mapped by `subtype`, `= (restricted d).map (insertAxis i)`).
`LorentzGroup/Basic.lean` section B (now imports Physlib's `Vector/Tensorial.lean`; reviewers
placed these there, not in `Restricted/Basic.lean`, since they hold for any `LorentzGroup d`):
`LorentzGroup.smul_basis_eq_basis_iff` (column test; `mem_stabilizer_basis_iff` now follows from
it) and `LorentzGroup.val_apply_eq_of_smul_basis_eq` (fixing a basis vector fixes the row too, via
`inv_eq_dual`, `dual_apply`). The private reordering lemmas are named after existing
declarations (`sumAssoc_finSuccEquiv'_inr_self`): reviewers reject names of things that don't
exist, such as a notation-only `axisEquiv`. `TachyonicMomentum/Basic.lean` section D:
`map_subtype_stabilizer_tachyonicMomentum` (`m ≠ 0`, any `d`: the little group is
`(restricted d).map (insertAxis i)`, i.e. `SO⁺(1, 2)` for `d = 2`; Bekaert–Boulanger §3.2 writes
`SO(D-2, 1)↑`) with unit check. Tips: `rw` on `↑⟨M, h⟩` inside `Subtype.ext` fails (motive), do
`dsimp only` first; `simp` turns `⇑(e.trans f)` into a composition, which breaks
`submatrix_mul_equiv`, so use `rw` there; `if_neg` is deprecated, use `simp only [h, ↓reduceIte]`.

`MassShell/TachyonicMomentum.lean` is now the directory `TachyonicMomentum/` (old file moved to
`Basic.lean`; its section D gained `mem_stabilizer_tachyonicMomentum_iff_existsUnique`, each
little-group element comes from exactly one `restricted d` element through `insertAxis i`;
reviewers placed it there, not in the equivalence file, since it never mentions the
equivalence). `TachyonicMomentum/LittleGroupEquiv.lean`:
`tachyonicLittleGroupEquiv c hm i : restricted d ≃* MulAction.stabilizer (restricted (d + 1))
(tachyonicMomentum c m i)` (`m ≠ 0`, `i : Fin (d + 1)`), built only from Mathlib's
`Subgroup.equivMapOfInjective` (for `insertAxis i` and `(restricted (d + 1)).subtype`) and
`MulEquiv.subgroupCongr` of `map_subtype_stabilizer_tachyonicMomentum`. Lemmas:
`coe_tachyonicLittleGroupEquiv_apply` (`@[simp]`, `= insertAxis i Λ`; reuse it instead of
unfolding), `insertAxis_tachyonicLittleGroupEquiv_symm_apply`, `tachyonicLittleGroupEquiv_val_map_map`,
`tachyonicLittleGroupEquiv_symm_val_apply` (entries). Tip: give `equivMapOfInjective` the
injectivity `(restricted (d + 1)).subtype_injective`; `Subtype.val_injective` does not unify.
Docs: reviewers rejected overview sentences stacking "with …" and "where …" clauses, and
docstrings that interrupt the main clause ("recovers, from `Λ`, the …"); split into short ones.

Lifted tachyonic little group and its double cover: `TachyonicMomentum/LiftedLittleGroup.lean`,
`tachyonicLiftedLittleGroupEquiv c hm : SL(2, ℝ) ≃* (stabilizer … (tachyonicMomentum c m 1)).comap
toRestrictedLorentzGroup` (`MonoidHom.ofInjective` of `SpecialLinearGroup.map Complex.ofRealHom`
and `MulEquiv.subgroupCongr` of `comap_stabilizer_tachyonicMomentum_one_eq_range`), `coe_…_apply`
(`rfl`), `_apply_val_apply`, `_symm_apply_val_apply` (entries), `_symm_rotationAxis_one` (the lifted
y rotation by `θ` is the real rotation matrix by `θ / 2`); `Basic.lean` section E gained
`rotationAxis_one_mem_comap_stabilizer_tachyonicMomentum_one` (now imports `SL2C/RotationAxis.lean`).
`TachyonicMomentum/LittleGroupCover.lean`: `tachyonicLittleGroupCover : SL(2, ℝ) →* restricted 2`
(no `c`, `m`: reviewers rejected parameters the type does not use; built as
`(tachyonicLittleGroupEquiv default one_ne_zero 1).symm ∘ toRestrictedLorentzGroup.subgroupComap _ ∘
tachyonicLiftedLittleGroupEquiv default one_ne_zero`, `default : SpeedOfLight` is Physlib's unit
speed), `insertAxis_tachyonicLittleGroupCover` (`= toLorentzGroup (map B)`, reuse it),
`_val_apply` (entries at `Sum.map id (1 : Fin 3).succAbove`), `_eq_comp` (the same composition for
any `c`, `hm`), `_surjective` (Mathlib's `MonoidHom.subgroupComap_surjective` with Physlib's
`toRestrictedLorentzGroup_surjective`), `_eq_one_iff` (`B = 1 ∨ B = -1`, via Physlib's
`toLorentzGroup_eq_one_iff`), `_eq_iff` (`B' = B ∨ B' = -B`), `_neg`. File names are limited by the
root import line: under `TachyonicMomentum/` a name has at most 19 characters. The `public import`
lines of `LittleGroupCover.lean` pass 100 characters (as in
`InducedUnitaryRepresentationContinuousSpin.lean`). Tip: `(-1 : Matrix).map ofRealHom = -1` by
`simpa [h] using (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_neg 1`.

Explicit images of the tachyonic double cover: `LittleGroupCover.lean` sections C, D.
`tachyonicLittleGroupCover_val` (the `3 × 3` matrix as `Matrix.fromBlocks` in the entries of
`B`, rows/columns time, x, z; proof by `toLorentzGroup_eq_trace` with the frontier Pauli
lemmas, no unfolding; reuse it for any image), `_val_of_val_eq_cos_sin` (real rotation by
`θ / 2` ↦ rotation by `θ` about y, spatial block `!![cos θ, sin θ; -sin θ, cos θ]`),
`coe_…_eq_boost_one_of_val_eq_exp` (`diag(exp(r/2), exp(-(r/2)))` ↦ Physlib's
`LorentzGroup.boost (1 : Fin 2) (tanh r)`, z axis), `coe_…_eq_boost_zero_of_val_eq_cosh_sinh`
(x axis), `_val_of_val_eq_transvection` (Mathlib's `Matrix.transvection 0 1 s` ↦ a null rotation
fixing `e_t - e_z`). The matrices are hypotheses `hB : B.1 = …` (no named `SL(2, ℝ)` elements).
These are Physlib's `SL2C.boostAxis 2 / 0 (exp (r / 2))` with real entries. Cites Wikipedia SL2(R)
`#Iwasawa_or_KAN_decomposition` (`wikipedia_sl2r`). New `Relativity/LorentzGroup/Boosts/Basic.lean`
(mirrors Physlib's file): `LorentzGroup.γ_tanh_mul_tanh` (`γ (tanh r) * tanh r = sinh r`,
companion of Physlib's `γ_tanh`; reviewers rejected it as a repeated local `have`; cites Wikipedia
Rapidity `#Hyperbolic_functions`, `wikipedia_rapidity`). Proof tips: Physlib's `boost` entries via
`boost_inl_0_inr_other` etc.; give `simp` `γ_tanh_mul_tanh` but not `γ_tanh` (simp rewrites the
inner `γ (tanh r)` first), then `γ_tanh` in a second step; `simp` turns `cosh r + sinh r` into `exp r`, so
rewrite exponentials to `exp r`, `exp (-r)` and finish with `simp only [Real.cosh_eq,
Real.sinh_eq]`; for the x boost, `linarith [hc, hp, Real.cosh_sq_sub_sinh_sq (r / 2)]` closes
the entries (products `C * C` and squares `C ^ 2` are one atom after normalisation).

Translations on the one-particle space: `InducedUnitaryRepresentation.lean` section C (any
`L`, `D`, `μ`): `norm_inducedUnitaryRepresentation_ofTranslation_sub_sq` (squared distance of two
translates as `∫ ‖phase(a) - phase(b)‖² ‖f k‖²`), `continuous_inducedUnitaryRepresentation_ofTranslation`
(strong continuity in `a`, by `continuous_of_dominated`),
`hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul_zero` (`MemLp` of
`k ↦ ⟪k, a⟫ₘ • f k`: derivative of `t ↦ U(ofTranslation (t • a)) f` at `0` is
`(I / ℏ) • hf.toLp _`, the four-momentum generator; by `tendsto_integral_filter_of_dominated_convergence`
with bound `4 θ² ‖f‖²`; the difference-quotient identity is its own lemma
`norm_inv_smul_inducedUnitaryRepresentation_ofTranslation_smul_sub_sq`, reviewers rejected it as a
`have`) and
`hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul` (at every `t₀`, via the group law
and the isometry as a CLM). New ForMathlib `MeasureTheory/Function/L2Space.lean`
`MeasureTheory.L2.norm_sq_eq_integral_norm_sq` (`‖f‖ ^ 2 = ∫ ‖f a‖ ^ 2`, the `L²` analogue of
Mathlib's `L1.norm_eq_integral_norm`; reuse it for any `L²` convergence). ForMathlib
`Analysis/SpecialFunctions/Complex/Circle.lean` section B: `Circle.norm_inv_mul_coe_exp_mul_sub_one_le`
(`‖t⁻¹ (exp (t θ) - 1)‖ ≤ |θ|`), `_sub_le` (distance to `I θ` at most `2 |θ|`) and
`Circle.tendsto_inv_mul_coe_exp_mul_sub_one` (limit `I θ` on `𝓝[≠] 0`; reviewers wanted these
bounds and the limit out of the derivative proof). Cites Wikipedia Stone's
theorem `#Formal_statement` (`wikipedia_stone_theorem`). Docs: write `Circle.exp (t * θ)` as in
the code, not `exp (i t θ)` (the `i` is inside `Circle.exp`); if a complex form is given, write
`e^{I t θ}` with `I` defined (reviewers reject a lowercase `i`), and explain `t`, `a`, `I`, `ℏ` in
every docstring that uses them. Reviewers want a lemma's docstring to state the result in its
first sentence. Tips: `fun_prop` proves continuity of
`k ↦ Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ)` jointly; `ring` fails but `ring_nf` closes the
slope identity with `(↑t)⁻¹`; `module` closes the pointwise vector identity after
`← Complex.coe_smul`; `Real.norm_of_nonneg (by positivity)` for the norm of a nonnegative
integrand.

Four-momentum operators: new `Poincare/FourMomentumOperator.lean` (now `FourMomentumOperator/Basic.lean`),
`ISL2C.fourMomentumOperator μ a : Lp E 2 μ →ₗ.[ℂ] Lp E 2 μ` (Mathlib `LinearPMap`; multiplication by
`⟪k, a⟫ₘ`, domain the `f` with `k ↦ ⟪k, a⟫ₘ • f k` in `L²`, built inline in the def; any measure
`μ` on the orbit, no `ℏ`, `L`, `D`), `mem_domain_…_iff` (`Iff.rfl`), `_apply` (`rfl`), `coeFn_…`,
`isFormalAdjoint_fourMomentumOperator` (symmetric), the mass shell
`sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator` (`∑ ν, η νν • P_{e_ν}(P_{e_ν}
f) = ⟪q, q⟫ₘ • f`, hypotheses: `f` and `P_{e_ν} f` in the domain for each `ν`; via
`Lp.coeFn_finsetSum`), the generator
`hasDerivAt_inducedUnitaryRepresentation_ofTranslation_fourMomentumOperator`, covariance
`inducedUnitaryRepresentation_mem_domain_fourMomentumOperator` (`U g` maps the domain along `a` to
that along `toLorentzGroup g.lorentz • a`) and `fourMomentumOperator_inducedUnitaryRepresentation`
(`P_{Λ a} (U g f) = U g (P_a f)`), and the translation case (`_ofTranslation_mem_domain_…`,
`fourMomentumOperator_inducedUnitaryRepresentation_ofTranslation`). Pointwise helper in
`InducedRepresentation.lean` section B: `inducedRepresentation_minkowskiProduct_smul_apply`.
Tips: in the def, give `f.2` the type `MemLp (fun k => … • (f : Lp E 2 μ) k) 2 μ` explicitly;
`map_smul'` with `rw [← MemLp.toLp_const_smul]` gets stuck on metavariables, use
`(MemLp.toLp_congr _ (hf.const_smul c) ?_).trans (MemLp.toLp_const_smul _ _)`; for the zero
case `exact (smul_eq_zero_of_right _ hk).symm` (the two coercions of `0` differ syntactically).
Docs: call `⟪k, a⟫ₘ` "the component of `k` along the four-vector `a`" (reviewers reject "its
four-momentum along `a`", a scalar is not a four-momentum), and always say what an operator is
applied to ("the operator along `a` applied to the translated state", not "changes at the rate").

Self-adjointness of the four-momentum operators: `Poincare/FourMomentumOperator.lean` moved
unchanged to `Poincare/FourMomentumOperator/Basic.lean` (a named property gets its own file). Its
section A gained `mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs` (a state vanishing a.e.
where `r < |⟪k, a⟫ₘ|` is in the domain), `toLp_indicator_mem_domain_fourMomentumOperator` (the
`L²` cut-off of any `F` to `{k | |⟪k, a⟫ₘ| ≤ r}` is in the domain; reuse it for any cut-off)
and `dense_domain_fourMomentumOperator`. The bound behind the domain lemma and the adjoint proof
is the general ForMathlib `MeasureTheory.L2.memLp_indicator_abs_le_smul` (`L2Space.lean` section C:
`{a | |φ a| ≤ r}.indicator (φ a • f a)` is in `L²`, any `RCLike 𝕜`; reviewers rejected repeating
the bound, and also an orbit version in `FourMomentumOperator/Basic.lean`, since it never mentions
the operator; with `𝕜 := ℂ` the cast is `RCLike.ofReal`, so close by
`RCLike.ofReal_eq_complex_ofReal` where `rw` needs syntactic equality). Section B gained
`inner_self_eq_inner_sub_inner_fourMomentumOperator` (`x` in the domain with
`x =ᵐ S.indicator (w - ⟪k, a⟫ₘ • g)`: `⟪x, x⟫ = ⟪w, x⟫ - ⟪g, P_a x⟫`; reviewers rejected it as a
`have` in the adjoint proof). `Restricted/Basic.lean` gained
`Vector.measurableSet_abs_minkowskiProduct_le` (the cut-off set on any orbit is measurable;
reviewers rejected repeating its proof). The convergence of the cut-offs is the general ForMathlib
`MeasureTheory.L2.tendsto_toLp_indicator` (`MeasureTheory/Function/L2Space.lean` section B:
measurable `S n` with `∀ᵐ a, ∀ᶠ n, a ∈ S n`, then `(S n).indicator f → f` in `L²`; dominated
convergence through `L2.norm_sq_eq_integral_norm_sq`; reuse it for any other multiplication
operator). Reviewers rejected an orbit-specific version, both in `FourMomentumOperator/Basic.lean`
(it never mentions the operator) and in `Restricted/Basic.lean` (a little math result). New
`FourMomentumOperator/SelfAdjoint.lean` (`[CompleteSpace E]`, needed by Mathlib's
`LinearPMap.adjoint`): `coeFn_adjoint_fourMomentumOperator_of_abs_le` (on `|⟪k, a⟫ₘ| ≤ r` the
adjoint multiplies by `⟪k, a⟫ₘ`; pairs the adjoint with the cut-off of `w - ⟪k, a⟫ₘ g`; reviewers
wanted it split from the global statement), `coeFn_adjoint_fourMomentumOperator` and
`isSelfAdjoint_fourMomentumOperator` (`le_antisymm` with Mathlib's `IsFormalAdjoint.le_adjoint`).
Cites Wikipedia Self-adjoint operator `#Multiplication_operator_form_of_the_spectral_theorem`
(`wikipedia_self_adjoint_operator`). Tips: write `fourMomentumOperator (E := E) μ a` in every
statement involving `.adjoint` (otherwise `isDefEq` times out); `set x := hm.toLp _` does not
rewrite later `coeFn_toLp` facts, state `hxk : ⇑x =ᵐ[μ] …` first; for `≤` of `LinearPMap`s build
the pair in a separate `have h : A.adjoint ≤ A := ⟨…, …⟩` (inside `le_antisymm` it is not
elaborated as an `And`); with a real bound `r` of either sign use `MemLp.of_le_mul (c := |r|)`.
Docs: write Hilbert-space inner products as `inner ℂ x x` as in the code (reviewers reject `⟪x, x⟫`
beside `⟪k, a⟫ₘ`), say "for a real bound `r`" in every docstring and key-results entry using `r`,
and keep proof-only identities out of the overview's physics story (one short sentence at most).

Linearity, commuting components and the spectrum condition: `FourMomentumOperator/Basic.lean`
new section B (old B, C, D are now C, D, E): `mem_domain_fourMomentumOperator_add`,
`fourMomentumOperator_add`, `mem_domain_fourMomentumOperator_smul`, `fourMomentumOperator_smul`
(real `r`), `fourMomentumOperator_fourMomentumOperator_comm` (each operator applied to `f` in the
domain of the other). Kept before the `ℏ L D` variable block, so the
`SMulInvariantMeasure` instance is not picked up. New `FourMomentumOperator/SpectrumCondition.lean`:
`sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator` (`q`, `a` in Physlib's
`causallyFollows 0`: `√⟪q, q⟫ₘ √⟪a, a⟫ₘ ‖f‖² ≤ re (inner ℂ f (P_a f))`, via Physlib's reverse
Cauchy–Schwarz `sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows`),
`re_inner_fourMomentumOperator_nonneg`, and the energy bound
`sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator_basis_inl` (`a = basis (inl 0)`: energy at
least rest energy). Helper `Restricted/Basic.lean` `causallyFollows_zero_of_mem_orbit`. Cites
Wikipedia Wightman axioms `#W0_(assumptions_of_relativistic_quantum_mechanics)`
(`wikipedia_wightman_axioms`). Tips: after `ae_of_all _ fun k => by` use `beta_reduce` before
`rw`; for `re` of an integral use `← integral_re (L2.integrable_inner _ _)` with the statement
in `RCLike.re`, and pointwise `RCLike.re_to_complex` after `inner_self_eq_norm_sq_to_K`.
Names: reviewers read `add_mem_domain_…` as "a sum is in the domain"; when the sum is in the
four-vector, write `mem_domain_…_add`; and `0 ≤ x` is `x_nonneg`, not `zero_le_x`. The overview
must say which form is proved: the expectation-value bound and (since the resolvent step) the
resolvent set below the bound; that attained values lie in the spectrum is not proved.
Bekaert–Boulanger never discusses energy positivity as a physical selection (§3.2 only notes that
orthochronous transformations keep the energy sign).

Resolvent and the spectrum below the mass gap: new `FourMomentumOperator/Resolvent.lean`,
`ISL2C.fourMomentumResolvent μ a z hz : Lp E 2 μ →L[ℂ] Lp E 2 μ` (multiplication by
`(⟪k, a⟫ₘ - z)⁻¹`; hypothesis `hz : ∃ δ > 0, ∀ k : orbit, δ ≤ ‖(⟪k, a⟫ₘ : ℂ) - z‖`; built with
`LinearMap.mkContinuousOfExistsBound`; its square integrability is the lemma
`memLp_inv_sub_smul`, placed before the definition so that `coeFn_fourMomentumResolvent` can name
it), `norm_fourMomentumResolvent_apply_le` (`≤ δ⁻¹ ‖f‖`), `fourMomentumResolvent_apply_mem_domain`,
the two inverse identities `fourMomentumOperator_fourMomentumResolvent_sub_smul` and
`fourMomentumResolvent_fourMomentumOperator_sub_smul`, `bijective_fourMomentumOperator_sub_smul`
and `norm_le_mul_norm_fourMomentumOperator_sub_smul`. `SpectrumCondition.lean` section C:
`bijective_fourMomentumOperator_sub_smul_of_lt` and
`norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt` (`r < √⟪q, q⟫ₘ √⟪a, a⟫ₘ`, `q`, `a` causal
future: `r` is in the resolvent set), `bijective_fourMomentumOperator_basis_inl_sub_smul_of_lt`
(no energy below the rest energy). Helpers `Vector/MinkowskiProduct.lean`
`minkowskiProduct_basis_inl_self` and `Causality/CausallyFollows.lean`
`causallyFollows_zero_basis_inl` (the time unit vector; reviewers rejected repeating them as
`have`s), and `Restricted/Basic.lean`
`sqrt_mul_sqrt_le_minkowskiProduct_of_mem_orbit` (pointwise bound on the orbit; section A of
`SpectrumCondition.lean` now uses it too). Cites Wikipedia Resolvent formalism
(`wikipedia_resolvent_formalism`, its convention is `(A - zI)⁻¹`). Tip: pointwise module identities
with an inverse close by `linear_combination (norm := module) -(mul_inv_cancel₀ hne) • f k`.

Resolvent off the real axis, identities, covariance: `FourMomentumOperator/Resolvent.lean`
sections C–E. The distance hypothesis is the named `Prop`
`Vector.AwayFromOrbitComponents q a z` (`∃ δ > 0, ∀ k : orbit, δ ≤ ‖⟪k, a⟫ₘ - z‖`; reviewers
rejected writing the existential out in every statement; every resolvent lemma, including
`fourMomentumResolvent` itself, now takes it; `obtain ⟨δ, hδ, h⟩ := hz` and the anonymous
constructor `⟨δ, hδ, h⟩` both work on it) in its own file
`LorentzGroup/Restricted/AwayFromOrbitComponents.lean` (any `d`; reviewers rejected it in
`Resolvent.lean`, since it never mentions the resolvent, and then as a section of
`Restricted/Basic.lean`: a new definition gets its own file named after it), with
`AwayFromOrbitComponents.of_le`, `.of_im_ne_zero` (non-real `z`; reuse it), `.conj` (`conj z`)
and `.smul` (`Λ • a`, `Λ ∈ restricted d`; for `toLorentzGroup A` pass
`(Λ := toLorentzGroup A) (toRestrictedLorentzGroup A).2`, else `Λ` is inferred as the coercion
and `rw` fails); the helper `Vector.abs_im_le_norm_minkowskiProduct_sub`
(`|z.im| ≤ ‖⟪k, a⟫ₘ - z‖`) is in the same file, before `.of_im_ne_zero` (reviewers rejected it in
`Restricted/Basic.lean` as a little math result interrupting the Lorentz invariants).
C: `norm_fourMomentumResolvent_apply_le_of_im_ne_zero` (`≤ |z.im|⁻¹ ‖f‖`),
`bijective_…_of_im_ne_zero`, `norm_le_mul_norm_…_of_im_ne_zero`. D: first resolvent identity
`fourMomentumResolvent_sub_fourMomentumResolvent` (`R z - R w = (z - w) R z (R w)`), commuting
resolvents along any `a`, `b` (`fourMomentumResolvent_fourMomentumResolvent_comm`), the
resolvent keeps every operator domain (`fourMomentumResolvent_apply_mem_domain_fourMomentumOperator`)
and commutes with every component (`fourMomentumOperator_fourMomentumResolvent_comm`),
`adjoint_fourMomentumResolvent` (`= R (conj z)`, `[CompleteSpace E]`, via
`ContinuousLinearMap.eq_adjoint_iff`). E: `inducedUnitaryRepresentation_fourMomentumResolvent`
(`U g (R_a f) = R_{Λ a} (U g f)`) and the translation case; both proofs apply the left inverse of `R_{Λ a}` to
`U g (R_a f)`, with the operator covariance lemmas, no new a.e. computation. Cites Wikipedia
Resolvent formalism `#Resolvent_identity` and Self-adjoint operator
`#Spectrum_of_self-adjoint_operators`. Tip: `field_simp; ring` closes the scalar resolvent
identity given the two `≠ 0` facts; state the product as `(z - w) * u * v` so `smul_smul` matches.

Values in the spectrum: new `FourMomentumOperator/Spectrum.lean` (imports `SpectrumCondition.lean`
and both orbit-measure files). A: `exists_ne_zero_norm_fourMomentumOperator_sub_smul_le`
(`[SigmaFinite μ] [Nontrivial E]`, all `{k | ‖⟪k, a⟫ₘ - z‖ < ε}` of positive measure: a nonzero
`indicatorConstLp` state with `‖(P_a - z) f‖ ≤ ε ‖f‖`, via Mathlib's
`Measure.exists_subset_measure_lt_top`) and `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul`
(`P_a - z` not bounded below: `¬ ∃ C, ∀ f, ‖f‖ ≤ C ‖(P_a - z) f‖`). B: `…_of_mem_closure`
(`[μ.IsOpenPosMeasure]`, `z ∈ closure (range fun k => ⟪k, a⟫ₘ)`). C, D (in `section MassiveOrbit` /
`MasslessOrbit`, notations `μₘ`, `μ₀`):
`exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_massiveOrbitMeasure_iff_lt_sqrt`
(massive: bounded below iff `r < √⟪q, q⟫ₘ`) and
`…_masslessOrbitMeasure_iff_neg` (massless: iff `r < 0`; reviewers want both names to give the
measure and the condition; the names sit on their own line after `lemma`, and the key-results
entries drop the `Lorentz.ISL2C.` prefix to fit 100 characters), combining B
with `SpectrumCondition.lean`. Helpers: `continuous_massiveOrbitEquiv`, `continuous_masslessOrbitEquiv` (via
`continuous_induced_rng`), `exists_timeComponent_massiveOrbitEquiv_eq` (`√⟪q, q⟫ₘ ≤ r`) and
`exists_timeComponent_masslessOrbitEquiv_eq` (`0 < r`) in the orbit-equivalence files (reviewers
rejected them as private helpers in `Spectrum.lean`), instances `isOpenPosMeasure_massiveOrbitMeasure` and
`isOpenPosMeasure_masslessOrbitMeasure` (density: Mathlib's
`(withDensity_absolutelyContinuous' hf h).isOpenPosMeasure`; reviewers rejected a ForMathlib
wrapper for it; then Mathlib's `IsOpenPosMeasure.comap` with
`isOpen_ne.isOpenEmbedding_subtypeVal` and `Continuous.isOpenPosMeasure_map`). Cites Wikipedia
Spectrum (functional analysis) `#Approximate_point_spectrum` and Multiplication operator
`#Properties`. Tips: `EuclideanSpace.norm_single` does not exist, `by simp` proves
`‖EuclideanSpace.single 0 1‖ = 1`; membership in a `setOf` from `hts hkt` must be restated with
a type ascription before `linarith` sees it; `beta_reduce` before rewriting a `range` membership.
Docs: the operator along `basis (inl 0)` is the energy divided by the speed of light; reviewers
reject calling it "the energy operator" next to `√⟪q, q⟫ₘ` (mass times `c`, not the rest energy),
and calling `√⟪q, q⟫ₘ` "the rest energy" anywhere, overviews and key results included (write
"time component from `√⟪q, q⟫ₘ`, the mass times the speed of light, upwards"). Reviewers also
reject a bare "bounded below" for an operator minus `r` (physicists read it as semiboundedness):
spell out "some constant `C` bounds `‖f‖` by `C` times the norm of `(P - r) f`"; and don't reuse
one letter (`ε`) for a hypothesis's bound variable and the conclusion's tolerance; name the
measure `μ` in every docstring that writes it.

Spectrum along every timelike and spacelike `a`: `Spectrum.lean` sections C, D (now "The spectrum
of a massive / massless particle"): `exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_lt_sqrt`
(future timelike `a`: bounded below iff `r < √⟪q, q⟫ₘ * √⟪a, a⟫ₘ`), `…_masslessOrbitMeasure_iff_neg`
(iff `r < 0`); the `basis_inl` lemmas are now their corollaries. Spacelike `a`:
`not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure` / `_masslessOrbitMeasure`
(every real `r`) and the spatial-axis corollaries `…_basis_inr_sub_smul_…`. Helpers:
`Restricted/Basic.lean` `exists_minkowskiProduct_eq_of_mem_orbit` (components along `a` and along
any `b` with `a` in the orbit of `b` take the same values on an orbit; reuse it to reduce to a
standard vector), `Restricted/Orbit.lean` `mem_orbit_sqrt_smul_basis_inl` (future timelike `a` is
in the orbit of `√⟪a, a⟫ₘ • e_t`) and `mem_orbit_sqrt_neg_smul_basis_inr` (spacelike, any axis),
`Vector/MinkowskiProduct.lean` `minkowskiProduct_basis_inr_left` (`= -w.spatialPart i`) and
`minkowskiProduct_basis_inr_self` (`= -1`). Tip: `rw [Vector.minkowskiProduct_symm]` without
arguments rewrites `⟪a, a⟫ₘ` hidden in `√⟪a, a⟫ₘ` (and in dependent subtype proofs); write
`Vector.minkowskiProduct_symm _ (Vector.basis _)`.

The closure and energy lemmas describe approximate eigenvalues directly. Zero is a spectral limit, not a momentum on the massless orbit.

`ContinuousSpinL2Rep.lean` section B: for finite nonzero invariant measure and nonzero radius,
`continuousSpinL2Representation_nullRotation_const_one_eq_self_iff`, `_nullRotation_eq_one_iff`
and `_nullRotation_const_one_injective` detect null rotations on the constant state of value one.
Use `Measure.eq_of_ae_eq` on continuous phases to recover pointwise equality.
All three docstrings specify the finite nonzero rotation-invariant circle measure.

Spectrum along future null `a`: the two future-timelike iff lemmas of `Spectrum.lean`
(`…_massiveOrbitMeasure_iff_lt_sqrt`, `…_masslessOrbitMeasure_iff_neg`) now take
`0 ≤ ⟪a, a⟫ₘ` instead of `0 < ⟪a, a⟫ₘ`, so they cover future null `a` too (massive: `r < 0`,
since `√0 = 0`); the `basis_inl` corollaries are unchanged. Helpers in `Restricted/Orbit.lean`:
`mem_orbit_basis_inl_add_basis_inr` (future null `a` is in the orbit of `e_t + e_i`, no scaling)
and `exists_minkowskiProduct_eq_of_pos` (`q`, `a` future timelike or null, one of them null:
every `r > 0` is some `⟪k, a⟫ₘ` on the orbit of `q`; the massless-`q` case swaps the roles of
`q` and `a` by Lorentz invariance; reviewers wanted this shared, not repeated in the two iff
proofs). Its null-`a` case is its own lemma
`exists_minkowskiProduct_eq_of_pos_of_minkowskiProduct_self_eq_zero` (explicit
`k = t e_t + s e_x`, `t, s = (⟪p, p⟫ₘ ± r²) / (2 r)`), and the orbit membership of
`t e_t + s e_i` (`0 < t`, `t² - s² = ⟪p, p⟫ₘ`, `0 < p⁰`) is
`smul_basis_inl_add_smul_basis_inr_mem_orbit` (reviewers rejected both as local `have`s; reuse
them).
`Vector/MinkowskiProduct.lean` `minkowskiProduct_basis_inl_add_basis_inr` (`= u⁰ - u^i`;
reviewers rejected the `one_smul` detour through `minkowskiProduct_basis_add_smul_basis`).
The `r = 0` endpoint comes from the closure (values `r + ε / 2`).

Reversed, past-directed and zero four-vectors: `FourMomentumOperator/Basic.lean` section B
`mem_domain_fourMomentumOperator_neg_iff`, `fourMomentumOperator_neg` (`P_{-a} f = -P_a f`),
`mem_domain_fourMomentumOperator_zero` (the domain is everything), `fourMomentumOperator_zero`.
`Spectrum.lean` new section C (old C, D are now D, E):
`exists_norm_le_mul_norm_fourMomentumOperator_neg_sub_smul_iff` (any measure: the bound for
`-a` at `z` iff for `a` at `-z`; reuse it to transfer any spectral statement to `-a`) and
`exists_norm_le_mul_norm_fourMomentumOperator_zero_sub_smul_iff` (`[NeZero μ]`: iff `z ≠ 0`);
section D `…_massiveOrbitMeasure_iff_neg_sqrt_lt` (past timelike or null `a`: iff
`-(√⟪q, q⟫ₘ √⟪a, a⟫ₘ) < r`), section E `…_masslessOrbitMeasure_iff_pos` (iff `0 < r`). Proof
pattern: `obtain ⟨b, rfl⟩ : ∃ b, a = -b`, `Vector.minkowskiProduct_neg_neg`,
`Vector.timeComponent_neg`, then the negation iff and the future-directed lemma.
`SpectrumCondition.lean` (hypothesis `Vector.causallyFollows 0 (-a)` for past causal `a`):
`re_inner_fourMomentumOperator_le_neg_sqrt_mul_sqrt_mul_norm_sq`, `re_inner_fourMomentumOperator_nonpos`,
section D `bijective_…_sub_smul_of_neg_sqrt_lt`, `norm_le_mul_norm_…_sub_smul_of_neg_sqrt_lt`
(via the private `add_sqrt_mul_sqrt_le_norm_minkowskiProduct_sub`). Tips: build the `-a` domain
element as `⟨(f : Lp E 2 μ), (mem_domain_fourMomentumOperator_neg_iff (E := E) μ (a := a)).2 f.2⟩`
(without the named arguments it fails to unify); rewrite `minkowskiProduct_neg_neg` before
`map_neg`, which otherwise splits `⟪-a, -a⟫ₘ`. Docs: write "a four-vector `a` in the causal past
of the origin" (reviewers read "in its causal past" as the past of `q`).

The sign under a full turn is an invariant of every family of one-particle spaces: new ForMathlib
`RepresentationTheory/Intertwining.lean` `Representation.Equiv.eq_of_forall_apply_eq_smul`
(`g` acting by scalars `a`, `b` on two equivalent representations, nonzero spaces: `a = b`) and
`MeasureTheory/Function/LpSpace/Indicator.lean` instance `MeasureTheory.Lp.instNontrivial`
(`[SigmaFinite μ] [NeZero μ] [Nontrivial E]`; so every one-particle space on the massive or
massless orbit measure, and `Lp ℂ 2 ν` for finite nonzero `ν`, is nonzero automatically).
New `InducedUnitaryRepresentationHelicity.lean` `neg_one_zpow_eq_of_inducedUnitaryRepresentationHelicity_equiv`
and `InducedUnitaryRepresentationSpin.lean` `neg_one_pow_eq_of_inducedUnitaryRepresentationSpin_equiv`
(one-line proofs from the `2 π` lemmas); the three continuous-spin parity proofs
(`ContinuousSpinRep.lean`, `ContinuousSpinL2Rep.lean`, `InducedUnitaryRepresentationContinuousSpin.lean`)
now use the shared lemma instead of building a nonzero state by hand. Reuse both for any other
"a central element acts by different scalars" inequivalence.

Spin representations along an orbit: new `SL2C/LittleGroupConj.lean`,
`Lorentz.SL2C.littleGroupConj A p` (`B ↦ A * B * A⁻¹`, a `MulEquiv` from the lifted little group
of `p` to that of `toLorentzGroup A • p`; `coe_…_apply`, `coe_…_symm_apply`, both `rfl`), with
the new `SL2C/Basic.lean` helper `inv_mul_mul_mem_comap_stabilizer`.
`MomentumSpaceSolutions/LittleGroupRep.lean` is now the directory `LittleGroupRep/` (reviewers
asked for it): `Basic.lean` (the old file, minus the two irreducibility lemmas), `Equiv.lean` and
`Irreducible.lean`. `LittleGroupRep/Equiv.lean`: `Fermion.Dirac.littleGroupRepEquiv c m A p :
(littleGroupRep c m p).Equiv ((littleGroupRep c m (toLorentzGroup A • p)).comp
(littleGroupConj A p).toMonoidHom)` (`u ↦ rep A u`, explicit inverse `rep A⁻¹`, so `coe_…_apply`
and `coe_…_symm_apply` are `rfl`), `littleGroupRepEquiv_littleGroupRep_apply`.
`LittleGroupRep/Irreducible.lean` (all `IsIrreducible` results for `littleGroupRep`, moved there
unchanged: `isIrreducible_littleGroupRep_restMomentum`,
`not_isIrreducible_littleGroupRep_of_mem_massShell_zero`; new:)
`isIrreducible_littleGroupRep_toLorentzGroup_smul_iff`, `isIrreducible_littleGroupRep_of_mem_orbit`
(`m ≠ 0`, orbit of `restMomentum c m`, either energy sign) and
`isIrreducible_littleGroupRep_of_mem_massShell` (`0 < m`). ForMathlib
`RepresentationTheory/Irreducible.lean` section B `Representation.isIrreducible_comp_iff_of_surjective`
(an `OrderIso` of subrepresentations; reuse it with any `littleGroupConj`). Tip: pass
`(f := (littleGroupConj A p).toMonoidHom)` explicitly, `MulEquiv.surjective` alone does not unify.
Cites Wikipedia Group action `#Fixed_points_and_stabilizer_subgroups` (`wikipedia_group_action`);
Bekaert–Boulanger §3.1 never states that little groups on one orbit are conjugate.

Antiparticle spin: new `LittleGroupRep/Gamma5Equiv.lean`, `Fermion.Dirac.littleGroupRepGamma5Equiv
c m p : (littleGroupRep c m p).Equiv (littleGroupRep c (-m) p)` (`u ↦ γ⁵ u`, its own inverse),
`coe_…_apply`, `coe_…_symm_apply` (`rfl`), `_littleGroupRep_apply` and
`littleGroupRepGamma5Equiv_littleGroupRepEquiv_apply` (commutes with moving along the orbit).
`LittleGroupRep/Irreducible.lean` section C (old C is now D): `isIrreducible_littleGroupRep_neg_iff`,
`isIrreducible_littleGroupRep_of_mem_neg_massShell` (`0 < m`; via `orbit_neg_restMomentum` and
`restMomentum c (-m) = -restMomentum c m` by `restMomentum_eq_smul_basis`, `_root_.neg_smul`) and
`isIrreducible_littleGroupRep_of_minkowskiProduct_self_eq` (`m ≠ 0`, `⟪p, p⟫ₘ = (m c)²`, any
energy sign and either sign of `m`; via `|m|` and `abs_choice`). Tip: the intertwining proof of
`Representation.Equiv.mk` with `gamma5` hits the maximum recursion depth as a term (defeq unfolds
Physlib's `gamma5`); use `refine LinearMap.ext fun u => Subtype.ext ?_`, `simp only
[LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, coe_littleGroupRep_apply]`,
then `rep_mul_gamma5_eq_gamma5_mul_rep`. Sets of four-vectors need `open scoped Pointwise` for
`-(massShell c m)`. Docs: call `-m` the "mass parameter" (the `v(p)` solve the equation with the
opposite sign of the mass term; the antiparticle's physical mass is still `m`), write shells as
`⟪p, p⟫ₘ = (m * c.val) ^ 2` (reviewers found "the square of the mass times the speed of light"
ambiguous), and say "spinor transformations induced by `SL(2, ℂ)`" for what commutes with `γ⁵`
(a bare "Lorentz transformation" includes parity, which does not).

Parity on massive Dirac spinors: `LorentzGroup/Basic.lean` section D: `val_parity` (`rfl`,
Physlib's `parity` is the Minkowski matrix), `parity_smul_apply` (`(parity • v) μ = η μμ * v μ`),
`parity_smul_basis_inl`. New `LorentzGroup/Orthochronous/Basic.lean`: `isOrthochronous_parity`
(reviewers placed it there, beside Physlib's `IsOrthochronous`, not in `LorentzGroup/Basic.lean`). Write `(LorentzGroup.parity : LorentzGroup 3)`: without the ascription the
`HSMul` instance is stuck. `ToHermitianMatrix.lean` section D `toHermitianMatrix_parity_smul`
(`= ∑ μ, v μ • σ μ`, the adjugate); `RestMomentum/Basic.lean` `parity_smul_restMomentum`;
`StandardBoost.lean` section E `standardBoost_parity_smul` (`= (standardBoost c hm p)⁻¹`, on and
off the shell), and section B `star_coe_standardBoost_mulVec_dotProduct_coe_standardBoost_inv_mulVec`
and `star_coe_standardBoost_inv_mulVec_dotProduct_coe_standardBoost_mulVec` (`(B ξ)†(B⁻¹ η) = ξ†η`
and the swapped form; reviewers rejected repeating the Hermitian rewrite chain, so every `u`/`v`
bilinear proof now uses them); `GammaMatrices.lean` section D `gamma_inl_zero_gamma_inl_zero_apply`,
`gammaMatrix_parity_smul_gamma_inl_zero_apply` (`(Pv)̸ γ⁰ u = γ⁰ v̸ u`, via `gammaMatrix_apply_mk`);
`MomentumSpaceSolutions/Basic.lean` section H
`gamma_inl_zero_apply_mem_momentumSpaceSolutions_parity_smul_iff` (any `m`, `p`; reviewers want
the `parity_smul` in the name, as the momentum on the left is `parity • p`); `USpinor.lean` section E `gamma_inl_zero_uSpinor_apply` (`γ⁰ u(p) = u(p̃)`);
`VSpinor.lean` section E `gamma_inl_zero_vSpinor_apply` (`γ⁰ v(p) = -v(p̃)`: opposite intrinsic
parity) and `star_left_dotProduct_left_add_star_dualRight_dotProduct_dualRight_uSpinor_vSpinor_parity_smul`
(`u†(p) v(p̃) = 0`). `Weyl/LeftHanded.lean` gained `neg_mk` (as in `DualRightHanded.lean`). Cites
Peskin–Schroeder §3.5, §3.6, Steane §I spinor summary (ar5iv `#S1`, no equation anchor there) and
Wikipedia Parity (physics) `#Quantum_field_theory` (`wikipedia_parity_physics`). Parity is not in
the restricted group, so nothing here enters the induced representations; a parity operator on the
one-particle spaces (`f ↦ γ⁰ f(p̃)` with a Wigner-element correction) is not done.

Charge conjugation: new `Fermions/Dirac/ChargeConjugation.lean`, `Fermion.Dirac.chargeConjugation :
Dirac →ₗ⋆[ℂ] Dirac` (antilinear; `⟨ψ, χ⟩ ↦ ⟨-(ε *ᵥ star χ), ε *ᵥ star ψ⟩`, `ε` Physlib's
`metricRaw`; `_mk` is `rfl`), `chargeConjugation_mk_eq_neg_I_smul_gamma` (Peskin's `-i γ² ψ*`),
`chargeConjugation_chargeConjugation` (involution), `chargeConjugation_rep_apply` (commutes with
every `SL(2, ℂ)`, via Physlib's `comm_metricRaw`, `metricRaw_comm_star`),
`chargeConjugation_gammaMatrix_apply` (`C v̸ = -v̸ C`), `chargeConjugation_gamma5_apply`
(`C γ⁵ = -γ⁵ C`). Helpers: frontier `Weyl/Metric.lean` section B (now imports frontier
`PauliMatrices/Basic.lean`) `metricRaw_mul_metricRaw` (`= -1`), `map_star_metricRaw`,
`metricRaw_mul_map_star_sum_smul_pauliMatrix` and `…_sum_minkowskiMatrix_mul_smul_pauliMatrix`
(`ε (v⁰ ± v⃗·σ⃗)* = (v⁰ ∓ v⃗·σ⃗) ε`, stated for `v : Lorentz.Vector`: reviewers rejected raw
components `Fin 1 ⊕ Fin 3 → ℝ` here; lemma docstrings must be one sentence, no restatement, and
must write the Lean forms `∑ μ, v μ • σ μ`, `(…).map star`, `metricRaw *ᵥ star ξ` rather than
`v⁰ + v⃗·σ⃗`, `M*`, `ε ξ*`; overviews may give the textbook form once beside the Lean one, but
key-results entries must use the Lean form too; every docstring and key-results entry must say
what `M`, `v`, `p` are, e.g. "at the four-momentum `p`"); both Weyl files section A `val_add`,
`smul_mk`. `MomentumSpaceSolutions/Basic.lean` (now imports `ChargeConjugation.lean`) section F
`chargeConjugation_mem_momentumSpaceSolutions_neg_iff`. `VSpinor.lean` section F
`chargeConjugation_uSpinor_apply` (`= vSpinor (toLp 2 (-(ε *ᵥ star ξ)))`, Peskin's
`ξ^{-s} = -i σ² ξ*`) and `chargeConjugation_vSpinor_apply` (`= uSpinor (toLp 2 (ε *ᵥ star η))`).
Cites Wikipedia C-symmetry `#Charge_conjugation_in_the_chiral_basis`, `#Majorana_condition`
(`wikipedia_c_symmetry`) and Peskin–Schroeder §3.6. `star (M *ᵥ v) = M.map star *ᵥ star v` is the new ForMathlib
`Matrix.star_mulVec_eq_map_star_mulVec` (`LinearAlgebra/Matrix/ConjTranspose.lean`; reviewers
rejected repeating the rewrite chain, reuse it). Tips: scalar
`-I • -I • …` closes with `simp only [smul_mulVec, smul_smul, neg_mul, mul_neg, I_mul_I, …]`
(with `neg_mul_neg` simp leaves `-(I * -I)`); for the injectivity rewrite give
`(a := gammaMatrix p u)` to `.eq_iff`, else it rewrites the wrong side.

Strong continuity for spin zero: `LorentzGroup/Basic.lean` section C
`instContinuousSMulVector` (`ContinuousSMul (LorentzGroup d) (Vector d)`, via `smul_eq_sum`);
`Restricted/Basic.lean` a `ContinuousSMul (restricted d) (orbit q)` instance (the
`MeasurableConstSMul` instance now follows from it); `Restricted/Orbit.lean` `isGδ_orbit`
(`measurableSet_orbit` is now its corollary) and the instance `instPolishSpaceOrbit`, so every
measure on an orbit is `InnerRegularCompactLTTop` automatically (Mathlib's
`instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace`); `SL2C/Basic.lean`
`continuous_toRestrictedLorentzGroup`; `MassiveOrbitEquiv.lean` `continuous_massiveOrbitEquiv_symm`;
`MassiveOrbitMeasure.lean` instance `isLocallyFiniteMeasure_massiveOrbitMeasure` (via Mathlib's
`IsLocallyFiniteMeasure.withDensity_ofReal` and `MeasurableEquiv.map_apply`).
`InducedUnitaryRepresentation.lean` section C `continuous_inducedUnitaryRepresentation_ofTranslation_apply`
(joint in `(a, f)`, any `D`, via Mathlib's `continuous_prod_of_continuous_lipschitzWith'`), section D
(trivial `D`): `inducedUnitaryRepresentation_trivial_ofSL2C` (`= Lp.compMeasurePreserving (k ↦
toRestrictedLorentzGroup A⁻¹ • k)`), `continuous_inducedUnitaryRepresentation_trivial_ofSL2C`
(`[IsLocallyFiniteMeasure μ]`, via Mathlib's `Continuous.compMeasurePreservingLp` and
`ContinuousMap.continuous_of_continuous_uncurry`) and
`continuous_inducedUnitaryRepresentation_trivial_ofTranslation_mul_ofSL2C` (joint in `(a, A)`).
`InducedUnitaryRepresentationSpinZero.lean` section B: the two massive spin-zero corollaries.
Cites Wikipedia Unitary representation `#Formal_definitions` (`wikipedia_unitary_representation`).
Tips: pass `(Representation.trivial ℂ _ ℂ) continuous_snd (fun _ _ => rfl)` explicitly to the
general lemmas (with `_` the `rw` fails); composing the two continuity lemmas with `exact` times
out, use `.congr fun x => ?_` then `simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]`.
Docs: reviewers want a term such as "Polish space" defined in the overview with the physics reason
it is needed, and instance docstrings without a proof sketch.

Strong continuity for the massless scalar: `MasslessOrbitEquiv.lean`
`continuous_masslessOrbitEquiv_symm`; `MasslessOrbitMeasure.lean` instance
`isLocallyFiniteMeasure_masslessOrbitMeasure` (ball of radius `‖p₀‖ / 2` about the spatial
momentum, weight at most `1 / ‖p₀‖` there; via `masslessOrbitMeasure_apply`, `lintegral_mono_set`,
`setLIntegral_mono`, `setLIntegral_const`). `InducedUnitaryRepresentationHelicity.lean` section D:
`inducedUnitaryRepresentationHelicity_zero` (`n = 0` is `inducedUnitaryRepresentation` with
`Representation.trivial`; one `simp only` with `helicityRepresentation_zero`, which rewrites the
`D` argument together with its dependent proofs), `continuous_…_zero_ofSL2C`,
`continuous_…_zero_ofTranslation_mul_ofSL2C` (the general section D lemmas of
`InducedUnitaryRepresentation.lean`). The file now opens `MatrixGroups` for `SL(2, ℂ)`.
Docs: reviewers reject "bounded away from zero momentum" for the weight `1 / (2 ‖p‖)` (the standard
phrase means "above a positive constant"); write "bounded near any nonzero spatial momentum".

Strong continuity for every spin: `StandardLorentzTransformation.lean` section E
`tendsto_wignerElement_ofSL2C` (if `fun p : orbit => (L p).1` is `ContinuousAt` `k`, the Wigner
element at `toRestrictedLorentzGroup A⁻¹ • k` tends to `1` as `A → 1`; via `wignerElement_eq_iff`).
`InducedUnitaryRepresentation.lean` section E (any `D` continuous unitary, `[IsLocallyFiniteMeasure
μ]`, hypothesis `hLc : ∀ᵐ k ∂μ, ContinuousAt (fun p : orbit => (L p).1) k`):
`tendsto_inducedUnitaryRepresentation_ofSL2C_one`, `continuous_inducedUnitaryRepresentation_ofSL2C`,
`continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C`. Proof: at `A → 1` write
`U(A) f - f = U(A)(f - T(A⁻¹) f) + (U(A) T(A⁻¹) f - f)`, `T` the induced representation of
`Representation.trivial ℂ _ E` (section D, now for any spin space `E`, not only `ℂ`). The first
term has norm `‖f - T(A⁻¹) f‖` (section D continuity); the second has wave function
`D(W_A k) (f k) - f k` (`coeFn_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv`;
reviewers wanted it as its own lemma), handled by dominated convergence with bound `4 ‖f k‖²` in
its own lemma `tendsto_inducedUnitaryRepresentation_ofSL2C_inducedUnitaryRepresentation_trivial_ofSL2C_inv`
(no local finiteness needed; reviewers rejected it inline in the `_one` proof; inside, `set` the
nested state `F A` and the little-group element `W A k` to avoid repeating them);
other `A₀` by the group law. `SL(2, ℂ)` and matrices are first countable by the new ForMathlib
instances in `Mathematics/ForMathlib/Topology/Algebra/Group/Matrix.lean` (reviewers rejected
local `have`s for them). Inputs: `StandardBoost.lean` `continuousAt_coe_standardBoost`
(every `k` of the orbit; write `(standardBoost c hm p.1).1`, a `(p : Vector 3)` ascription fails),
`LightFrontBoost.lean` `ae_continuousAt_coe_lightFrontBoost` (for the `μ₀` of the helicity files).
Corollaries `continuous_…_ofSL2C` and `continuous_…_ofTranslation_mul_ofSL2C` in
`InducedUnitaryRepresentationSpin.lean` (section F), `…SpinOne.lean` (E), `…Helicity.lean` (E, all
`n`; replaces the former helicity-zero lemmas, `inducedUnitaryRepresentationHelicity_zero` is now
section D) and `…ContinuousSpin.lean` (D; that file now opens `MatrixGroups`). There is no
separate spin one-half `L²` file: spin one-half is `inducedUnitaryRepresentationSpin` with `n = 1`.
Docs: reviewers want "the Wigner element of the Lorentz transformation with lift `A`, at the
momentum …", not just "the Wigner element at the momentum …", and key-results entries of
instances must keep every hypothesis (e.g. countably many rows and columns).

Spin-zero states of bounded energy: `LorentzGroup/Restricted/Basic.lean` section D (any `d`,
hypotheses `hq : causallyFollows 0 q` and `hν : ν {k | k⁰ ≤ r} ≠ ⊤`; reviewers placed these
there, not in the plane-wave file, since they never mention `planeWaveIntegral`; the file now
imports the ForMathlib `L2Space.lean`): `integrable_indicator_timeComponent_le` (cut-off of a
`MemLp ψ 2 ν` wave function is integrable; any normed `E`, no `hq`),
`integrable_pow_mul_norm_indicator_timeComponent_le` (all moments, bound `‖k‖ ≤ √2 r`) and
`dense_setOf_forall_integrable_pow_mul_norm` (states of finite moments are dense in `Lp E 2 ν`,
via `L2.tendsto_toLp_indicator` with the sets `{k⁰ ≤ n}`; reuse it for Dirac and photon states).
`Poincare/PlaneWaveIntegral.lean` section G: `contDiff_planeWaveIntegral_indicator_timeComponent_le`
(`ContDiff ℝ ∞`, needs `open scoped ContDiff`), `dAlembertian_planeWaveIntegral_indicator_timeComponent_le`,
`dense_contDiff_and_dAlembertian_planeWaveIntegral_eq_smul` and its
`_massiveOrbitMeasure_eq_smul` corollary (named `dense_contDiff_…`, without `setOf_`, so that
the full name with `Lorentz.ISL2C.` fits a key-results line; reviewers reject unprefixed names in
overviews and key results). Helpers: `Vector/Basic.lean`
`norm_sq_eq_timeComponent_sq_add_norm_spatialPart_sq`, `Causality/CausallyFollows.lean`
`norm_le_sqrt_two_mul_timeComponent_of_causallyFollows`, `Restricted/Basic.lean`
`measurableSet_timeComponent_le`, `MassiveOrbitMeasure.lean`
`massiveOrbitMeasure_setOf_timeComponent_le_lt_top` (the set lies in the image of a closed ball
under the continuous `massiveOrbitEquiv`, compact, and the measure is locally finite). Tips: give
`Dense.mono` its function in tactic mode (`refine (…).mono fun f hf => ?_`), else the source set
is a metavariable; `beta_reduce` before rewriting with `coeFn_toLp` inside `Integrable.congr`.
Docs: a docstring must not mention a hypothesis (e.g. the causal future) the lemma lacks, and
no proof sketch in lemma docstrings. Reviewers reject "Hilbert space `Lp E 2 ν`" for a merely
normed `E` (say "the space … with values in the normed group `E`"; `Lp ℂ 2 ν` is a Hilbert
space), "time component at most any real bound" for `∀ r, ν {k⁰ ≤ r} ≠ ⊤` (write "for every real
bound `r`, … at most `r`"), and an overview claim whose hypotheses come only later. Reviewers
also reject packing the orbit condition, the measure condition and the claim into one sentence,
or wrapping "cut off at …" clauses around the main clause: write short sentences ("Cut `ψ` off at
time component `r`. Its field is smooth. The orbit lies in the causal future of the origin.").

Massless spin-zero states of bounded energy: `MasslessOrbitMeasure.lean` section A
`masslessOrbitMeasure_setOf_timeComponent_le` (`0 ≤ r`: `{k⁰ ≤ r}` has measure `ofReal (π r²)`,
the integral of `1 / (2 ‖p‖)` over the closed ball; via Mathlib's
`integrableOn_ball_of_norm_le_rpow` (`α = 1 < 3`), `integral_fun_norm_addHaar` (polar
coordinates) and `EuclideanSpace.volume_ball_fin_three`) and
`masslessOrbitMeasure_setOf_timeComponent_le_lt_top` (every real `r`, via `max r 0`).
`Poincare/PlaneWaveIntegral.lean` section G
`dense_contDiff_and_dAlembertian_planeWaveIntegral_masslessOrbitMeasure_eq_zero` (smooth fields
with `□ φ = 0` are dense; corollary of the general density lemma). Tips: `measure_mono fun k hk
=> …` as a term does not unfold `⊆`, use `refine (measure_mono fun k hk => ?_).trans_lt …`; for
`Dense.mono` with an `∧` set use `.mono ?_` then `rintro f ⟨hf, hf'⟩`; `diff_null_ae_eq_self`
is now `sdiff_null_ae_eq_self`; `fun_prop` proves `Measurable fun p => 1 / (2 * ‖p‖)` but not
continuity (it needs `p ≠ 0`).

Dirac fields of `L²` spin one-half states: `USpinor.lean` section A
`rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply` (`rfl`: the amplitude of a
`ℂ²` wave function at `k` is `uSpinor c hm k.1 (ξ k)`; rewrite with it by `simp only`, since
`simpa` does not see the defeq at reducible transparency; the file now imports
`InducedRepresentationCongr.lean`), section F `norm_chiralBasis_equivFun_uSpinor_le`
(`≤ √(2 p⁰ / (m c)) ‖ξ‖`, from the density `u†u`), `_le_mul_norm` (`≤ 2 / (m c) ‖p‖ ‖ξ‖`),
`aestronglyMeasurable_chiralBasis_equivFun_uSpinor` (via `uSpinor_apply_eq_mk`, `chiralBasis_repr_mk`,
`SpecialLinearGroup.coe_inv` and the ForMathlib `Matrix.instPseudoMetrizableSpace` /
`Matrix.instSecondCountableTopology` instances) and
`integrable_pow_mul_norm_chiralBasis_equivFun_uSpinor` (moment `n + 1` of `ξ` gives moment `n` of
the amplitudes; any measure on the orbit). `MomentumSpaceSolutions/PlaneWaveIntegral.lean` (now
imports `USpinor.lean`) section C `contDiff_planeWaveIntegral` (chiral components `C^N` from the
moments `≤ N`), section D `contDiff_…_inducedRepresentationCongr_spinOneHalfEquiv_symm`,
`diracOperator_…_inducedRepresentationCongr_spinOneHalfEquiv_symm` (moments 1, 2 of `ξ`, any
measure) and `dense_contDiff_and_diracOperator_planeWaveIntegral_spinOneHalfEquiv_symm_eq_smul`
(`μₘ`, `ℏ ≠ 0`; reviewers wanted `spinOneHalfEquiv_symm` in the name, so that a massless helicity
version can be told apart; the longer suggested name passes 100 characters). Tip: in
that file write the orbit as `MulAction.orbit (restricted 3) (restMomentum c m : Lorentz.Vector)`
(without the ascription an `SMul` instance is stuck); in `USpinor.lean` write `uSpinor c hm k.1`
(the ascription `(k : Lorentz.Vector)` fails there).

Massless Dirac fields of helicity states: `MasslessMomentum/Basic.lean`
`timeComponent_toLorentzGroup_smul_masslessMomentum` (`= E / c (‖A.1 0 1‖² + ‖A.1 1 1‖²)`; give
`(c := c) (E := E)` to `toLorentzGroup_smul_masslessMomentum_eq_iff`, else `E` unifies with the
time component). `HelicityEquiv.lean` (now imports `StandardLorentzTransformation.lean`) section C:
`rep_helicityEquiv_symm_apply` (`rep A` of the amplitudes `a` is
`⟨⟨a.1 • ![A01, A11]⟩, ⟨a.2 • ![star A11, -star A01]⟩⟩`; reuse it instead of computing
`(A⁻¹)ᴴ`), the densities `star_left_dotProduct_left_rep_helicityEquiv_symm` (`= p⁰ / q⁰ ‖a.1‖²`)
and `star_dualRight_dotProduct_dualRight_rep_helicityEquiv_symm`, and
`norm_chiralBasis_equivFun_rep_helicityEquiv_symm_le` (`≤ √(p⁰ / q⁰) ‖a‖`); section D (any
measurable `L`, any measure): `aestronglyMeasurable_chiralBasis_equivFun_rep_helicityEquiv_symm`
and `integrable_pow_mul_norm_chiralBasis_equivFun_rep_helicityEquiv_symm` (moments `n` and `n + 1`
of `ψ` give moment `n`; both are needed, since `‖k‖` can be small on the light cone). These hold for
every `A` with `A q = p`, so no bound on `lightFrontBoost` was needed. Dirac
`MomentumSpaceSolutions/PlaneWaveIntegral.lean` section E, `section MasslessHelicity` (with the
`μ₀` notation): `contDiff_…_inducedRepresentationCongr_helicityEquiv_symm`,
`diracOperator_…_inducedRepresentationCongr_helicityEquiv_symm` (`= 0`) and
`dense_contDiff_and_diracOperator_planeWaveIntegral_helicityEquiv_symm_eq_zero` (in
`Lp ℂ 2 μ₀ × Lp ℂ 2 μ₀`, a pair of helicity states, via `Dense.prod`; any measurable `L`, e.g.
`lightFrontBoost`). Tips: `simp only [Lorentz.ISL2C.inducedRepresentationCongr_apply]` turns the
amplitude into `rep (L k) ((helicityEquiv c hE).symm (ψ k))`; a multi-line term inside
`(by simpa using …)` fails to parse, use a `have` first; `‖(a, b)‖` is `max` (`Prod.norm_def`,
`max_le_add_of_nonneg`). The same change added the ForMathlib instances
`Matrix.instSecondCountableTopology` and `Matrix.instPseudoMetrizableSpace`
(`Topology/Algebra/Group/Matrix.lean`, now imported by `StandardLorentzTransformation.lean`) and
removed the local `inferInstanceAs` copies from `StandardLorentzTransformation.lean` and
`USpinor.lean`; the new measurability proof in `HelicityEquiv.lean` uses the instances directly.
Frontier `Vector/Basic.lean` section A gained `Lorentz.Vector.timeComponent_le_norm`
(`v.timeComponent ≤ ‖v‖`; reviewers rejected repeating its proof as a local `have`; the
`HelicityEquiv.lean` and `USpinor.lean` moment bounds now use it). `Dirac/Basic.lean` section A
gained `chiralBasis_equivFun_apply` (`= ![u.left.val 0, u.left.val 1, u.dualRight.val 0,
u.dualRight.val 1]`) and `norm_chiralBasis_equivFun_le_of_re_star_dotProduct_le` (both Weyl
densities, real part, at most `x * r ^ 2`, `0 ≤ r`: every chiral coordinate at most `√x * r`);
reviewers rejected repeating these steps in the `uSpinor` and helicity bounds, which are now a few
lines from the density lemmas (for a sum of densities, use Mathlib's `dotProduct_star_self_nonneg`
with `open scoped ComplexOrder` and `Complex.nonneg_iff`). Reuse them for any spinor bound.
Docs: write densities in the lemma's Lean form (`star u.left.val ⬝ᵥ u.left.val`, or
`star φ.val ⬝ᵥ φ.val` once `φ` is named), not `ψ†ψ` or a letter the statement lacks; in
`Dirac/Basic.lean` `ψ` already names the left-handed spinor.

Spin matrices (`LorentzAlgebra/HomogeneousPolynomialRepresentation/SpinMatrix.lean`, which defines
`lorentzAlgebra.spinMatrix n i = I • toMatrix (spinStateBasis n) (ρ_n (rotation i))` with its
entries and Hermiticity): sections D–G add the commutation relations
`spinMatrix_mul_spinMatrix_sub_spinMatrix_mul_spinMatrix` (`[S_i, S_{i+1}] = I S_{i+2}`, from
Physlib's `lie_rotation_rotation` through the Lie hom and `LinearMap.toMatrix_mul`; needs the local
`LieRing.ofAssociativeRing` instance for `Ring.lie_def`), `sum_spinMatrix_mul_self`
(`= (n/2 (n/2+1)) • 1`, from `sum_homogeneousPolynomialRepresentation_rotation_mul_self`), the
raising/lowering entries `spinMatrix_zero_add_I_smul_spinMatrix_one_apply` /
`_sub_` (`√(j(j+1) - m m')` above / below the diagonal), `spinMatrix_eq_half_smul_pauliMatrix`
(`n = 1`), `exp_neg_mul_I_smul_spinMatrix_two` (`NormedSpace.exp (-(θ * I) • spinMatrix n 2)` is
the group matrix of `rotationAxis 2 θ`; stated with the exponential on the left so the name can
stay in the `lorentzAlgebra` namespace, as reviewers read `homogeneousPolynomialRepresentation`
there as the Lie-algebra one; via Mathlib's
`exp_diagonal`, `Pi.exp_def`, `Complex.exp_eq_exp_ℂ`) and
`I_smul_toMatrix_homogeneousPolynomialRepresentation_pauliLubanski_restMomentum_inr`
(`I ρ(W^i)` at rest is `m c` times `S_i`; not in key results, its prefixed name passes 100
characters). `RestMomentum/SpinRep.lean` (now imports `SpinMatrix.lean`)
`spinRepresentation_rotationAxis` (now for every axis: the little-group action of the rotation is
`Matrix.toEuclideanCLM` of that exponential). Cites Wikipedia Angular momentum operator
(`wikipedia_angular_momentum_operator`, `#Commutation_relations`,
`#Derivation_using_ladder_operators`, `#Angular_momentum_as_the_generator_of_rotations`). Tips:
inside `first`, `linear_combination` needs `(norm := ring1)` to fail and backtrack; with
`open Matrix` write `Matrix.add_apply`, `Matrix.smul_apply` for matrix entries; a real scalar on
`Module.End ℂ M` becomes complex by `LinearMap.ext` with `LinearMap.smul_apply` and
`Complex.coe_smul`.

Spin `n / 2` covariance and massless helicity: `LorentzAlgebra/HomogeneousPolynomialRepresentation/Basic.lean`
section F `homogeneousPolynomialRepresentation_adjointAction` (`ρ_n(Ad_Λ Y) = D(A) * ρ_n(Y) * D(A⁻¹)`,
`Λ = toLorentzGroup A`, `D` the group representation; proof: induction on polynomials
(`MvPolynomial.induction_on`, `Derivation.leibniz`) with `N' A = A N` for `N' = A N A⁻¹`, then
`fin_cases j` and `linear_combination`; scalars as `C`, entries of `hN` mapped by
`congrArg (C : ℂ → MvPolynomial (Fin 2) ℂ)`; `σ` is Pauli notation under `open PauliMatrix`, so
don't name a variable `σ` there). New `HomogeneousPolynomialRepresentation/HasHelicity.lean`:
`hasHelicity_…_masslessMomentum_spinStateBasis_last` (the lowest spin state has helicity `-n / 2`),
`homogeneousPolynomialRepresentation_pauliLubanski_masslessMomentum_inr_zero_eq_zero_iff` (`E ≠ 0`:
`W_x` kills exactly that line, via the lowering entries of `toMatrix_…_apply`),
`hasHelicity_…_masslessMomentum_iff`, the Lorentz invariance `hasHelicity_…_toLorentzGroup_smul_iff`
(via `Representation.asGroupHom`; give `hasHelicity_lorentzGroup_smul_iff` its `(A := Module.End ℂ _)
(V := _)` explicitly, else the units instance or `SMulCommClass` is stuck),
`hasHelicity_…_toLorentzGroup_smul_masslessMomentum_iff` and
`exists_hasHelicity_homogeneousPolynomialRepresentation_iff` (every massless `p`: the only helicity
is `-n / 2`). `LorentzAlgebra/HasHelicity.lean` gained `HasHelicity.pauliLubanski_smul_eq_zero`
(components where
`p μ = 0` annihilate the state; reuse it). The `PauliLubanski` lemmas now live in the directory
`LorentzAlgebra/PauliLubanski/` (`Basic`, `Covariance`, `MasslessMomentum`, `RestMomentum`,
`Square`).

Spin as a vector and rotations about every axis: `SL2C/CayleyKlein.lean` section B
`exists_cayleyKlein_eq_of_mem_specialUnitaryGroup` (every `SU(2)` matrix is the Cayley–Klein
element of its first column; proof via `star A = adjugate A`, Mathlib's `adjugate_fin_two`) and
`toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup` (reuse it instead of going through
`mem_comap_stabilizer_restMomentum_iff`). `SL2C/Basic.lean` (now imports frontier
`LorentzGroup/Rotations.lean`) `mul_pauliMatrix_mul_conjTranspose_of_mem_rotations`
(`A σ_j Aᴴ = ∑ i, R i j • σ_i` when `toLorentzGroup A` is a rotation; the `hj` block of
`RestMomentum/Basic.lean` `mul_sum_pauliMatrix_mul_conjTranspose` now uses it).
`SL2C/RotationAxis.lean` section D `rotationAxis_one_mul_rotationAxis_two_mul_inv`
(`R_y(π/2) R_z(θ) R_y(π/2)⁻¹ = R_x(θ)`) and `rotationAxis_zero_mul_rotationAxis_two_mul_inv`
(`R_x(-π/2) R_z(θ) R_x(-π/2)⁻¹ = R_y(θ)`). `LeftHandedWeylRepresentation.lean`
`leftHandedWeylRepresentation_injective` (section A, faithful; via
`toHermitianMatrix_injective` and Mathlib's `Matrix.ext_iff_mulVec`) and section G
`leftHandedWeylRepresentation_adjointAction_rotation` (`SU(2)` `A`: `ρ_L(Ad J_i) = ∑ j, R j i • ρ_L(J_j)`).
`HomogeneousPolynomialRepresentation/Basic.lean` section F
`homogeneousPolynomialRepresentation_adjointAction_rotation` (same for `ρ_n`; now a one-line
corollary of `lorentzAlgebra.adjointAction_rotation`, see below).
`SpinMatrix.lean` section H `sum_toLorentzGroup_smul_spinMatrix` (`∑ j, R j i • S_j =
M(A) S_i M(A⁻¹)`, `M` the `spinStateBasis` matrix), `exp_neg_mul_I_smul_sum_toLorentzGroup_smul_spinMatrix`
(spin along the turned z axis generates `A R_z(θ) A⁻¹`, via Mathlib's `Matrix.exp_conj`) and
`exp_neg_mul_I_smul_spinMatrix` (every axis). `RestMomentum/SpinRep.lean`:
`spinRepresentation_rotationAxis` (every axis; replaces the former `_rotationAxis_two`, which was
unused) and `spinRepresentation_toEuclideanCLM_spinMatrix_apply` (spin operators are a vector
operator for the little group). `SpinStateBasis.lean` section A
`toMatrix_homogeneousPolynomialRepresentation_mul_inv` / `_inv_mul` (the `spinStateBasis`
matrices of `A` and `A⁻¹` multiply to `1`; reviewers rejected repeating this as local `have`s).
Tips: `toMatrix (r • f)` for real `r` is `r • toMatrix f` by Mathlib's
`LinearMapClass.map_smul_of_tower` (use `rw`, `simp` does not fire it), then `Complex.coe_smul` on
matrices (on `Module.End ℂ` that rewrite fails; reviewers rejected a local `have` for this step);
`IsUnit.of_mul_eq_one _ hU` for matrices; the CLM apply lemmas are root `mul_apply_eq_comp`, then
`simpa` for sums and scalars.

Massive spin one, the Proca field: new `Poincare/ProcaMomentumSpacePotential/Basic.lean`,
`Lorentz.ISL2C.procaMomentumSpacePotential L ψ k μ = ∑ i, ψ k i * (toLorentzGroup (L k) •
basis (Sum.inr i)) μ` (`L : StandardLorentzTransformation (restMomentum c m)`, `ψ : orbit →
EuclideanSpace ℂ (Fin 3)`, any `L`; `_def` `rfl`), `_add`, `_smul`, `_sub`, at rest with
`L q = 1` (`_inl_of_apply_eq_one` `= 0`, `_inr_of_apply_eq_one` `= ψ q i`),
`sum_inv_mul_procaMomentumSpacePotential` (the matrix of `Λ⁻¹` recovers `ψ k j`; reuse it for
injectivity), `forall_procaMomentumSpacePotential_eq_zero_iff`, the Lorenz condition
`sum_minkowskiMatrix_mul_procaMomentumSpacePotential_eq_zero`, Poincaré covariance
`procaMomentumSpacePotential_inducedRepresentation` (`m ≠ 0`, any `g`, with
`spinOneRepresentation`: translation phase times `Λ_g` of the old potential at
`toRestrictedLorentzGroup g⁻¹.lorentz • k`; exact, no gauge mode), and section D for the field
components `planeWaveIntegral ℏ ρ (fun k => Ã k μ)`: four-vector field covariance
`planeWaveIntegral_procaMomentumSpacePotential_inducedRepresentation` (invariant `ρ`, measurable
`L`, integrable components; via the scalar `planeWaveIntegral_inducedRepresentation_trivial` and
`memLp_inducedRepresentation` with `p = 1`), Klein–Gordon
`dAlembertian_planeWaveIntegral_procaMomentumSpacePotential` (`-(m c)² / ℏ²`), position-space
Lorenz `sum_deriv_planeWaveIntegral_procaMomentumSpacePotential_eq_zero`, and injectivity on
`massiveOrbitMeasure` (`planeWaveIntegral_procaMomentumSpacePotential_inj`, `0 < m`, `ℏ ≠ 0`).
Helpers: `LorentzGroup/Rotations.lean` `rotation_smul_basis_inr` (a rotation sends `e_j` to
`∑ i, R i j • e_i`), `Vector/Representation.lean` `lorentzGroup_smul_basis_apply`
(`(Λ • basis ν) μ = Λ.1 μ ν`, not `@[simp]`). Proof tips: in the covariance proof, rewrite
`inducedRepresentation_apply` and `ofLp_spinOneRepresentation_apply` first, then
`simp only [← MulAction.orbit.coe_smul]` so that `set p := toRestrictedLorentzGroup g⁻¹.lorentz • k`
catches every occurrence (else `ring` sees two different atoms); the Wigner rotation enters via
`← coe_littleGroupToRotations hm ⟨wignerElement L g p, _⟩` and `rotation_smul_basis_inr`.

Smooth Proca fields of `L²` states: `LorentzGroup/Basic.lean` section A
`abs_val_apply_le_abs_val_inl_inl` (any `d`, any Lorentz `Λ`: `|Λ μ ν| ≤ |Λ 0 0|`, from the row-0
and column identities of `sum_minkowskiMatrix_mul_mul_eq` for `Λ` and `transpose Λ`; `nlinarith`
per index case); `RestMomentum/Basic.lean` section B
`abs_mul_abs_val_apply_le_abs_timeComponent_smul_restMomentum` (`|m c| |Λ μ ν| ≤ |(Λ q)⁰|`, no
hypotheses). So no explicit boost matrices are needed: the bound holds for every standard
transformation `L` of `restMomentum`. `StandardLorentzTransformation.lean` section D
`aestronglyMeasurable_toLorentzGroup` (measurable `L` gives a.e.-strongly measurable
`k ↦ toLorentzGroup (L k)`; reuse it for any polarization carried along an orbit).
`ProcaMomentumSpacePotential/Basic.lean`: section A `abs_mul_norm_procaMomentumSpacePotential_le`
(`|m c| ‖Ã k μ‖ ≤ 3 ‖k‖ ‖ψ k‖`), `aestronglyMeasurable_…`, `integrable_pow_mul_norm_…` (moment
`n + 1` of `ψ` gives moment `n` of `Ã`, `m ≠ 0`), `integrable_procaMomentumSpacePotential`;
section D `contDiff_planeWaveIntegral_procaMomentumSpacePotential` (moments `≤ N + 1`). New
`ProcaMomentumSpacePotential/InducedUnitaryRepresentation.lean` (reviewers rejected these
one-particle-space results in `Basic.lean`, which must not import
`InducedUnitaryRepresentationSpinOne.lean`; the name `…SpinOne.lean` would push the root import
line to 106 characters):
`planeWaveIntegral_procaMomentumSpacePotential_inducedUnitaryRepresentationSpinOne` (field of
`U g f` is `Λ` of the old field at `g⁻¹ • x`, first moment of `f` only) and
`dense_contDiff_and_dAlembertian_and_sum_deriv_planeWaveIntegral_procaMomentumSpacePotential`
(any measurable `L`; smooth, Klein–Gordon and Lorenz; reviewers rejected a name omitting the
Lorenz part, so its key-results entry drops the `Lorentz.ISL2C.` prefix to fit 100 characters). `InducedRepresentation.lean` section G
`integrable_pow_mul_norm_inducedRepresentation` and `InducedUnitaryRepresentation.lean` section A
`integrable_pow_mul_norm_inducedUnitaryRepresentation` (Poincaré transformations keep every
moment, via `‖k‖ ≤ ‖actionCLM Λ‖ ‖Λ⁻¹ k‖`; so the finite-moment states form an invariant dense
subspace for every spin). Tips: a multi-line term inside `(by simpa using …)` fails to parse, use
a `have`; `Finset.aestronglyMeasurable_fun_sum` for sums of functions; give the matrix-entry map
`Λ ↦ ((Λ.1 μ ν : ℝ) : ℂ)` a type in a `have` before `comp_aestronglyMeasurable`.

The Proca equation: `SpaceTime/DAlembertian.lean` section D (any `d`, values in any real normed
space, potential as a family `A : Fin 1 ⊕ Fin d → SpaceTime d → M` of components):
`deriv_dAlembertian` (`C³`), `sum_deriv_smul_deriv_sub_smul_deriv` (`∑ μ, ∂_μ (η μμ • ∂_μ A ν -
η νν • ∂_ν A μ) = □ A ν - η νν • ∂_ν (∑ μ, ∂_μ A μ)`, `C²`) and
`sum_deriv_sum_deriv_smul_deriv_sub_smul_deriv_eq_zero` (its divergence vanishes, `C³`); section B
`dAlembertian_clm_comp` (e.g. real parts). `Kinematics/FieldStrength.lean` section C (now imports
`DAlembertian.lean`): `toFieldStrength_eval_eq_smul_deriv_sub_smul_deriv` (Physlib's `F^{μν}` as
that function), `sum_deriv_toFieldStrength_eval`, `sum_deriv_toFieldStrength_eval_eq_neg_sq_mul`
(Klein–Gordon with `-κ ^ 2` + Lorenz give Proca, `C²`) and
`forall_sum_deriv_toFieldStrength_eval_eq_iff` (`C³`, `κ ≠ 0`: Proca iff Klein–Gordon and Lorenz).
`ProcaMomentumSpacePotential/Basic.lean` section D
`sum_deriv_smul_deriv_sub_smul_deriv_planeWaveIntegral_procaMomentumSpacePotential` (the complex
Proca field solves Proca with `-(m c)² / ℏ²`). Scalar `PlaneWaveIntegral.lean`
`contDiff_two_planeWaveIntegral` (`ψ` and `‖k‖² ‖ψ k‖` integrable give `C²`; reuse it with the
Klein–Gordon hypotheses). New `Poincare/ProcaMomentumSpacePotential/ProcaPlaneWaveIntegral.lean`
(reviewers rejected it in `Electromagnetism/Vacuum/`: it is built from
`procaMomentumSpacePotential`, and a Proca field is not a vacuum Maxwell field):
`ElectromagneticPotential.procaPlaneWaveIntegral ℏ L ρ ψ` (real part of the Proca field as a
Physlib potential, like the photon's `planeWaveIntegral`), `_apply_apply` (`rfl`),
`_apply_eq_comp` (component = `reCLM ∘` complex component; use it instead of `rfl`),
`procaPlaneWaveIntegral_inducedRepresentation` (four-vector covariance, `Λ • A (g⁻¹ • x)`),
`contDiff_procaPlaneWaveIntegral` (`C²`), `dAlembertian_procaPlaneWaveIntegral_apply`,
`sum_deriv_procaPlaneWaveIntegral_apply_eq_zero` and the Proca equation with Physlib's field
strength `sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral` (`-(m * c.val / ℏ) ^ 2`).
Hypotheses everywhere: components of `procaMomentumSpacePotential` integrable and their modulus
times `‖k‖²` integrable. Tips: `deriv_const ν 0` for `∂_ ν (0 : SpaceTime d → ℝ) = 0` (via `show`);
`smul_zero` is ambiguous in the Proca file (use `_root_.`); `interval_cases n` on `(n : ℕ∞) ≤ 2`
needs `have : n ≤ 2 := by exact_mod_cast hn` first.

Real Proca field of `L²` states and injectivity: scalar `Poincare/PlaneWaveIntegral.lean` section D
`exists_timeComponent_eq_zero_fourier_eq_planeWaveIntegral_massiveOrbitMeasure` (time-zero Fourier
form on the massive shell, shared by `ae_eq_zero_of_planeWaveIntegral_eq_zero`), new section G
(old G is now H) `ae_add_conj_neg_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero` and
`ae_eq_zero_of_re_planeWaveIntegral_massiveOrbitMeasure_eq_zero` (real field zero everywhere,
`ψ` and `‖k‖ ‖ψ k‖` integrable: `ψ =ᵐ 0`; same proof as the massless one, `p⁰ = √(‖p‖² + ⟪q, q⟫ₘ)`).
`ProcaPlaneWaveIntegral.lean`: section A `procaPlaneWaveIntegral_congr_ae`, `_add`, `_sub`,
`contDiff_procaPlaneWaveIntegral_of_integrable_pow_mul_norm` (moments `≤ N + 1` of `ψ` give `C^N`,
measurable `L`); section E (`μₘ`) `procaPlaneWaveIntegral_eq_zero_iff` and
`procaPlaneWaveIntegral_inj` (components of the potential and `‖k‖` times them integrable).
`ProcaPlaneWaveIntegral.lean` (now imports `InducedUnitaryRepresentationSpinOne.lean`) section F,
inside `section MassiveOrbit`: `procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne` (real
field of `U g f` is `Λ •` the old at `g⁻¹ • x`, first moment of `f`),
`dense_contDiff_and_sum_deriv_toFieldStrength_eval_procaPlaneWaveIntegral` (smooth real fields
solving the Proca equation with Physlib's `toFieldStrength` are dense; any measurable `L`) and
`procaPlaneWaveIntegral_coeFn_inj` (moments 1, 2 of both states). Reviewers rejected these in
`ProcaMomentumSpacePotential/InducedUnitaryRepresentation.lean`: their statements mention
`procaPlaneWaveIntegral`, the most downstream definition, so they go under it. A directory
`ProcaPlaneWaveIntegral/` would push the root import line past 100 characters. In that file write
`ISL2C.` for the one-particle and potential lemmas, and `SL2C.toLorentzGroup`.

Field strength of the real Proca field: `ProcaPlaneWaveIntegral.lean` section A
`differentiable_procaPlaneWaveIntegral` (first moment of the potential); section D (new; the old
sections D, E are now E, F) `toFieldStrength_procaPlaneWaveIntegral_inducedRepresentation` (tensor covariance, via the exact
potential covariance, Physlib's `toFieldStrength_equivariant` and the new general
`toFieldStrength_comp_sub`, no split into translation and Lorentz parts) and
`dAlembertian_toFieldStrength_eval_procaPlaneWaveIntegral` (moments `≤ 3` of the potential);
section G (inside `MassiveOrbit`, `μₘ`): `toFieldStrength_procaPlaneWaveIntegral_inj`,
`ae_eq_of_procaPlaneWaveIntegral_eq_gaugeTransform` (no gauge freedom),
`toFieldStrength_procaPlaneWaveIntegral_inducedUnitaryRepresentationSpinOne` (moments 1, 2 of
`f`) and `toFieldStrength_procaPlaneWaveIntegral_coeFn_inj` (moments 1, 3 of `f`; moment 2 of
the potential needs moment 3 of the state). The file now imports Physlib's
`Kinematics/GaugeTransformation.lean`. General helpers in `Kinematics/FieldStrength.lean`:
`eq_of_toFieldStrength_eq_of_sum_deriv_toFieldStrength_eval_eq` (two Proca solutions with the same
nonzero `κ` and field strength are equal), `dAlembertian_toFieldStrength_eval` (`C³`, Klein–Gordon
components give a Klein–Gordon field strength), section D `toFieldStrength_comp_sub` (field
strength of `⟨fun y => A (y - a)⟩` at `x` is that of `A` at `x - a`; proved componentwise with
Physlib's `deriv_comp_sub`; reuse it for any translation, e.g. a potential-level photon lemma);
`SpaceTime/DAlembertian.lean` `dAlembertian_sub`. Tips: in `FieldStrength.lean` the bare
`contDiff_deriv` resolves to the potential's lemma, write `SpaceTime.contDiff_deriv`;
`ContDiff.const_smul` gives the `fun y => a • f y` form, so state the `a • f` form in a `have`
before `dAlembertian_sub`; `ext y μ` on potentials, then the covariance lemma and `rfl` for
Physlib's `action_val`. Docs: reviewers want each lemma docstring as one physical sentence (e.g.
"transforms as a tensor field under Poincaré transformations"), with no restated formula,
moment conditions, `ℏ ≠ 0`, measure or smoothness hypotheses; leave those to the statement.

Spin operators on the one-particle space: new `Poincare/SpinOperator.lean`,
`ISL2C.spinOperator μ n i : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ] …` (any orbit `q`, any
measure; Mathlib's `ContinuousLinearMap.compLpL` of `Matrix.toEuclideanCLM (spinMatrix n i)`),
`coeFn_spinOperator`, `inner_spinOperator_left`, `isSelfAdjoint_spinOperator`, the commutation
relations `spinOperator_spinOperator_sub_spinOperator_spinOperator`, `sum_spinOperator_spinOperator`
(`j (j + 1)`), `spinOperator_two_of_ae_apply_eq_zero` (z eigenstates), domain and commutation with
`fourMomentumOperator` (`fourMomentumOperator_spinOperator`), and on `μₘ` with
`inducedUnitaryRepresentationSpin`: commutes with translations, vector operator under `SU(2)`
(`inducedUnitaryRepresentationSpin_ofSL2C_spinOperator`) and
`inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis` (the rotation is `exp(-(θ I) • S_i)` after
the trivially induced action, the orbital part). New ForMathlib
`MeasureTheory/Function/LpSpace/Basic.lean`: `ContinuousLinearMap.id_compLpL`, `comp_compLpL`,
`exp_compLpL` (via `NormedSpace.map_exp_of_mem_ball (𝕂 := 𝕜)`: `map_exp` needs `NormedAlgebra ℚ`,
which `E →L[𝕜] E` lacks). Cites Polyzou et al. §4 eq. (73) and §5.1 eq. (111). Tips: pointwise
CLM algebra with root `mul_apply_eq_comp`, `sub_apply`, `sum_apply`, `smul_apply`,
`one_apply_eq_self` (`ContinuousLinearMap.mul_apply` does not exist); the matrix exponential under
`Matrix.Norms.Operator` differs only in instances from the default one, close with `rfl` after
rewriting by `NormedSpace.map_exp`; pull an a.e. statement back along a Lorentz transformation with
`(measurePreserving_smul _ μ).quasiMeasurePreserving.ae`.

Massive light-front boost: new `Poincare/MassiveLightFrontBoost.lean`,
`ISL2C.massiveLightFrontBoost c hm` (`0 < m`), an explicit
`StandardLorentzTransformation (restMomentum c m)`: for `0 < p⁰ + p_z` the upper triangular
`!![s⁻¹, w / s; 0, s]`, `s = √((p⁰ + p_z) / (m c))`, `w = (-p_x + p_y I) / (m c)`, else `1`
(Polyzou eq. (64), lower triangular in his sign convention). No special ray: `p⁰ + p_z > 0` on
the whole shell. Lemmas: `coe_…`, `_of_nonpos`, uniqueness
`massiveLightFrontBoost_toLorentzGroup_smul_restMomentum` (upper triangular `A`, positive real
`A.1 1 1`), `_restMomentum` (`= 1`), `wignerElement_massiveLightFrontBoost_eq_rotationAxis`
(`g.lorentz.1 1 0 = 0`, `g.lorentz.1 1 1 = r * exp((θ / 2) I)`, `0 < r`: Wigner element
`rotationAxis 2 θ` at every `p` on the shell), `wignerElement_massiveLightFrontBoost` (`= 1`),
`_ofSL2C_boostAxis_two`, `_ofSL2C_rotationAxis_two`, `continuousOn_…` (on `{0 < p⁰ + p_z}`),
`continuousAt_…` (every orbit point), `measurable_…`. Helpers:
`MassShell/Basic.lean` section B `apply_inl_zero_sq_eq_of_mem_massShell` (`p⁰² = (m c)² + ∑ p_i²`)
and `apply_inl_zero_add_apply_inr_pos_of_mem_massShell` (`m ≠ 0`, any `d`, any axis);
`ToHermitianMatrix.lean` `toHermitianMatrix_eq_of` (the explicit `!![v⁰ - v_z, -v_x + v_y I;
-v_x - v_y I, v⁰ + v_z]`; reuse it for entry computations instead of the Pauli sums);
`RestMomentum/Basic.lean` section C `toHermitianMatrix_toLorentzGroup_smul_restMomentum`
(`= (m c) • (A Aᴴ)`; reuse it for any explicit massive standard transformation) and
`toLorentzGroup_smul_restMomentum_eq_of_mem_massShell` (the second column `(w / s, s)` with
`A.1 1 0 = 0` gives back `p`; `smul_eq` is just this). Tips: in `RestMomentum/Basic.lean` `ᴴ`
needs `open scoped Matrix in`; `dif_pos` is deprecated, use `simp only [h, ↓reduceDIte]`; to read
entries off `toHermitianMatrix (Λ • q) = …` use `generalize … = p at h ⊢` (a `set` does not
rewrite later `have`s), `congrFun (congrFun h 1) 1` and `simp [Matrix.mul_apply, Fin.sum_univ_two]`.

Light-front spin `j`: new `Poincare/InducedUnitaryRepresentationLightFrontSpin.lean`,
`ISL2C.inducedUnitaryRepresentationLightFrontSpin ℏ c hm n` (`massiveLightFrontBoost`,
`spinRepresentation c m n`, `μₘ` as in the spin `j` file), `coeFn_…`, `_eq_smul`, `_ofTranslation`,
`_eq_rotationAxis` (upper triangular Lorentz part with `h11 : … = r * exp((θ / 2) I)`: the spin is
turned by `spinRepresentation ⟨rotationAxis 2 θ, _⟩` at every momentum; proof `congr 2;
refine congrArg _ (Subtype.ext ?_)` then the Wigner lemma), `_ofSL2C_boostAxis_two` (pure
relabelling, via `θ = 0` and `spinRepresentation_rotationAxis`, `NormedSpace.exp_zero`, `map_one`,
`one_apply_eq_self`), `_ofSL2C_rotationAxis_two`, `_ofSL2C_rotationAxis_two_pi` (any axis, via
`rotationAxis_two_pi` to reduce to the z axis), `neg_one_pow_eq_of_…_equiv`, `norm_…`, `inner_…`,
strong continuity. New `Poincare/InducedUnitaryRepresentationLightFrontSpinEquiv.lean`:
`ISL2C.inducedUnitaryRepresentationLightFrontSpinEquiv ℏ c hm n` (canonical to light-front spin,
`inducedUnitaryRepresentationEquiv` from `standardBoost` to `massiveLightFrontBoost`; at each `k`
the Melosh rotation `(massiveLightFrontBoost c hm k)⁻¹ * standardBoost c hm k`, Polyzou eq. (71),
ar5iv `#S4.E71`), `coeFn_…`, the intertwining lemma (`IntertwiningMap.isIntertwining _ _
e.toIntertwiningMap g f`, no `LinearMap.congr_fun`), `_symm` (`rfl`), `norm_…`, `inner_…`.
`MassiveLightFrontBoost.lean` (now imports `StandardBoost.lean`) section E:
`coe_massiveLightFrontBoost_inv_mul_standardBoost_mem_specialUnitaryGroup` (the Melosh rotation is
in `SU(2)`) and `massiveLightFrontBoost_eq_standardBoost` (on the shell with `p_x = p_y = 0` the
two boosts agree, via the uniqueness lemma; give it `(c := c)`, else the speed of light is a stuck
metavariable).

Explicit Melosh rotation and light-front spin operators: `MassiveLightFrontBoost.lean` section E
`coe_massiveLightFrontBoost_inv_mul_standardBoost` (on the shell, `(L p)⁻¹ * B p` is
`√(2 p⁺ (p⁰ + m c))⁻¹ • !![p⁺ + m c, p_x - p_y I; -p_x - p_y I, p⁺ + m c]`, `p⁺ = p⁰ + p_z`; proof:
`adjugate_fin_two_of`, `toHermitianMatrix_eq_of`, `generalize` both square roots, `field_simp`,
`linear_combination` with `s² m c = p⁺` and the shell relation) and
`massiveLightFrontBoost_inv_mul_standardBoost_eq_one_iff` (identity iff `p_x = p_y = 0`).
Polyzou gives only the definition (eq. (71)), no closed form; the docs say the matrix is computed
here. `InducedUnitaryRepresentationLightFrontSpinEquiv.lean`
`coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_toEuclideanCLM` (`n = 1`: the
equivalence multiplies the `ℂ²` spin state by that matrix, via `spinRepresentation_one`).
`InducedUnitaryRepresentationLightFrontSpin.lean`
`coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_translationPhase_smul` (every light-front
boost, upper triangular with positive real `g.lorentz.1 1 1 = r`, only relabels and multiplies by
the translation phase; the z-boost lemma is now its corollary). `SpinOperator.lean` (now imports
the light-front file) section E: translations, `inducedUnitaryRepresentationLightFrontSpin_spinOperator`
(every light-front boost commutes with every `spinOperator`), the z-boost corollary,
`inducedUnitaryRepresentationLightFrontSpin_spinOperator_two` (any upper triangular Lorentz part
commutes with `S_z`, via Mathlib's `Commute.exp_right` on `spinMatrix n 2`) and the z-rotation
corollary. Tip: in `SpinOperator.lean` section D/E lemmas take `n` before `ℏ c hm`.

Melosh rotation about a transverse axis: `MassiveLightFrontBoost.lean` (now imports
`SL2C/AxisAngleRotation.lean`) section F: `coe_massiveLightFrontBoost_inv_mul_standardBoost_eq_smul_sub`
(Pauli form `N⁻¹ • ((p⁺ + m c) • 1 - I • vectorMatrix ![p_y, -p_x, 0])`, `N = √(2 p⁺ (p⁰ + m c))`;
the sign is checked: `![p_y, -p_x, 0]` is `p⃗ × ẑ`),
`massiveLightFrontBoost_inv_mul_standardBoost_eq_axisAngleRotation` (any unit `u` with
`√(p_x² + p_y²) • u = ![p_y, -p_x, 0]`: Melosh = `axisAngleRotation u hu (2 * arctan (√(p_x² + p_y²)
/ (p⁺ + m c)))`; via Mathlib's `Real.cos_arctan`, `Real.sin_arctan` and `N² = (p⁺ + m c)² + p_⊥²`),
`exists_…_eq_axisAngleRotation` (such `u` exists; for `p_⊥ = 0` any unit vector) and
`toLorentzGroup_…_smul_of_apply_inr_eq` (the Lorentz image fixes the axis `r • ![p_y, -p_x, 0]`).
`InducedUnitaryRepresentationLightFrontSpinEquiv.lean`
`coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_eq_exp` (every spin: a.e. the equivalence
applies `exp(-(θ I) • ∑ u i • spinMatrix n i)`, via `spinRepresentation_axisAngleRotation`).
`SpinOperator.lean` (now imports the equivalence file) section F
`coeFn_inducedUnitaryRepresentationLightFrontSpinEquiv_spinOperator` (`e (S_i f) =ᵐ ∑ j, R_{ji}(k) •
S_j (e f)`, `R` the Lorentz image of the Melosh rotation at `k`, via
`spinRepresentation_toEuclideanCLM_spinMatrix_apply`) and `…_of_apply_inr_eq_zero` (momenta along
z: the two spins agree). Tip: in a statement `∀ (u) (hu : …), …` where `hu` is unused the linter
warns; write `∀ u, … → …`. A `nlinarith [...]` hint list split over two lines fails to parse.

Rotations about any axis: new `Relativity/SL2C/AxisAngleRotation.lean`,
`Lorentz.SL2C.axisAngleRotation u hu θ` (`u : Fin 3 → ℝ`, `hu : ∑ i, u i ^ 2 = 1`; the
Cayley–Klein element with matrix `cos (θ / 2) - I sin (θ / 2) (vectorMatrix u)`,
`coe_axisAngleRotation`; the name is Wikipedia's "axis–angle representation"). Lemmas:
`_mem_specialUnitaryGroup`, `_congr` (equal axes, any proofs), `_single` (`= rotationAxis i θ`),
`_neg_axis`, `_add`, `_zero_angle`, `_neg`, `_two_pi`, `_add_two_pi`, `coe_axisAngleRotation_eq_exp`
(`= exp ρ_L(θ • ∑ u i • rotation i)`), `toLorentzGroup_axisAngleRotation` (`= exp (θ • ∑ u_i J_i)`),
`_mem_rotations`, `toLorentzGroup_axisAngleRotation_smul_of_apply_inr_eq` (fixes every `v` with
spatial part `r • u`, via `Commute` with `vectorMatrix u` and unitarity),
`mul_axisAngleRotation_mul_inv` (`A ∈ SU(2)` turns the axis by its spatial block) and
`exists_mul_rotationAxis_two_mul_inv_eq` (conjugate of `rotationAxis 2 θ` by an `SU(2)` `A` with
column 2 equal to `u`; reuse it to reduce any axis to z). `RestMomentum/SpinRep.lean`
`spinRepresentation_axisAngleRotation` (`exp(-(θ I) • ∑ u i • spinMatrix n i)`) and
`_axisAngleRotation_two_pi`. Helpers: `LorentzGroup/Rotations.lean`
`sum_sq_sum_rotation_val_mul` (the spatial block keeps lengths; via `ofSpecialOrthogonal.symm`,
whose matrix is defeq to the spatial block), `PauliMatrices/Basic.lean` `vectorMatrix_eq_sum`
(use it instead of unfolding `vectorMatrix`), `SL2C/Basic.lean`
`mul_vectorMatrix_mul_conjTranspose_of_mem_rotations`, `SL2C/CayleyKlein.lean`
`coe_inv_of_mem_specialUnitaryGroup` (`(A⁻¹).1 = A.1ᴴ` in `SU(2)`; the Weyl file's
`leftHandedWeylRepresentation_adjointAction_rotation` now uses it). Tips: write the unit vector
along an axis as `(Pi.single i 1 : Fin 3 → ℝ)` in hypotheses (otherwise the type family of
`Pi.single` is a metavariable); `I • vectorMatrix u` cubes to minus itself, so
`NormedSpace.exp_smul_of_pow_three_eq_neg` sums the series.

Rodrigues' formula for rotations about any axis: new `Mathematics/Modules/CrossProductMatrix.lean`
(mirrors Physlib's file; `Matrix.crossProductMatrix_mul_self` (`= vecMulVec ω ω - (ω ⬝ᵥ ω) • 1`),
`_pow_three` (`= -(ω ⬝ᵥ ω) • [ω]ₓ`), `_map_mulVec` (mapped by a ring hom into `R`, e.g. `ℂ`, still
the cross product; use it instead of unfolding `crossProductMatrix` for complex vectors)).
`LorentzAlgebra/Basis.lean` `sum_smul_rotation_val` (`(∑ u i • J_i).1 = fromBlocks 0 0 0 [u]ₓ`:
Physlib's `J_i` act on space as `e_i ×`, so active right-handed rotations) and
`sum_smul_rotation_pow_three` (unit `u`); `ExponentialMap.lean` `exp_smul_sum_smul_rotation`
(Rodrigues for any unit axis). `AxisAngleRotation.lean` section C
`toLorentzGroup_axisAngleRotation_eq_fromBlocks` (`fromBlocks 1 0 0 (cos θ • 1 + sin θ • [u]ₓ +
(1 - cos θ) • vecMulVec u u)`) and `spatialPart_toLorentzGroup_axisAngleRotation_smul`
(`cos θ • w + sin θ • (u ⨯₃ w) + ((1 - cos θ) * (u ⬝ᵥ w)) • u`). `SpinOneRep/Basic.lean`
`spinOneRepresentation_axisAngleRotation` (same formula on complex polarizations, `u` cast to
`ℂ`). `InducedUnitaryRepresentationSpinOne.lean` `coeFn_…_ofSL2C_axisAngleRotation` (a.e.
formula) and `_axisAngleRotation_two_pi`; `InducedUnitaryRepresentationSpin.lean`
`_ofSL2C_axisAngleRotation_two_pi`; `SpinOperator.lean`
`inducedUnitaryRepresentationSpin_ofSL2C_axisAngleRotation` (`exp(-(θ I) • ∑ u i • S_i)` after the
trivially induced action; the `rotationAxis` lemma is now its corollary via
`axisAngleRotation_single`). Tips: Physlib's simp set turns `(toLorentzGroup A).1` into `toMatrix A`
first, so rewrite with `toLorentzGroup_axisAngleRotation_eq_fromBlocks` by `rw` (after
`Matrix.of_apply`) before `simp`; `Real.instAdd` is not exposed, so unification of `(M *ᵥ w) i`
with a `Finset` sum fails: `rw [mulVec, dotProduct] at h` first; on `spinOperator` sums,
`zero_smul`/`one_smul` need their arguments explicitly (`zero_smul ℂ (spinOperator μₘ n j)`), as
the instance problem is otherwise stuck; `Matrix.mul_zero` (not `mul_zero`) for block products of
different shapes.

Spin-one matrices in the Cartesian basis: new `Relativity/LorentzAlgebra/SpinOneMatrix.lean`,
`lorentzAlgebra.spinOneMatrix i = I • Matrix.of fun j k => ((rotation i).1 (inr j) (inr k) : ℂ)`
(`I` times Physlib's rotation generator on space, i.e. `I` times Wikipedia's `L_i` of the 3D
rotation group, `#Lie_algebra`, `wikipedia_3d_rotation_group`). Lemmas: `spinOneMatrix_apply`
(`-I ε_{ijk}` as an `if` on `i + 1`, `i + 2`), the explicit `spinOneMatrix_zero/_one/_two`
(`!![…]`; use them for computations), `isHermitian_…`, the commutation relations
`spinOneMatrix_mul_spinOneMatrix_sub_spinOneMatrix_mul_spinOneMatrix`, `sum_spinOneMatrix_mul_self`
(`= 2 • 1`), `spinOneMatrix_two_mulVec_single_two` (`= 0`), `spinOneMatrix_two_mulVec_one_I_zero`
(`s • ![1, s I, 0]`), `sum_smul_spinOneMatrix` (`= I • (crossProductMatrix u).map ofRealHom`) and
Rodrigues `exp_neg_mul_I_smul_sum_smul_spinOneMatrix` (unit `u`; via the ForMathlib
`exp_smul_of_pow_three_eq_neg` on complex matrices, `← RingHom.mapMatrix_apply, ← map_pow` for
powers of the mapped cross product matrix, then `← Complex.coe_smul` and `module`).
`SpinOneRep/Basic.lean` section C: `spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM`
(`exp(-(θ I) • ∑ u i • spinOneMatrix i)`; the Rodrigues lemma `spinOneRepresentation_axisAngleRotation`
now follows from it, so the spatial-block computation appears once) and
`spinOneRepresentation_rotationAxis` (each coordinate axis, via `axisAngleRotation_single` and a
`Subtype.ext` equality of little-group elements; `rw` of `rotationAxis` inside `⟨_, proof⟩` fails).
`SpinOneMatrix.lean` section E `Matrix.sphericalBasisMatrix_mul_spinOneMatrix`
(`sphericalBasisMatrix * spinOneMatrix i = spinMatrix 2 i * sphericalBasisMatrix`, by entries with
`field_simp`, `ring_nf` and `√2 ^ 2 = 2`, `I_sq`; reviewers wanted it as its own lemma rather than a
`have`, then in the `Matrix` namespace (declared as `_root_.Matrix.…` inside `lorentzAlgebra`) and
in `SpinOneMatrix.lean`, not `SpinOneEquiv.lean`, since it never mentions `spinOneEquiv`; that file
now imports `SpinMatrix.lean` and `SphericalBasisMatrix.lean`; reuse it for the `L²` spin
operators). `SpinOneEquiv.lean` section D `spinOneEquiv_toEuclideanCLM_spinOneMatrix_apply`
(the equivalence turns `spinOneMatrix i` into `spinMatrix 2 i`). Tip: `Fin (2 + 1)` and `Fin 3`
unify, so the two `toEuclideanCLM` sides typecheck with `(n := Fin (2 + 1))`.

Cartesian spin-one operators on `L²`: new `Poincare/SpinOneOperator.lean`,
`ISL2C.spinOneOperator μ i` (any orbit, any measure; `compLpL` of
`toEuclideanCLM (spinOneMatrix i)` on `Lp (EuclideanSpace ℂ (Fin 3)) 2 μ`), `coeFn_…`,
`inner_…_left`, `isSelfAdjoint_…`, commutation relations, `sum_spinOneOperator_spinOneOperator`
(`2 • f`), z eigenstates (`spinOneOperator_two_eq_zero_of_ae_eq_smul_single_two`;
`spinOneOperator_two_eq_smul_of_ae_eq_smul_toLp`: circular `![1, s I, 0]`, `= s • f`; hypotheses `∀ᵐ k, ∃ a, f k = a • v`),
four-momentum domain and commutation, section D (any `ℏ`, `L`, measurable `hL`, invariant `μ`,
`m ≠ 0`) `inducedUnitaryRepresentationCongr_spinOneOperator` (the congr equivalence of
`spinOneEquiv` turns `spinOneOperator μ i` into `spinOperator μ 2 i`), section E (`μₘ`,
`inducedUnitaryRepresentationSpinOne`): translations commute, the vector-operator law
`inducedUnitaryRepresentationSpinOne_ofSL2C_spinOneOperator` (proved through the congr
equivalence from the spin `j` law, injectivity by `EquivLike.injective e`, no pointwise `SO(3)`
identity needed), `_ofSL2C_axisAngleRotation` (`exp(-(θ I) • ∑ u i • S_i)` after the trivially
induced action) and `_ofSL2C_rotationAxis`.

Rotations and the cross product, spin one as a vector operator: new ForMathlib
`LinearAlgebra/CrossProduct.lean`, `Matrix.mulVec_cross_mulVec` (`(M a) ⨯₃ (M b) = (adj M)ᵀ (a ⨯₃
b)`, any commutative ring, `adjugate_fin_three` brute force) and
`Matrix.mulVec_cross_of_transpose_mul_self_eq_one` (`Mᵀ M = 1`, `det M = 1`: `M` commutes with
`⨯₃`; stated with these hypotheses, not `specialOrthogonalGroup`, so it applies to real rotations
mapped to `ℂ`, where Mathlib's `orthogonalGroup` would pick the complex star). New ForMathlib
`LinearAlgebra/UnitaryGroup.lean`: `Matrix.transpose_map_mul_map_of_mem_orthogonalGroup` and
`Matrix.det_map_of_mem_specialOrthogonalGroup` (an `SO(n)` matrix mapped by a ring hom, e.g. the
little-group rotation read in `ℂ`; reviewers rejected repeating these as local `have`s). Mathematics
`Modules/CrossProductMatrix.lean` section C `Matrix.mul_crossProductMatrix_mul_transpose`
(`R [ω]ₓ Rᵀ = [R ω]ₓ`, `R ∈ specialOrthogonalGroup (Fin 3) ℝ`; membership via
`(mem_orthogonalGroup_iff' _ _)`, explicit arguments). `AdjointAction.lean` section E (now imports
Physlib's `LorentzGroup/Rotations.lean` and frontier `Basis.lean`):
`adjointAction_sum_smul_rotation` (`Λ ∈ Rotations 3`: `Λ (∑ u i • J_i) Λ⁻¹ = ∑ i, (R u) i • J_i`,
`R` the spatial block; proof writes `Λ.1 = fromBlocks 1 0 0 R`, `(Λ⁻¹).1 = fromBlocks 1 0 0 Rᵀ` via
`ofSpecialOrthogonal.apply_symm_apply` and `map_inv`) and `adjointAction_rotation` (coordinate
axes; reuse it). `SpinOneMatrix.lean` section D (old D, E are now E, F)
`star_dotProduct_spinOneMatrix_mulVec` (`star v ⬝ᵥ (S_i v) = I (v ⨯₃ star v) i`, the spin
expectation value) and `_ofReal` (linear polarizations: zero); section E
`map_mul_sum_smul_spinOneMatrix_mul_transpose` (`R (u·S) Rᵀ = (R u)·S`, `R` real `SO(3)` mapped to
`ℂ`) and `map_mul_spinOneMatrix_mul_transpose`. `SpinOneRep/Basic.lean` section D: the pointwise
vector-operator law `spinOneRepresentation_toEuclideanCLM_spinOneMatrix_apply` (same form as the
spin `j` one), the spin along `u` `…_sum_smul_spinOneMatrix_apply`, `spinOneRepresentation_toLp_cross`
(the little group keeps `v ⨯₃ w`) and `star_dotProduct_spinOneMatrix_mulVec_spinOneRepresentation`
(the spin expectation value turns with the rotation). Tips: the rotation matrix of `A` is
`ofSpecialOrthogonal.symm (littleGroupToRotations c hm A)`, whose entries are defeq to the spatial
block of `toLorentzGroup A`; state intermediate matrix identities with its entries and close the
final goal with `exact` (simp/`simpa` do not see the defeq); a `rw` of `Λ.1 = fromBlocks …` also
rewrites `Λ` inside the other side, so first rewrite that side into `R *ᵥ u` by a `rfl` `have`;
`⨯₃` binds tighter than `*ᵥ`, so parenthesize `(M *ᵥ a) ⨯₃ (M *ᵥ b)`. Docs say "spin expectation
value" (for `v` of unit length), not "mean spin".

Pauli–Lubanski vector on the massive one-particle space: new `Poincare/PauliLubanskiMatrix.lean`,
`ISL2C.pauliLubanskiMatrix L n k μ = ∑ i, (m c Λ.1 μ (inr i) : ℂ) • spinMatrix n i`
(`Λ = toLorentzGroup (L k)`, any `L : StandardLorentzTransformation (restMomentum c m)`; the
canonical-spin form, Polyzou eq. (63) read backwards), `_def`,
`pauliLubanskiMatrix_eq_sum_toMatrix_pauliLubanski` (`Λ` applied to the Lie-algebra `I ρ_n(W^i)`
at rest; the long lemma name only fits after `open lorentzAlgebra in`, placed before the
docstring), the rest values (`L k = 1`: time component `0`, spatial `m c S_j`), `isHermitian_…`,
`W·k = 0` on the orbit (`sum_smul_pauliLubanskiMatrix_eq_zero`, weights `η μμ k μ`) and
`W² = -(m c)² j (j + 1)` at every `k` (`sum_minkowskiMatrix_smul_pauliLubanskiMatrix_mul_self`;
proof: `generalize toLorentzGroup (L k) = Λ` after unfolding, then the column identity),
`toEuclideanCLM_pauliLubanskiMatrix_apply`. Helper `LorentzGroup/Basic.lean`
`sum_minkowskiMatrix_mul_mul_eq'` (the column version of `sum_minkowskiMatrix_mul_mul_eq`).
New `Poincare/PauliLubanskiOperator.lean`: `ISL2C.pauliLubanskiOperator ρ L n μ` (measure `ρ`,
spacetime index `μ`; `LinearPMap` multiplying by `toEuclideanCLM (pauliLubanskiMatrix …)`, domain
the states keeping square integrability, built like `fourMomentumOperator`), `mem_domain_…_iff`,
`coeFn_…`, `coeFn_…_eq_sum_spinOperator` (combination of `spinOperator`),
`isFormalAdjoint_…`, `sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero`
(`∑ μ, P_{e_μ} (W^μ f) = 0`, no `η`: `P_{e_μ}` multiplies by `k_μ`; reviewers want `_eq_zero` in
the name) and `sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator` (the second
Casimir, domain hypotheses as for `P²`). Tips: in this namespace `smul_zero`, `zero_apply` need
`_root_.`; `ContinuousLinearMap.sum_apply` does not exist, use root `sum_apply`. Docs: reviewers
want each lemma docstring as one physical sentence ("is symmetric", "is orthogonal to the
four-momentum"), with no restated sums, entries or domain hypotheses, and no docstring at all on
technical lemmas such as `mem_domain_…_iff` and `toEuclideanCLM_pauliLubanskiMatrix_apply`.
`PauliLubanskiMatrix.lean` section C: `norm_toEuclideanCLM_pauliLubanskiMatrix_apply_le`
(`‖M(k) v‖ ≤ (∑ i ‖S_i‖) ‖k‖ ‖v‖`, any `L`) and
`aestronglyMeasurable_toEuclideanCLM_pauliLubanskiMatrix_apply` (measurable `L`; reviewers moved
both out of the operator file, since they never mention the operator).
`PauliLubanskiOperator.lean` section C (dense domain, measurable `L`):
`mem_domain_pauliLubanskiOperator_of_memLp_norm_smul` (`‖k‖ • f k` in `L²`),
`mem_domain_…_of_ae_eq_zero_of_lt_norm` (states vanishing for `r < ‖k‖`; in every component's
domain), `pauliLubanskiOperator_ae_eq_zero_of_lt_norm` (`W^μ` keeps bounded four-momentum, so
`W²` and `W·P` apply on these states) and `dense_domain_pauliLubanskiOperator`, via
`Restricted/Basic.lean` section D `Lorentz.Vector.dense_setOf_ae_eq_zero_of_lt_norm` (states of
bounded Euclidean four-momentum norm are dense, any `d`, any orbit, any measure, explicit `ν`;
reviewers rejected it in the Pauli–Lubanski file and in `FourMomentumOperator/Basic.lean`, since
it mentions neither operator; it sits beside `dense_setOf_forall_integrable_pow_mul_norm`). Section D (Poincaré covariance, `hm : m ≠ 0`,
invariant `ρ`, the representation `inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ`):
`coeFn_inducedUnitaryRepresentation_sum_smul_pauliLubanskiOperator`,
`inducedUnitaryRepresentation_mem_domain_pauliLubanskiOperator` (needs `f` in all four domains),
`pauliLubanskiOperator_inducedUnitaryRepresentation` (`W^μ (U g f) = U g (∑ ν, Λ_g μ ν • W^ν f)`),
and the translation pair `…_ofTranslation_mem_domain_…`, `…_ofTranslation` (one domain suffices).
Pointwise input: `WignerElement.lean` (now imports frontier `LorentzGroup/Rotations.lean`)
`toLorentzGroup_val_apply_inr_momentumAction_smul` (any `L`, Wigner
element a rotation: spatial columns of `Λ_{L(g p)}` from `Λ_g Λ_{L p}` and the transposed rotation
block; via `lorentz_eq_mul_wignerElement`, `rotation_val_inl_inr` and the new
`LorentzGroup/Rotations.lean` `sum_rotation_val_mul_rotation_val` (spatial rows of a rotation are
orthonormal, via `ofSpecialOrthogonal.symm`; reviewers rejected it as a local `have`; in that file
write `Matrix.mul_apply`, the bare name picks another lemma); reviewers placed it beside
`wignerElement`, since it never
mentions the Pauli–Lubanski matrix; massive case: pass
`(littleGroupToRotations c hm ⟨_, L.wignerElement_mem_comap_stabilizer g hp⟩).2`), and
`PauliLubanskiMatrix.lean` section D
`toEuclideanCLM_pauliLubanskiMatrix_momentumAction_smul_spinRepresentation_apply` (via
`spinRepresentation_toEuclideanCLM_spinMatrix_apply`; its key-results entry drops the prefix).
Docs: reviewers want technical domain lemmas with one short sentence (no restated hypotheses), and
"rotates" / "Wigner rotation" for the massive Wigner element, not "turns", and a lemma docstring
as one sentence ("When …, …"), not a setup sentence followed by the result.
Tips: the Wigner element in `inducedRepresentation_apply` is at the vector
`toRestrictedLorentzGroup g⁻¹.lorentz • ↑k`, not the coerced orbit point, so `rw` with the
pointwise lemma fails; instantiate it as a `have`, rewrite `momentumAction.smul g ↑p = k`
(`MulAction.orbit.coe_smul, ← momentumAction_smul, momentumAction_smul_inv_smul`) in it, then
`exact congrArg _ h.symm`; `Sum.inl default` appears after `Fintype.sum_sum_type`, add
`Fin.default_eq_zero` before `rotation_val_inl_inr`; give the `inducedUnitaryRepresentation`
lemmas all their arguments in `filter_upwards` (with `_` the `InnerProductSpace` instance is
stuck).

Lorentz image of the standard boost and canonical Pauli–Lubanski vector: `ToHermitianMatrix.lean`
section C `toHermitianMatrix_add_adjugate` (`V v + adj V v = 2 v⁰`),
`toHermitianMatrix_mul_adjugate_add_toHermitianMatrix_mul_adjugate` (polarized determinant, via
Physlib's `vectorMatrix_anticommutator`) and `toHermitianMatrix_mul_adjugate_mul_toHermitianMatrix`
(`V a adj(V v) V a = V(2⟪a, v⟫ₘ a - ⟪a, a⟫ₘ v)`; reuse it for any Hermitian `SL(2, ℂ)` matrix
`X / √⟪a, a⟫ₘ`, writing `V x = 2 x⁰ - adj (V x)`). `StandardBoost.lean` section F (now imports
frontier `Vector/Representation.lean` and the new `Velocity/Basic.lean`):
`toLorentzGroup_standardBoost_smul` (action on any `x`, via the identity above; reviewers wanted
it split out) and `toLorentzGroup_standardBoost` (on the shell,
`= generalizedBoost 0 ⟨(m c)⁻¹ • p, inv_smul_mem_velocity_of_mem_massShell hm hp⟩`, Physlib's
pure boost; proof compares actions on every `x` through `toHermitianMatrix_injective`, then
`generalizedBoost_apply_expand` and `match_scalars <;> field_simp <;> ring`; matrices equal via
`lorentzGroup_smul_basis_apply`), the entries `_val_inl_inl` (`p⁰ / (m c)`), `_val_inr_inl`,
`_val_inl_inr` (`p^i / (m c)`), `_val_inr_inr` (`δ_ij + p^i p^j / (m c (p⁰ + m c))`; all from a
private helper on `generalizedBoost_apply_eq_toCoord`) and
`transpose_toLorentzGroup_standardBoost_val` (symmetric, every `p`). `PauliLubanskiMatrix.lean`
(now imports `StandardBoost.lean`) section E: `pauliLubanskiMatrix_standardBoost_inl`
(`= ∑ i, k^i • S_i`), `_inr` (`m c S_j + (k^j / (k⁰ + m c)) • ∑ i, k^i • S_i`),
`_inr_of_apply_eq_zero` (transverse axis: as at rest), and for motion along z
`_inl_of_apply_eq_zero` (`k_z S_z`) and `_inr_two_of_apply_eq_zero` (`k⁰ S_z`). Cites Polyzou et
al. eq. (19) (ar5iv `#S2.E19`, the canonical boost matrix). New
`Relativity/Tensors/RealTensor/Velocity/Basic.lean`: `Lorentz.Velocity.coe_zero` (the rest
four-velocity is `basis (inl 0)`; reviewers rejected local `rfl` haves for it, reuse it). Tips:
after `fin_cases` on `Fin 1` the index is `(fun i => i) ⟨0, _⟩` and entry lemmas don't rewrite,
use `obtain rfl : μ = 0 := Subsingleton.elim _ _`; for inner products with the time basis vector
on the right use `minkowskiProduct_basis_right` with `← timeComponent_eq_apply_inl_zero`.
Docs: reviewers reject proof reasons in lemma docstrings ("since the trace is `2 v⁰`", "from those
of the generalized boost"), and want technical private helpers left without a docstring. They
also reject docstrings that copy out an entry formula (`p (Sum.inr i) p (Sum.inr j) / (m c (p⁰ +
m c))`, `m c S_j + k^j W⁰ / (k⁰ + m c)`): name the physics in words ("the identity plus a term
along the spatial momentum, as for a pure boost", "the spin along the momentum").

Continuous spin irreducible on `L²`: new `MasslessMomentum/ContinuousSpinIrrep.lean` (the name
keeps the root import line within 100 characters), any `[ν.IsMulLeftInvariant] [SFinite ν]`, `μ ≠ 0`:
`ae_eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_nullRotation`,
`eq_zero_or_eq_zero_of_forall_ae_continuousSpinL2Representation_axialRotation`,
`eq_zero_or_eq_zero_of_forall_inner_continuousSpinL2Representation_eq_zero` (`g` orthogonal to all
transforms of `f`), `topologicalClosure_span_range_continuousSpinL2Representation_eq_top` (every
nonzero state is cyclic) and `eq_bot_or_eq_top_of_isClosed_of_forall_continuousSpinL2Representation_mem`
(topological irreducibility, stated with `IsClosed` and invariance: Mathlib's
`Representation.IsIrreducible` is algebraic and fails on infinite-dimensional Hilbert spaces).
`ContinuousSpinL2Rep.lean` section B gained `inner_continuousSpinL2Representation_nullRotation`
(overlap with a null-rotated state as an integral of the phase times `inner ℂ (g u) (f u)`;
reviewers placed it beside the definition). No Fourier series were needed. New ForMathlib: `Analysis/Fourier/Circle.lean`
(`Circle.exists_exp_ne_exp`: the phases separate points; `Circle.ae_eq_zero_of_forall_integral_exp_mul_eq_zero`:
Stone–Weierstrass on the span of the phases, a `StarSubalgebra` built like Mathlib's
`fourierSubalgebra` but via `StarAlgebra.adjoin` and `StarAlgebra.adjoin_toSubalgebra`, since
reviewers reject `change`; ForMathlib docs say "characters", not "plane waves"),
`MeasureTheory/Function/AEEqOfIntegral.lean`
(`Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero`: zero integrals against all
`X →ᵇ ℝ≥0` give `f =ᵐ 0`, on any `HasOuterApproxClosed` space; via `IsClosed.apprSeq` and
Mathlib's `ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero`; reuse it for other
uniqueness-by-test-functions arguments) and `MeasureTheory/Group/Prod.lean`
(`lintegral_measure_preimage_mul_right_inter`, `measure_eq_zero_or_measure_eq_zero_of_forall_measure_preimage_mul_right_inter`:
Tonelli plus left invariance). Tips: Lp representatives are `StronglyMeasurable`
(`Lp.stronglyMeasurable`), so `{u | f u ≠ 0}` is measurable; every rotation of the circle is the
square of an axial-rotation phase via `Circle.exp_surjective` and `Circle.exp (-(θ / 2))`;
`RCLike.inner_apply` turns `inner ℂ a b` into `conj a * b`.

`MasslessMomentum/HelicityMode.lean`: `helicityMode c ν hE n k` embeds the helicity representation
of label `n - 2 * k` as the Fourier mode `a * u ^ k` at radius zero. Distinct modes are orthogonal;
the ranges are closed proper invariant lines. `ContinuousSpinIrrep.lean` section D:
`forall_eq_bot_or_eq_top_of_continuousSpinL2Representation_iff` (finite nonzero invariant measure:
topological irreducibility iff nonzero radius).

`HelicityMode.lean` section C proves completeness via ForMathlib `Analysis/Fourier/Circle.lean`
(`ae_eq_zero_of_forall_integral_zpow_mul_eq_zero` for any measure). `HelicityBasis.lean` bundles
the normalized modes as a Hilbert basis, with Fourier coefficients, reconstruction, Parseval,
the diagonal action and multiplicity one at zero radius.

`Poincare/InducedHelicityMode.lean`: normalized helicity embeddings on the light cone intertwine
the full action at zero radius. Their closed proper invariant ranges are mutually orthogonal
and together span a dense subspace (test against the internal Fourier coefficient via `innerSL`).

`Poincare/InducedHelicityDecomposition.lean`: unitary equivalence to the Hilbert sum via
`isHilbertSum_inducedHelicityMode`, a.e. Fourier coefficients, norm reconstruction, Parseval
and diagonal Poincaré action at zero radius.

`inducedHelicityDecomposition_symm_single` identifies single-mode reconstruction with the
helicity-sector embedding `inducedHelicityMode`.

`ISL2C.lean` section F: product topology, locally compact second-countable Hausdorff group,
continuous spacetime action. Momentum action and translation phase are jointly continuous.
`InducedUnitaryRepresentation.lean` proves strong and joint continuity on the cover itself;
`InducedUnitaryRepresentationEquiv.lean` transfers joint continuity to any measurable choice.
The six concrete families have `continuous_…_apply` lemmas. Second countability and local
compactness of `SL(n, R)` (and local compactness of matrices) are ForMathlib instances in
`Topology/Algebra/Group/Matrix.lean`; reviewers rejected proving them as local `have`s in
`ISL2C.lean`. Docs: name the transforming object ("an element of the Poincaré cover"), not "the
transformation"; reviewers reject "spinor coordinates" for the `SL(2, ℂ)` component.

Massive helicity operator: new `Poincare/HelicityOperator.lean`, `ISL2C.helicityOperator μ n`
(any orbit `q`, any measure; bounded, built with `LinearMap.mkContinuous` like
`fourMomentumResolvent`; multiplies by `toEuclideanCLM (∑ i, ((k (inr i) / ‖k.spatialPart‖ : ℝ) :
ℂ) • spinMatrix n i)`, zero at zero spatial momentum; no separate helicity-matrix definition, so the
file keeps one definition). Lemmas: `coeFn_…`, `coeFn_…_eq_sum_spinOperator`, `inner_…_left`,
`isSelfAdjoint_…` (matrix via `isSelfAdjoint_sum`, `Complex.coe_smul`, `IsSelfAdjoint.all`),
`helicityOperator_one_helicityOperator_one` (spin one-half: `H² = 1/4` on states vanishing at
zero spatial momentum), four-momentum domain and commutation, `coeFn_pauliLubanskiOperator_standardBoost_inl`
(`W⁰ f =ᵐ ‖k⃗‖ • H f` for `standardBoost`, any measure on the rest-momentum orbit; orbit points
are on the shell by `Set.ext_iff.1 (massShell_eq_orbit_restMomentum hm) _`),
`inducedUnitaryRepresentation_ofTranslation_helicityOperator` (any `L`, `D`) and
`inducedUnitaryRepresentationSpin_ofSL2C_helicityOperator` (`SU(2)` rotations commute, on `μₘ`).
Helpers: `LorentzGroup/Rotations.lean` `norm_spatialPart_rotation_smul` and
`rotation_smul_apply_inr_div_norm_spatialPart` (a rotation turns the direction of motion;
reviewers placed it there, not in the helicity file, since it never mentions helicity);
`RestMomentum/SpinRep.lean`
`spinRepresentation_toEuclideanCLM_sum_smul_spinMatrix_apply` (the spin along any real `u`
turns with the little group, `u ↦ R u`; reuse it); `SpinMatrix.lean` section F
`sum_smul_spinMatrix_one_mul_self` (`(u·S)² = (∑ u_i² / 4) • 1` for `n = 1`, via
`vectorMatrix_sq`). Cites Wikipedia Helicity (particle physics) `#Overview`
(`wikipedia_helicity_particle_physics`). Tips: `ContinuousLinearMap.sum_apply` does not exist,
use root `sum_apply`/`smul_apply`; `rw` with `massShell_eq_orbit_restMomentum` at `k.2` fails
(motive), use `Set.ext_iff`.

`MasslessMomentum/CircularBasis.lean`, `PhotonHelicityEquiv.lean`, `PhotonHelicityMap.lean`:
circular basis, equivalence from the product of labels -2 and 2, classification of definite
helicity by vanishing of the other amplitude, injective intertwiners and unique decomposition.

Done: `PolarizationSpace/Transport.lean` and `ComplexTransport.lean` transport real and complex classes and intertwine conjugate little groups. `PhotonHelicityEquiv.lean` section C carries the unique decomposition and definite helicity criterion along the orbit. The criterion now names the vanishing circular amplitude for each helicity. Choices of transport are compared (see the last Done paragraph).

Charge conjugation of spin states: new `Fermions/Dirac/MomentumSpaceSolutions/ChargeConjugationEquiv.lean`
(not under `LittleGroupRep/`: the root import line would pass 100 characters; the definition
itself only mentions `momentumSpaceSolutions`, like `SpinOneHalfEquiv.lean`),
`Fermion.Dirac.chargeConjugationEquiv c m p : momentumSpaceSolutions c m p ≃ₗ⋆[ℂ]
momentumSpaceSolutions c (-m) p` (antilinear, Mathlib's `≃ₗ⋆[ℂ]`; `coe_…_apply`, `coe_…_symm_apply`
are `rfl`), `chargeConjugationEquiv_littleGroupRep_apply` (intertwines the spin representations
for `m` and `-m`), `_littleGroupRepEquiv_apply`, `_littleGroupRepGamma5Equiv_apply` (`C γ⁵ = -γ⁵ C`,
both sides in `momentumSpaceSolutions c (-(-m)) p`), `gamma5_coe_chargeConjugationEquiv_of_gamma5_apply_eq`
(chirality `a` goes to `-star a`), at rest `coe_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply`
(`rfl`), `littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply`
(`γ⁵ C` is the spin flip `ξ ↦ metricRaw *ᵥ star ξ`), its `u`-form
`spinOneHalfEquiv_littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_apply`, `_single_zero`
(spin up ↦ minus spin down), `_single_one`, and the massless helicity reversal
`coe_littleGroupRep_chargeConjugationEquiv_of_gamma5_apply_eq` (chirality `s`, helicity `s / 2`,
goes to `helicityRepresentation c hE s`, helicity `-s / 2`; the statement has
`littleGroupRep c (-0) _`, since `-0 = 0` is not definitional for reals). Helpers:
`Weyl/Metric.lean` section B (now imports the ForMathlib `ConjTranspose.lean`)
`metricRaw_mulVec_star_metricRaw_mulVec_star` (flip twice is `-1`, Kramers),
`metricRaw_mulVec_star_single_zero` / `_one`; `RestMomentum/SpinOneHalfRep.lean` section B (now
imports frontier `Weyl/Metric.lean`) `spinOneHalfRepresentation_toLp_metricRaw_mulVec_star` (the
spin flip commutes with the little group, `m ≠ 0`, via Physlib's `metricRaw_comm_star`,
`inverse_coe` and `coe_inv_of_mem_specialUnitaryGroup`). Tips: `EuclideanSpace.single` has
`PiLp.ofLp_single`; `inv_zpow'` is ambiguous with `Matrix.inv_zpow'` under `open Matrix`; conjugating
`w ^ (-s)` for `w : Circle`: `map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
_root_.inv_zpow', neg_neg`. Key-results entries of the ~83-character names drop the
`Fermion.Dirac.` prefix and say so.

Done: `Commutator.lean` identifies the commutator subgroup as the null rotations and proves automatic scalar unitarity under continuity. `HelicityRep.lean` section E classifies continuous scalar actions without extra assumptions and continuous finite-dimensional irreducibles with trivial null rotations up to equivalence.

Done: finite-dimensional unitary actions have trivial null rotations, no continuity needed.
`Commutator.lean` section C: `representation_nullRotation_representation_axialRotation_inv_apply`
(`D (axialRotation w)⁻¹ x` has eigenvalues `z ↦ χ (w ^ 2 * z)`, any scalars),
`exists_pos_le_finrank_forall_pow_mul_eq` (distinct characters give orthogonal vectors, so by
`linearIndependent_of_ne_zero_of_inner_eq_zero` each `w` has a period `k ≤ finrank`),
`representation_nullRotation_apply_eq_self_of_forall_exists_eq_smul` (then
`χ (w ^ (2 N!) z) = χ z`; `w = Circle.exp (π / (2 N!))` gives `χ (-z) = χ z`, so `χ = 1`),
`representation_nullRotation_eq_one_of_norm_apply_eq` (the orthogonal complement of the fixed
vectors would contain a common eigenvector) and `finrank_eq_one_of_isIrreducible_of_norm_apply_eq`.
New ForMathlib: `LinearAlgebra/Eigenspace/Commute.lean`
`Module.End.exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute` (common eigenvector of any
commuting family in any invariant nonzero subspace, algebraically closed field) and
`RepresentationTheory/Eigenvector.lean` `Representation.exists_monoidHom_circle_forall_apply_eq_smul`
(eigenvalues of a common eigenvector of a norm-preserving representation form a hom to `Circle`),
and `Analysis/InnerProductSpace/LinearMap.lean` `LinearIsometry.norm_eq_one_of_apply_eq_smul`
and `LinearIsometry.inner_eq_zero_of_apply_eq_smul_of_ne` (distinct eigenvalues of one isometry:
orthogonal; pass `⟨D A, hD A⟩`; reviewers rejected a version for a whole representation, since
it uses one operator only); reviewers rejected repeating the eigenvalue `have` block, reuse these. For null rotations, feed
the hom lemma `D.comp n` with `n : Multiplicative ℂ →* H` built inline from `nullRotation_zero`,
`nullRotation_add`. `HelicityRep.lean` section F:
`existsUnique_nonempty_equiv_helicityRepresentation_of_isIrreducible_of_norm_apply_eq` (continuous
unitary finite-dimensional irreducibles: exactly one helicity) and
`exists_ne_zero_forall_representation_apply_eq_helicityRepresentation_smul` (a state of definite
helicity in every nonzero continuous finite-dimensional unitary representation; continuity of
the eigenvalue via `isClosedEmbedding_smul_left`, then `Circle.exists_eq_zpow_of_continuous`;
reviewers wanted `helicityRepresentation` in its statement, as it sits in that file). Tips:
`LinearIsometry.inner_map_map ⟨D A, hD A⟩` then `simp only [LinearIsometry.coe_mk] at h`; `rw`
with it directly fails.

Done: helicity content of every continuous finite-dimensional unitary representation.
ForMathlib `RepresentationTheory/Eigenvector.lean` section B (any `CommGroup`, norm-preserving,
finite-dimensional complex inner product space): `Representation.exists_orthonormal_span_eq_forall_exists_apply_eq_smul`
(every invariant subspace is spanned by an orthonormal set of common eigenvectors; induction on
`finrank` with `W' = (ℂ ∙ u)ᗮ ⊓ W`, glued by Mathlib's `sup_orthogonal_inf_of_hasOrthogonalProjection`)
and `Representation.exists_orthonormalBasis_forall_exists_apply_eq_smul` (indexed by
`Fin (finrank ℂ V)`, via `OrthonormalBasis.mk` and `reindex`). `HelicityRep.lean` section F:
`exists_forall_representation_apply_eq_helicityRepresentation_smul_of_axialRotation` (a nonzero
common eigenvector of the axial rotations has definite helicity; the old nonzero-state lemma now
uses it, reuse it); section G: `exists_orthonormalBasis_forall_representation_apply_eq_helicityRepresentation_smul`,
`repr_representation_apply_of_forall_apply_eq_helicityRepresentation_smul` (coordinates transform
diagonally), `exists_nonempty_equiv_directSum_helicityRepresentation` (Mathlib's
`Representation.directSum`; the linear equivalence is `b.toBasis.equivFun` then
`(DirectSum.linearEquivFunOnFintype …).symm`), `finrank_iInf_eigenspace_eq_card_of_forall_apply_eq_helicityRepresentation_smul`
(the space of helicity `-k / 2` is `⨅ A, eigenspace (D A) (helicityRepresentation c hE k A 1)`,
with a type ascription `: Submodule ℂ V`), `card_eq_card_of_…` (labels unique up to
permutation), `inner_eq_zero_of_forall_apply_eq_helicityRepresentation_smul` (different
helicities are orthogonal) and `isInternal_iInf_eigenspace_helicityRepresentation` (orthogonal
direct sum, via Mathlib's root `orthogonalFamily_iff_pairwise` and `OrthogonalFamily.isInternal_iff`).
Tips: `IsAlgClosed ℂ` needs `Mathlib.Analysis.Complex.Polynomial.Basic`; `Basis` lemmas are
`Module.Basis.coord_apply`, `Module.Basis.equivFun_apply`; `eq_of_forall_helicityRepresentation_apply_eq`
needs `(c := c)`. The cited `wikipedia_commuting_matrices` entry was already in
`docs/references.bib` (added with `Eigenspace/Commute.lean`); reviewers may not see it when a
change does not touch that file, so say so in the description. Docs: reviewers reject a bare
"a little-group element"; write "an element of the lifted massless little group". Next: possibly the same for massive spin (finite-dimensional unitary `SU(2)`
irreducibles are spin `j`; a decomposition of continuous finite-dimensional unitary
representations of the lifted massive little group into spin `j` pieces).

Done: MasslessMomentum/LinearBasis.lean bundles the real photon basis and computes transverse coordinates and rotation matrices. PolarizationIrrep.lean proves real irreducibility by a quarter turn. Real irreducibility now holds on both light cones away from zero.

Charge conjugation of Dirac fields: `ChargeConjugation.lean` section C
`chargeConjugation_gamma_apply` (`C γ^μ = -γ^μ C`), new section D `chargeConjugationInChiralCoordinates`
(C on chiral coordinates as a real `≃L[ℝ]`, its own inverse; `_apply` is `rfl`,
`chargeConjugation_chiralBasis_equivFun_symm`; reuse it for derivatives and integrals, an `≃L` so
`integral_comp_comm` needs no integrability). Section E: `chargeConjugation_planeWave_smul` and
`chargeConjugation_sum_planeWave_smul`. `MomentumSpaceSolutions/Basic.lean` section F
`momentumSpaceSolutions_neg` (`… c m (-p) = … c (-m) p`). `DiracOperator.lean` section G:
`diracOperator_chargeConjugation` (`D (C ∘ ψ) = C (D ψ)`, differentiable coordinates),
`diracOperator_chargeConjugation_eq_smul`. Section D: `diracOperator_planeWave_neg_smul_eq_iff`
(negative frequency),
`diracOperator_sum_planeWave_neg_smul_eq_smul`. `USpinor.lean` (now imports `DiracOperator.lean`)
section G `diracOperator_planeWave_smul_uSpinor`. `VSpinor.lean` section G:
`diracOperator_planeWave_neg_smul_vSpinor` (`e^{+ipx} v(p)` solves Dirac for mass `m`),
`chargeConjugation_planeWave_smul_uSpinor` / `_neg_smul_vSpinor`, and the Majorana plane wave
`e^{-ipx} u(ξ) + e^{+ipx} v(-ε ξ*)`: its own charge conjugate
(`chargeConjugation_planeWave_smul_uSpinor_add_planeWave_neg_smul_vSpinor`) and a Dirac solution
(`diracOperator_…`). Dirac `PlaneWaveIntegral.lean` (now imports `VSpinor.lean`) section G:
`chargeConjugation_planeWaveIntegral` (any `ψ`, any measure: plane waves of `-k`, amplitudes
`C (rep (L k) (ψ k))`), `diracOperator_chargeConjugation_planeWaveIntegral` (same hypotheses as
`diracOperator_planeWaveIntegral`), and the `ℂ²` form
`chargeConjugation_planeWaveIntegral_inducedRepresentationCongr_spinOneHalfEquiv_symm` (amplitudes
`vSpinor c hm k (-(ε *ᵥ star (ξ k)))`). Cites Wikipedia C-symmetry
`#Charge_conjugation_for_Dirac_fields`. Tips: `open A (x) B in` does not parse, use two
`open … in` lines; in a `∀ i : Fin 2` `have`, `Fin.forall_fin_two.2 ⟨_, by simpa … using _⟩`
(without the stated type the motive is a metavariable); for `deriv_clm_comp` with an `≃L`,
`let R : _ →L[ℝ] _ := …` and run `deriv_clm_comp _ R hψ` before unfolding `R`.

Documentation distinguishes momentum reversal from negative frequency and states the
integrability conditions for the conjugate field equation in words (amplitudes integrable, and
their norm times `‖k‖`; reviewers reject "first momentum moment" for this). Reviewers want the
antiparticle term of the Majorana plane wave called the charge conjugate of the particle wave
(the relative phase matters), and reversed-momentum superpositions described with amplitudes
solving the momentum-space equation at the original `k i` with mass parameter `-m`.

Done: time reversal on massive spin states. New `SL2C/HomogeneousPolynomialRepresentation/SpinFlip.lean`:
`Lorentz.SL2C.homogeneousPolynomialSpinFlip n` (antilinear `→ₗ⋆[ℂ]` on the homogeneous polynomials:
conjugate coefficients, substitute `X 0 ↦ -X 1`, `X 1 ↦ X 0`, i.e. `metricRaw *ᵥ star` on every
index; `coe_…_apply` is `rfl` with `eval₂Hom (C.comp (starRingEnd ℂ)) ![-X 1, X 0]`), on monomials
(`(-1) ^ (n - k)` times basis `k.rev`), commutes with `SU(2)` (`MvPolynomial.ringHom_ext` after
`generalize (f : MvPolynomial _ _) = p`, entries from `exists_cayleyKlein_eq_of_mem_specialUnitaryGroup`),
square `(-1) ^ n` (it equals the action of `-1`), on `spinStateBasis` and on its coordinates
(`repr (θ f) l = (-1) ^ l * star (repr f l.rev)`). New `RestMomentum/SpinFlip.lean`:
`Lorentz.Vector.spinFlip n : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ⋆[ℂ] …` (coordinates
`(-1) ^ l * star (v l.rev)`; Mathlib's antiunitary `LinearIsometryEquiv`), `ofLp_spinFlip_apply`
(`rfl`), `spinFlip_toLp_equivFun` (the polynomial one in coordinates), `inner_spinFlip_spinFlip`
(`inner (J v) (J w) = inner w v`), `spinRepresentation_spinFlip` (`m ≠ 0`, commutes with the little
group), `spinFlip_toEuclideanCLM_spinMatrix_apply` (`J S_i = -S_i J`, via the new
`SpinMatrix.lean` `spinMatrix_apply_rev_rev`: `S (rev l) (rev k) = -((-1) ^ (l + k) * star (S l k))`),
`spinFlip_single`, `spinFlip_spinFlip` (`(-1) ^ n`), Kramers `inner_spinFlip_eq_zero` and
`spinFlip_ne_smul_self` (odd `n`), and `ofLp_spinFlip_one_eq_metricRaw_mulVec_star` (via the new
`Weyl/Metric.lean` `metricRaw_mulVec`: `metricRaw *ᵥ v = ![v 1, -v 0]`; use it instead of
unfolding `metricRaw`). Cites Wikipedia Kramers' theorem `#Mathematical_statement_and_proof`
(`wikipedia_kramers_theorem`). Tips: reindex sums over `Fin (n + 1)` with
`Fintype.sum_equiv Fin.revPerm`; `Finsupp.finsetSum_apply` is deprecated (root `sum_apply`).
Docs: reviewers reject sign formulas such as `(-1) ^ (n - k)` in docstrings (and a mismatch with the
statement's `k.rev`); say "up to a sign" and leave `rfl` coordinate lemmas undocumented.
Next: comparing `spinFlip 2` with complex conjugation of the Cartesian spin-one polarizations
through `spinOneEquiv` (by hand: `spinFlip 2 (spinOneEquiv w) = -spinOneEquiv (star w)`, so time
reversal on Cartesian polarizations is `w ↦ -star w`).

Done: time reversal on the massive spin `j` one-particle space. New
`LorentzGroup/Restricted/MomentumReversal.lean`: `Lorentz.Vector.momentumReversal q`, a
`MeasurableEquiv` of the orbit of any `q : Vector 3` (`k ↦ parity • k`; in `d = 3` every orbit is
kept, `Orbit.lean` section B `parity_smul_mem_orbit`, via `mem_orbit_iff`), `coe_…_apply` (`rfl`),
`_symm` (`rfl`), involutive, keeps `timeComponent`, reverses `spatialPart`,
`minkowskiProduct_momentumReversal` (`⟪Rk, a⟫ₘ = ⟪k, parity • a⟫ₘ`). Helpers: `LorentzGroup/Basic.lean` section D
`parity_mul_parity`, `parity_smul_parity_smul`, `timeComponent_parity_smul`,
`spatialPart_parity_smul`, `minkowskiProduct_parity_smul_left` (the file now imports Physlib's
`Vector/MinkowskiProduct.lean` for `⟪·,·⟫ₘ`);
`MassiveOrbitEquiv.lean` section C `massiveOrbitEquiv_neg`; `MassiveOrbitMeasure.lean` section D
`measurePreserving_momentumReversal` (via `Measure.measurePreserving_neg` and
`setLIntegral_comp_preimage`). New `Poincare/TimeReversalSpin.lean`:
`ISL2C.timeReversalSpin c hm n : Lp … 2 μₘ ≃ₗᵢ⋆[ℂ] Lp … 2 μₘ` (`LinearEquiv.ofLinearMap` of
`compLpₗ` of the semilinear `spinFlip` CLM after `Lp.compMeasurePreservingₗ`; Mathlib's `compLp`
accepts `→SL[σ]`), `coeFn_…` (a.e. `spinFlip n (f (momentumReversal _ k))`, no Wigner correction
for `standardBoost`, as in Weinberg §2.6), the norm via `(timeReversalSpin c hm n).norm_map`, `inner_…_timeReversalSpin` (`= inner g f`,
via `L2.inner_def` and `MeasurePreserving.integral_comp'`), `Θ² = (-1) ^ n`, Kramers
(`inner_timeReversalSpin_eq_zero`, `timeReversalSpin_ne_smul_self`), translations
(`Θ U(a) = U(-(parity • a)) Θ`). The a.e. formula of the underlying composite is the ForMathlib
`ContinuousLinearMap.coeFn_compLpₗ_comp_compMeasurePreservingₗ`, and the two inverse identities
are one line each from `ContinuousLinearMap.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id` (any
measure-preserving `e`, `e'` with `e' (e a) = a`, any semilinear `L`, `L'` with `L (L' v) = v`),
in `Mathematics/ForMathlib/MeasureTheory/Function/LpSpace/Basic.lean` section C (reviewers
rejected these as lemmas in the physics file, before the definition; reuse them for
helicity-space time reversal). Tips: a `local notation "hRev"` for the measure-preserving proof needs parentheses for dot
notation (`(hRev).quasiMeasurePreserving.ae`); in the inverse proofs use `refine h1.trans ?_`
rather than `simp`/`rw` on the goal (simp exposes `.toFun` of `compMeasurePreserving`).

Done: time reversal with rotations, spin and four-momentum, and parity on the massive spin `j`
space. `LorentzGroup/Rotations.lean` (now imports frontier `LorentzGroup/Basic.lean`)
`rotation_mul_parity`, `rotation_smul_parity_smul`; `MomentumReversal.lean` (imports
`Rotations.lean`) `momentumReversal_smul_of_mem_rotations` (`Λ : restricted 3`, `Λ.1 ∈ Rotations 3`).
`TimeReversalSpin.lean` (now imports `SpinOperator.lean`, opens `MatrixGroups`):
`timeReversalSpin_inducedUnitaryRepresentationSpin_ofSL2C_of_mem` (SU(2) rotations commute; the
rotation of `R⁻¹` is `(littleGroupToRotations c hm.ne' ⟨R⁻¹, inv_mem hR⟩).2`),
`timeReversalSpin_spinOperator` (`Θ S_i = -S_i Θ`), `timeReversalSpin_mem_domain_fourMomentumOperator`
and `fourMomentumOperator_timeReversalSpin` (`P_{parity • a} Θ = Θ P_a`). New
`Poincare/ParitySpin.lean`: `ISL2C.paritySpin c hm n` (unitary `≃ₗᵢ[ℂ]`,
`LinearEquiv.ofInvolutive (Lp.compMeasurePreservingₗ ℂ _ hR)`, intrinsic parity `1`),
`coeFn_paritySpin`, `paritySpin_paritySpin`, translations (`U(parity • a)`), SU(2) rotations,
`paritySpin_spinOperator` (commutes), four-momentum (domain and `P_{parity • a}`),
`paritySpin_timeReversalSpin`. Tips: in an involution proof for `compMeasurePreservingₗ`, `rw` with
`Lp.coeFn_compMeasurePreserving` fails (the ₗ coercion differs syntactically); use
`Lp.ext ((Lp.coeFn_compMeasurePreserving _ hR).trans ?_)` and `exact hk.trans …`; the `SU(2)`
proofs pull back along `(measurePreserving_smul (SL2C.toRestrictedLorentzGroup R⁻¹) μₘ)`.

Done: parity and time reversal with boosts on the massive spin `j` space. New
`SL2C/ParityConjugation.lean`: `Lorentz.SL2C.parityConjugation : SL(2, ℂ) ≃* SL(2, ℂ)`
(`A ↦ (A⁻¹)ᴴ`, built with `SpecialLinearGroup.mk`; `coe_parityConjugation` is `rfl`), involutive
(`_parityConjugation`, `_symm` is `rfl`), fixes `SU(2)` (`_of_mem_specialUnitaryGroup`), inverts
Hermitian elements (`_of_isHermitian`), `toLorentzGroup_parityConjugation` (`= parity * Λ_A *
parity`, via `toHermitianMatrix (parity • v) = adj (toHermitianMatrix v)`,
`Matrix.adjugate_mul_distrib`, `adjugate_adjugate'`), `toLorentzGroup_parityConjugation_smul_parity_smul`
and on orbits `momentumReversal_toRestrictedLorentzGroup_parityConjugation_smul` (the file imports
`MomentumReversal.lean`). `MomentumAction.lean` `momentumAction_smul_parity_smul` (any translation
`b` in `⟨b, parityConjugation g.lorentz⟩`); `TranslationPhase.lean` `translationPhase_parity_smul`
(translation `parity • a`: same phase) and `translationPhase_neg_parity_smul` (`-(parity • a)`:
inverse phase); `StandardBoost.lean` section E `standardBoost_parity_smul_eq_parityConjugation`
and `wignerElement_standardBoost_parity_smul` (`p` on the shell; via `wignerElement_eq_iff` and
`parityConjugation W = W` for the `SU(2)` Wigner element). Shared orbit forms (reviewers rejected
repeating them as `have`s in the two main proofs; reuse them for the helicity and spin-one cases):
`MomentumAction.lean` `toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal` (and `_coe_`
vector form), `TranslationPhase.lean` `translationPhase_inv_lorentz_smul_momentumReversal` /
`translationPhase_neg_inv_lorentz_smul_momentumReversal`, `StandardBoost.lean`
`wignerElement_standardBoost_inv_lorentz_smul_momentumReversal`. `ParitySpin.lean`
`paritySpin_inducedUnitaryRepresentationSpin` (`P U(g) = U(⟨parity • a, parityConjugation A⟩) P`)
and `TimeReversalSpin.lean` `timeReversalSpin_inducedUnitaryRepresentationSpin`
(`⟨-(parity • a), parityConjugation A⟩`); the translation and rotation lemmas are now corollaries,
plus new `_ofSL2C_of_isHermitian` (pure boosts go to the opposite boost `B⁻¹`). Proof tips: the
`D ⟨W, proof⟩ (f k')` terms cannot be rewritten (the proof mentions the orbit point); close with
`congrArg₂ (· • ·) _ (congrArg₂ (fun A v => D A v) (Subtype.ext …) (congrArg f hk))`, with the
shared orbit lemmas above; `smul_zero` is ambiguous with `Vector.smul_zero` (write `_root_.`).

Done: parity on the spin-one space with intrinsic parity `-1` (vector bosons; Wikipedia Parity
(physics) `#Quantum_field_theory`). New `Poincare/ParitySpinOne.lean`: `ISL2C.paritySpinOne c hm`
(`LinearEquiv.ofInvolutive (-Lp.compMeasurePreservingₗ ℂ _ hR)`; technical `paritySpinOne_apply`
is `rfl`, `= -Lp.compMeasurePreserving _ hRev f`, note the argument order), `coeFn_…` (a.e.
`-f (momentumReversal _ k)`), involution, Poincaré law `paritySpinOne_inducedUnitaryRepresentationSpinOne`
(same reflected transformation as for spin `j`; proof as `paritySpin`, plus `map_neg`,
`_root_.smul_neg`, `congrArg Neg.neg`), translations, `SU(2)` rotations, pure boosts,
`paritySpinOne_spinOneOperator`, four-momentum domain and operator,
`inducedUnitaryRepresentationSpinOneEquiv_paritySpinOne` (through `spinOneEquiv` it is
`-paritySpin c hm 2`), and the
Proca field of states: complex `planeWaveIntegral_procaMomentumSpacePotential_paritySpinOne`
(`η μμ` times the old field at `parity • x`) and real `procaPlaneWaveIntegral_paritySpinOne`
(`parity •` the old real field at `parity • x`). Helpers: `LorentzGroup/Basic.lean`
`parity_smul_basis_inr`; scalar `PlaneWaveIntegral.lean` section I
`planeWaveIntegral_momentumReversal` (measure kept by momentum reversal: field at `parity • x`;
the file now imports `MomentumReversal.lean`; reuse it for scalar and Dirac parity of fields);
`ProcaMomentumSpacePotential/Basic.lean` (now imports `StandardBoost.lean`) section E
`procaMomentumSpacePotential_standardBoost_neg_momentumReversal` (pointwise) and
`planeWaveIntegral_procaMomentumSpacePotential_standardBoost_neg_momentumReversal`;
`ProcaPlaneWaveIntegral.lean` `procaPlaneWaveIntegral_standardBoost_neg_momentumReversal`.
Tip: `rw [planeWaveIntegral_momentumReversal ℏ ρ hρ]` needs its `ψ` given explicitly
(higher-order pattern); for `planeWaveIntegral_congr_ae` give `(φ := …)`.

Done: time reversal on the spin-one space. New `RestMomentum/SpinOneFlip.lean`:
`Lorentz.Vector.spinOneFlip` (antiunitary `≃ₗᵢ⋆[ℂ]` on `EuclideanSpace ℂ (Fin 3)`, `w ↦ -star w`:
the spatial part of a vector potential is T-odd; `ofLp_spinOneFlip_apply` is `rfl`),
`inner_spinOneFlip_spinOneFlip`, `spinOneFlip_spinOneFlip` (`= w`), `spinOneRepresentation_spinOneFlip`
(real rotation matrices), `spinOneFlip_toEuclideanCLM_spinOneMatrix_apply` (`J S_i = -S_i J`, by
`fin_cases` with the explicit `spinOneMatrix_zero/_one/_two`), `spinOneFlip_toLp_one_I_zero`
(`![1, I, 0] ↦ -![1, -I, 0]`) and `spinOneEquiv_spinOneFlip`
(`spinOneEquiv (spinOneFlip w) = spinFlip 2 (spinOneEquiv w)`, signs included). New
`Poincare/TimeReversalSpinOne.lean`: `ISL2C.timeReversalSpinOne c hm` (built exactly like
`timeReversalSpin`, with `spinOneFlip` as its own inverse), `coeFn_…`, `inner_…`, `Θ² = 1`, the
Poincaré law (same reflected transformation as for spin `j`), translations, `SU(2)` rotations, pure
boosts, `timeReversalSpinOne_spinOneOperator` (negates), four-momentum domain and operator,
`paritySpinOne_timeReversalSpinOne` (commute) and `inducedUnitaryRepresentationSpinOneEquiv_timeReversalSpinOne`
(through `spinOneEquiv` it is `timeReversalSpin c hm 2`, no sign). All proofs copy the spin `j` and
parity spin-one files.

Done: time reversal of fields. `PlaneWave.lean` `planeWave_apply_neg` (plane wave at `-x` is the
conjugate). Scalar `PlaneWaveIntegral.lean` section I `planeWaveIntegral_star_momentumReversal`
(`fun k => conj (ψ (momentumReversal q k))` gives `conj` of the field at `-(parity • x)`, any
measure kept by momentum reversal; via `integral_conj`; reuse it for every time-reversed field).
`StandardBoost.lean` section E `toLorentzGroup_standardBoost_parity_smul_smul_basis_inr`
(`Λ_{B(parity • p)} e_i = -(parity • Λ_{B p} e_i)`; the parity and time-reversal Proca pointwise
proofs now both use it; reuse it for any polarization carried by the standard boost).
`ProcaMomentumSpacePotential/Basic.lean` (now imports `RestMomentum/SpinOneFlip.lean`) section F
`procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal` (`η μμ * conj` of the
potential at the reversed momentum) and the field form (`η μμ * conj` of the field at
`-(parity • x)`); `ProcaPlaneWaveIntegral.lean`
`procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal` (real field: `parity •` the old
at `-(parity • x)`); `TimeReversalSpinOne.lean` section E (opens `Electromagnetism`) the complex and
real Proca fields of `timeReversalSpinOne f`. New `Poincare/TimeReversalSpinZero.lean`:
`ISL2C.timeReversalSpinZero c hm` (antiunitary on `Lp ℂ 2 μₘ`, built like `timeReversalSpin` with
Mathlib's `starₗᵢ ℂ`), `coeFn_…` (a.e. `conj (f (momentumReversal _ k))`; state the raw a.e. form
as a `have` with the CLM written out, then rewrite: the metavariables otherwise stay stuck),
`inner_…`, `Θ² = 1`, Poincaré law, translations, `SU(2)` rotations, pure boosts, four-momentum
domain and operator, and `planeWaveIntegral_timeReversalSpinZero` (the field of `Θ f` at `x` is
`conj` of the old at `-(parity • x)`). Cites Wikipedia T-symmetry `#Odd` for the odd vector
potential. Tip: for `star` vs `starRingEnd ℂ` goals add `Complex.star_def` to the `rw` list.

Done: parity on the scalar space and the spin-zero comparisons. New `Poincare/ParitySpinZero.lean`:
`ISL2C.paritySpinZero c hm` (unitary on `Lp ℂ 2 μₘ`, built exactly like `paritySpin`, intrinsic
parity `1`), `coeFn_…`, involution, the Poincaré law
`paritySpinZero_inducedUnitaryRepresentationSpinZero` (proof as `paritySpin`, with
`inducedRepresentation_trivial_apply`, no Wigner element), translations, `SU(2)` rotations, pure
boosts, four-momentum domain and operator, `paritySpinZero_timeReversalSpinZero` (commute),
`planeWaveIntegral_paritySpinZero` (field at `parity • x`) and
`inducedUnitaryRepresentationSpinZeroEquiv_paritySpinZero` (it is `paritySpin c hm 0`). New
`Poincare/InducedUnitaryRepresentationSpinZeroEquiv.lean`:
`ISL2C.inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm`, the named `Representation.Equiv` from
`inducedUnitaryRepresentationSpinZero` to `inducedUnitaryRepresentationSpin ℏ c hm 0`
(`inducedUnitaryRepresentationCongr` of `spinZeroEquiv`; reviewers rejected repeating the
nine-argument congr term as local notations, reuse this), `coeFn_…` (a.e. `spinZeroEquiv c m (f k)`),
intertwining, norm. `TimeReversalSpinZero.lean` (now imports `TimeReversalSpin.lean` and that file)
section E `inducedUnitaryRepresentationSpinZeroEquiv_timeReversalSpinZero` (it is
`timeReversalSpin c hm 0`), via the new `RestMomentum/SpinFlip.lean` section E
`spinFlip_zero_spinZeroEquiv` (the spin flip of `ℂ¹` is complex conjugation; `SpinFlip.lean` now
imports `SpinZeroEquiv.lean`).

Done: the named spin-one equivalence and the Proca field strength under parity and time reversal.
New `Poincare/InducedUnitaryRepresentationSpinOneEquiv.lean`:
`ISL2C.inducedUnitaryRepresentationSpinOneEquiv ℏ c hm` (the `Representation.Equiv` from
`inducedUnitaryRepresentationSpinOne` to `inducedUnitaryRepresentationSpin ℏ c hm 2`,
`inducedUnitaryRepresentationCongr` of `spinOneEquiv`), `coeFn_…`, intertwining, norm, inner
product. The `local notation "𝓔[" ℏ "]"` is gone from `ParitySpinOne.lean` and
`TimeReversalSpinOne.lean`; their comparisons are renamed
`inducedUnitaryRepresentationSpinOneEquiv_paritySpinOne` / `_timeReversalSpinOne` (reuse the
equivalence, never the nine-argument congr term). General helpers:
`SpaceTime/Derivatives.lean` section H `SpaceTime.deriv_comp_neg` (differentiable `f`);
`Kinematics/FieldStrength.lean` (now imports frontier `LorentzGroup/Basic.lean`) section E
`parity_smul_toFieldStrength_eval` (components of `parity • A.toFieldStrength x` are
`η μμ η νν` times the old: electric odd, magnetic even; by `TensorProduct.inductionOn` and
`Tensorial.smul_prod`), `toFieldStrength_comp_neg` (`⟨fun y => A (-y)⟩` has field strength
`-F(-x)`) and `toFieldStrength_parity_smul`. `ProcaPlaneWaveIntegral.lean` section D:
`toFieldStrength_procaPlaneWaveIntegral_standardBoost_neg_momentumReversal` (`parity • F(parity • x)`)
and `…_spinOneFlip_momentumReversal` (`-(parity • F(-(parity • x)))`), hypotheses on the old
potential only (integrable, first moment). `ParitySpinOne.lean` / `TimeReversalSpinOne.lean`
section E: `toFieldStrength_procaPlaneWaveIntegral_paritySpinOne` / `_timeReversalSpinOne`
(moments 1, 2 of `f`) and the component forms `toFieldStrength_eval_…` (parity: electric
reversed, magnetic kept; time reversal: electric kept, magnetic reversed). Tips: the 86-character
wave-function lemma names fit only after `open ElectromagneticPotential in` (placed before the
docstring); `Physlib`'s `differentiable_action` gives differentiability of `Λ • A`; for the
component of `-T` use `toScalar_eval_eval_eq_tensorProduct_repr, map_neg, _root_.neg_apply` and
rewrite back; `smul_neg` is ambiguous there (`Vector.smul_neg`).

Done: massive helicity and Pauli–Lubanski operator under parity and time reversal (standard
boosts, `μₘ`). `MomentumReversal.lean` `momentumReversal_apply_inr` (`-k^i`) and
`norm_spatialPart_momentumReversal`. `RestMomentum/SpinFlip.lean` section B
`spinFlip_toEuclideanCLM_sum_smul_spinMatrix_apply` (the spin flip reverses `∑ u i • S_i` for
real `u`; reuse it for any real combination of spin matrices, e.g. `pauliLubanskiMatrix_def`).
`PauliLubanskiMatrix.lean` (now imports `SpinFlip.lean`) section F
`pauliLubanskiMatrix_standardBoost_parity_smul` (every `k`, no shell hypothesis:
`M(parity • k) μ = (-η μμ) • M(k) μ`, pseudovector; via
`toLorentzGroup_standardBoost_parity_smul_smul_basis_inr`) and
`spinFlip_toEuclideanCLM_pauliLubanskiMatrix_standardBoost_parity_smul_apply`
(`J (M(parity • k) v) = η μμ • M(k) (J v)`). `TimeReversalSpin.lean` (now imports
`HelicityOperator.lean` instead of `SpinOperator.lean`) section E: `timeReversalSpin_helicityOperator`
(commute), `helicityOperator_timeReversalSpin_of_helicityOperator_eq_smul` (helicity `s` kept),
`timeReversalSpin_mem_domain_pauliLubanskiOperator`, `timeReversalSpin_pauliLubanskiOperator`
(`Θ (W^μ f) = η μμ • W^μ (Θ f)`). `ParitySpin.lean` section D: `paritySpin_helicityOperator`
(`P H = -H P`), `helicityOperator_paritySpin_of_helicityOperator_eq_smul` (`s ↦ -s`),
`paritySpin_mem_domain_pauliLubanskiOperator`, `paritySpin_pauliLubanskiOperator`
(`P (W^μ f) = (-η μμ) • W^μ (P f)`). Cites Wikipedia Parity (physics) `#Odd` (helicity odd),
T-symmetry `#Odd` and the new `wikipedia_pseudovector` (`#Details`). Tips: in these files
`neg_smul`, `smul_neg`, `neg_apply`, `sum_apply`, `smul_apply` need `_root_.`
(`ContinuousLinearMap.neg_apply` does not exist); the coefficient `((x : ℝ) : ℂ)` of
`pauliLubanskiMatrix_def` and of the helicity matrix matches the `(u i : ℂ)` of the spin-flip
lemma by `rw` directly.

Done: parity and time reversal of Dirac fields, and their link to the spin one-half states.
`GammaMatrices.lean` section D `gamma_gamma_inl_zero_apply` (`γ^μ γ⁰ u = η μμ • γ⁰ γ^μ u`; Physlib
already has `gamma5_mul_gamma`, so no γ⁵ version was added), section F `gammaInlZeroCoordCLE`
(`γ⁰` on chiral coordinates as a `≃L[ℂ]`, built like `gamma5CoordCLE`; `_apply`,
`gamma_inl_zero_chiralBasis_equivFun_symm`; an `≃L` so `integral_comp_comm` needs no
integrability). `DiracOperator.lean` section H: `diracOperator_gamma_inl_zero_parity_smul`
(`D (γ⁰ ψ(P y)) = γ⁰ (D ψ)(P x)`), `_eq_smul`, `diracOperator_gamma5` (anticommutes),
`diracOperator_comp_neg` (`D (ψ ∘ neg) = -(D ψ) ∘ neg`), and time reversal
`diracOperator_timeReversal` (field `timeReversal (ψ (-(P y)))`) and `_eq_smul`. New
`Fermions/Dirac/TimeReversal.lean`: `Fermion.Dirac.timeReversal : Dirac →ₗ⋆[ℂ] Dirac`
(`γ⁰ γ⁵ C`, i.e. `(gamma (Sum.inl 0) ∘ₗ gamma5).comp chargeConjugation`; technical
`timeReversal_apply` is `rfl`; reviewers rejected writing the composite out in every statement;
`timeReversal_mk_eq_gamma_gamma`: exactly `γ¹ γ³` of the componentwise conjugate, proved by
`toMatrix` injectivity with `gamma5_toMatrix`, `gamma_toMatrix` and `simp [Matrix.vecMul,
dotProduct]`), `timeReversal_timeReversal` (`= -u`) and `timeReversal_gammaMatrix_apply`
(`T v̸ = (P v)̸ T`). Differentiability of chiral components is kept by
`differentiable_chiralBasis_equivFun_chargeConjugation` (`ChargeConjugation.lean` section D) and
`differentiable_chiralBasis_equivFun_gamma5` (`GammaMatrices.lean`, beside `gamma5CoordCLE`);
reviewers rejected rebuilding these as local `have`s, reuse them. Reviewers also want no docstrings on the technical chiral-coordinate lemmas
(`gammaInlZeroCoordCLE_apply`, `gamma_inl_zero_chiralBasis_equivFun_symm`).
`USpinor.lean` section E `timeReversal_uSpinor_apply`
(`T u(p) ξ = u(P p) (ε ξ*)`; reviewers placed it beside `gamma_inl_zero_uSpinor_apply`, not in
`VSpinor.lean`, since its statement never mentions `vSpinor`; `USpinor.lean` sees
`chargeConjugation` through `DiracOperator.lean`). Dirac `PlaneWaveIntegral.lean` section H (measure kept by
`momentumReversal`, pointwise hypothesis on the spinor amplitudes, no integrability):
`planeWaveIntegral_eq_gamma_inl_zero_planeWaveIntegral_parity_smul` and
`planeWaveIntegral_eq_timeReversal_planeWaveIntegral`; reuse them for
any other parity/time-reversal field statement. `TimeReversalSpin.lean` (now imports the Dirac
`PlaneWaveIntegral.lean`, so `ParitySpin.lean` gets it too) section F
`planeWaveIntegral_timeReversalSpin_one` and `ParitySpin.lean` section E
`planeWaveIntegral_paritySpin_one` (field of `P f` at `x` is `γ⁰` of the old at `P • x`) and
`chargeConjugation_planeWaveIntegral_paritySpin_one` (the antiparticle field gets `-γ⁰`: opposite
intrinsic parity). Proof pattern: `planeWaveIntegral_congr_ae` with `(φ := …)` given explicitly,
then the section H helper with `hRev`, then
`rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply` by `simp only`. Tips:
`differentiable_neg` is for the scalar field, use `differentiable_id.neg`; `rw [map_neg, …]` on a
goal with several negations rewrites the outer one first, use `simp only [map_neg, neg_neg]`;
`Finset.sum_eq_single` inside `rw` got a stuck `AddCommMonoid ?m`, use
`refine (Fintype.sum_eq_single μ fun ν h => ?_).trans ?_`. Open sources: Wikipedia has no explicit
Dirac-field parity/time-reversal formula (checked Parity (physics), T-symmetry, Dirac equation);
cited Peskin–Schroeder §3.6 with Parity (physics) `#Quantum_field_theory` and T-symmetry
`#Formal_notation`.

Next (not done): the Dirac equation for the parity and time-reversed fields of `L²` states follows
from `diracOperator_gamma_inl_zero_parity_smul_eq_smul` / `diracOperator_timeReversal_eq_smul` applied to
the dense smooth states (not stated); parity and time reversal for the massless Dirac (helicity)
fields (parity exchanges the chiralities); time reversal for the helicity spaces (parity on
helicity wave functions and on their `L²` spaces is done, see `InducedUnitaryParity.lean` below);
parity and time reversal of
the light-front spin space and of the spin-one operators' helicity (no spin-one helicity operator
yet).

Done: the possible helicities of a massive particle. `SpinMatrix.lean` section I (now imports
frontier `SL2C/AxisAngleRotation.lean` and Mathlib's Lagrange, charpoly-eigenvalue and
`IsAlgClosed/Spectrum` files): for a unit `u : Fin 3 → ℝ`, `charpoly_sum_smul_spinMatrix`
(`∏ k, (X - C (n / 2 - k))`: conjugate to `spinMatrix n 2` by the `A` of
`exists_mul_rotationAxis_two_mul_inv_eq`, via `Matrix.charpoly_mul_comm` and
`toMatrix_homogeneousPolynomialRepresentation_inv_mul`), `aeval_sum_smul_spinMatrix_prod_eq_zero`
(Cayley–Hamilton), `spectrum_sum_smul_spinMatrix` (`Set.range fun k => n / 2 - k`) and
`aeval_sum_smul_spinMatrix_basis_ne_zero` (the Lagrange basis polynomial of each value at `u·S`
is nonzero, via `spectrum.subset_polynomial_aeval`). `Vector/Basic.lean` section B
`sum_apply_inr_div_norm_spatialPart_sq` (the direction of a nonzero spatial part is a unit
vector; `helicityOperator_one_helicityOperator_one` now uses it, reuse it). `HelicityOperator.lean`
section E (any orbit, any measure; hypothesis "nonzero spatial momentum" is
`∀ᵐ k, (k : Vector 3).spatialPart = 0 → f k = 0`): technical `coeFn_aeval_helicityOperator`
(a polynomial in `helicityOperator` acts pointwise by the polynomial in the matrix; induction
with `Polynomial.induction_on`; reuse it for any functional calculus), `aeval_helicityOperator_prod_apply_eq_zero`,
`exists_eq_of_helicityOperator_eq_smul` (eigenvalues are `n / 2 - l`; via
`Polynomial.modByMonic_add_div` with `X - C a`; Mathlib has no bundled `AlgHom` from continuous
to linear maps, but `{ ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }`
works with `Polynomial.aeval_algHom_apply`, and `aeval_helicityOperator_apply_of_helicityOperator_eq_smul`
now uses it with Mathlib's `Module.End.aeval_apply_of_mem_apply_eq_smul`, as reviewers asked
instead of an induction) and
`inner_eq_zero_of_helicityOperator_eq_smul`. New `Poincare/HelicityProjection.lean` (reviewers
wanted a named projection instead of the raw `aeval … (Lagrange.basis …)` in statements):
`ISL2C.helicityProjection μ n l` (`aeval (helicityOperator μ n) (Lagrange.basis univ (fun k =>
n / 2 - k) l)`, technical `helicityProjection_eq` is `rfl`), `coeFn_helicityProjection`,
`helicityProjection_ae_eq_zero_of_spatialPart_eq_zero`, `helicityOperator_helicityProjection_apply`
(eigenstates), `sum_helicityProjection` (`= 1`),
`sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul` (decomposition),
`inner_helicityProjection_helicityProjection_eq_zero`,
`exists_helicityProjection_indicatorConstLp_ne_zero` (reviewers wanted it split out) and
`exists_helicityProjection_ne_zero` (`[SigmaFinite μ]`, `μ {k⃗ ≠ 0} ≠ 0`: each value occurs).
Reviewers want every lemma in this file to mention `helicityProjection` in its statement (they
rejected an `∃ g, ∑ g = f ∧ …` decomposition and an `∃ f ≠ 0, H f = a f` lemma there, which only
mention `helicityOperator`); state such facts through the projection. Technical lemmas such as
`measurableSet_spatialPart_ne_zero` get no docstring. Helpers `Restricted/Basic.lean` `measurableSet_spatialPart_ne_zero` (section A) and
`indicatorConstLp_ae_eq_zero_of_spatialPart_eq_zero` (section D; reuse them for any helicity or
spin eigenstate). Cites Wikipedia Frobenius covariant `#Formal_definition`, Lagrange
polynomial `#Barycentric_form`, Cayley–Hamilton theorem. Tips: `Lagrange.eval_basis_self` needs
`(v := …)` given (higher-order pattern); in `rw` with `map_mul` on `aeval` give the factors
explicitly (otherwise `C a * X ^ m` is split too); `simp` with `map_sub` splits
`C (n / 2 - k)`, so rewrite with the product lemma before `simp only`. `SpinMatrix.lean`
section I `diag_spinMatrix_two` (the diagonal of `S_z` is `k ↦ n / 2 - k`) and
`injective_diag_spinMatrix_two` (the spin components along z are distinct; reviewers rejected
three inline proofs of it, and then a bare-arithmetic `Function.Injective fun k => n / 2 - k`;
pass `(diag_spinMatrix_two n ▸ injective_diag_spinMatrix_two n).injOn` to the `Lagrange`
lemmas). Reviewers read "the projection keeps states with nonzero spatial momentum" as `P f = f`;
write "sends such states to states with nonzero spatial momentum". Docs: reviewers want
every index in `n / 2 - k` / `n / 2 - l` glossed ("for `l = 0, 1, …, n`") in each docstring.

## Next steps

1. Tachyonic little group: the Lorentz side, the bundled isomorphism
   `tachyonicLittleGroupEquiv`, the lifted little group as `SL(2, ℝ)`
   (`tachyonicLiftedLittleGroupEquiv`) and the double cover `tachyonicLittleGroupCover`
   (surjective, kernel `±1`) and its explicit matrix with the images of rotations, x and z
   boosts and shears are done (see Done). Next: possibly the relation of these 3+1 images
   (`insertAxis`) to `LorentzGroup.boostAxis`; representations of
   `SL(2, ℝ)` pulled back to the lifted little group through `tachyonicLiftedLittleGroupEquiv`
   (start with the scalar tachyon, `D = Representation.trivial`, in `inducedRepresentation`);
   a standard transformation on the tachyonic orbit; the unitary representations of `SL(2, ℝ)`
   (principal series) need much more.
2. The invariant measures, the one-particle Hilbert space with its unitary induced
   representation, and its independence of the choice of standard transformations
   (`inducedUnitaryRepresentationEquiv`) are done (see Done). Next: (a) possibly the equivalence
   as a `LinearIsometryEquiv` (from `norm_inducedUnitaryRepresentationEquiv`). (b) Spin
   one-half on L² and its link to the Dirac plane-wave expansion for finitely supported
   functions (`spinOneHalfEquiv`, `inducedRepresentationCongr`) are done (see Done). The explicit
   `u(p) = rep (standardBoost p) (ξ, ξ)` as Peskin–Schroeder's `(√(p·σ) ξ, √(p·σ̄) ξ) / √(m c)`
   (`uSpinor`) and the antiparticle spinors `v(p)` (`vSpinor`, with `v̄ v`, `v†v`, `ū v = 0`) are
   done (see Done); possible additions: positive definiteness of the boost matrices (parity
   on `u`, `v`, `u†(p) v(p̃) = 0` and charge conjugation `chargeConjugation` relating `u` and `v`
   are done, see Done; so is charge conjugation as the antilinear `chargeConjugationEquiv`
   intertwining `littleGroupRep c m p` and `littleGroupRep c (-m) p`, and the spin flip on
   `spinOneHalfRepresentation`, see Done; so are charge conjugation of position-space Dirac
   fields, the negative-frequency plane waves `v(p) e^{+i p x}`, Majorana plane waves and the
   charge conjugate of the Dirac plane-wave integral, see Done; so is the antiunitary spin flip
   `Lorentz.Vector.spinFlip` on every `spinRepresentation c m n`, time reversal
   `timeReversalSpin` on the massive spin `j` one-particle space with rotations, spin and
   four-momentum, and parity `paritySpin` there, see Done), a general Dirac field with both
   frequencies (particle integral plus antiparticle integral, and its Majorana condition for
   `L²` pairs `(ξ, -ε ξ*)`), and `uSpinor` in the Dirac plane-wave integral of
   `inducedUnitaryRepresentationSpinOneHalf` states. The general `L²` version for isometric `e`,
   `inducedUnitaryRepresentationCongr`, is done (see Done); applying it to `spinOneHalfEquiv`
   still needs an inner-product structure on the Dirac solutions at rest (e.g. transported from
   `ℂ²` by `spinOneHalfEquiv`). (c) Strong continuity
   of the translations and the four-momentum as their generator (on the states with
   `⟪k, a⟫ₘ f` square integrable) are done (see Done). Strong continuity of the Lorentz part
   (and of the whole representation, in the coordinates `(a, A)`) is done for spin zero, any
   locally finite invariant measure, and for every spin with a.e.-continuous standard
   transformations: massive spin `j`, spin one, every helicity and continuous spin (see Done).
   The four-momentum operators `fourMomentumOperator` with their domains,
   symmetry, `P² = ⟪q, q⟫ₘ`, the translation generator and Poincaré covariance are done (see
   Done). Their dense domain and self-adjointness, linearity in `a`, commuting components and
   the spectrum condition (expectation values `≥ √⟪q, q⟫ₘ √⟪a, a⟫ₘ ‖f‖²` for future causal `q`,
   `a`), and the resolvent `fourMomentumResolvent` with `P_a - r` invertible (bounded inverse)
   for `r < √⟪q, q⟫ₘ √⟪a, a⟫ₘ` are done (see Done), and so are the resolvent at non-real `z`, the
   first resolvent identity, commuting resolvents, the adjoint `R(z)† = R(conj z)` and the
   Poincaré covariance of the resolvent (see Done), and so are the approximate eigenvalues (limits
   of values `⟪k, a⟫ₘ` for measures positive on open sets) and the real approximate
   eigenvalues of energy divided by the speed of light form the intervals
   `[√⟪q, q⟫ₘ, ∞)` (massive) and `[0, ∞)` (massless), see Done. The real approximate eigenvalues along every
   future timelike `a` (`[√⟪q, q⟫ₘ √⟪a, a⟫ₘ, ∞)` massive, `[0, ∞)` massless) and every spacelike
   `a` (all of `ℝ`, so every momentum component) are done (see Done). Future null `a`
   (`[0, ∞)` on both orbits) is done too (see Done). Past-directed `a` and `a = 0`, with the
   past-directed expectation-value bound and bounded inverse, are done too (see Done), so the
   real approximate eigenvalues are known along every four-vector on both orbits. Next for
   them: the essential
   range in general (any `μ`, not only open-positive measures, and complex `z`, so a
   characterisation "bounded below iff away from the essential range"), the
   joint spectral measure (e.g. via Mathlib's continuous functional calculus once available for
   unbounded operators; the commuting resolvents are done). The massive Pauli–Lubanski
   operators with `W·P = 0` and `W² = -(m c)² j (j + 1)` are done (see Done), and so are
   their dense domain, Poincaré covariance, and `W²`, `W·P`, `[P_a, W^μ] = 0` and covariance on
   the core of bounded four-momentum without domain hypotheses (see Done). The matrix-level
   canonical-spin formulas `W⁰ = k⃗·S⃗`, `W⃗ = m c S⃗ + k⃗ W⁰ / (k⁰ + m c)` for `standardBoost`
   are done, and so is the helicity operator `helicityOperator` with `W⁰ = ‖k⃗‖ H` a.e. (see
   Done), and so are helicity and `W^μ` under parity and time reversal, and the helicity values
   `n / 2 - l` with projections, decomposition and orthogonality (see Done). Next for
   helicity: the spectrum of `helicityOperator` for measures other than the massive orbit measure
   (there it is `{n / 2 - l}`, done, see Done; otherwise `0` is added when momenta with zero
   spatial part carry weight), its behaviour under boosts along the momentum, and light-front
   helicity. Next for `W`: a massless version
   (`W^μ = λ P^μ` on the helicity spaces) and `[W^μ, W^ν]`. The massive light-front boost
   `massiveLightFrontBoost` (Polyzou et al. eq. (64)) with its Wigner elements and regularity is
   done (see Done), and so are the light-front spin `j` one-particle space
   `inducedUnitaryRepresentationLightFrontSpin` (z boosts relabel, z rotations act as at rest)
   and its Melosh equivalence `inducedUnitaryRepresentationLightFrontSpinEquiv` with
   `inducedUnitaryRepresentationSpin` (see Done), and so are the explicit Melosh matrix and the
   light-front spin operators commuting with light-front boosts (see Done), and so are the Melosh
   rotation as `axisAngleRotation` about `p⃗ × ẑ` and the canonical spin operators in the
   light-front picture (pointwise a.e., see Done). Next for it: possibly the explicit Rodrigues
   matrix of the Melosh rotation in momentum components (`cos θ = ((p⁺ + m c)² - p_⊥²) / (2 p⁺
   (p⁰ + m c))`, `sin θ = 2 (p⁺ + m c) p_⊥ / (2 p⁺ (p⁰ + m c))`); the light-front spin operators
   as bounded operators on the canonical space (`e⁻¹ ∘ S_i ∘ e`, a multiplication operator by
   the momentum-dependent matrix); the light-front form of the spin one-half and spin-one
   realizations. Possible additions:
   the helicity action of rotations about the x and y axes (their Wigner elements depend on
   the momentum, unlike the z axis). Also irreducibility of the induced representation for
   irreducible `D`.
3. The Pauli–Lubanski vector at fixed momentum, its Lorentz covariance (pseudovector) and its
   square `pauliLubanskiSquare` (general `ρ`, defining representation) are done (see Done).
   The left-handed Weyl representation of `lorentzAlgebra` and its `W²` at rest and for massless
   momenta are done (see Done), and so is `W² = (3/4) ⟪p, p⟫ₘ • 1` at every `p` in the
   left-handed, dual right-handed and Dirac representations (see Done; so `W²` commutes with
   every `ρ(W^ν)` there trivially). The dual right-handed and the Dirac representations (with
   generators as gamma products and the commutator with `γ^ν`), and the textbook contraction
   forms `(1/4) X_{μν} γ^μ γ^ν = (1/8) X_{μν} [γ^μ, γ^ν]`, `(1/4) X_{μν} σ^μ σ̄^ν`,
   `(1/4) X_{μν} σ̄^μ σ^ν` for every `X`, are done (see Done). The exponentials of the Weyl
   rotation and boost generators (`rotationAxis`, `boostAxis`), and the spin lift
   `toLorentzGroup (exp ρ_L(X)) = exp X` for every `X`, and the Dirac exponentials
   `exp (toMatrix (ρ_D X)) = toMatrix (Dirac.rep (exp ρ_L X))`, are done (see Done); the massless Weyl spinors of definite helicity are done on the group side and on the
   Lie-algebra side (`W^μ = λ p^μ`, see Done), and the massless Dirac solutions with
   helicity = chirality / 2 on the group side and, for the reference momentum along z, on the
   Lie-algebra side (`I ρ_D(W^μ) u = (1/2) p^μ γ⁵ u`, now at every massless `p`, with the
   finite covariance `ρ(Λ X Λ⁻¹) = S(A) ρ(X) S(A)⁻¹` of all three spinor representations, see
   Done; the Weyl versions at every massless `p` are done too). Next: possibly `adjointAction` as a group hom into
   `lorentzAlgebra ≃ₗ⁅ℝ⁆ lorentzAlgebra`; possibly the two spaces of definite chirality
   as bundled subrepresentations with `Representation.Equiv`s to the helicity representations
   (the invariant-subspace classification, see Done, is stated without new definitions; the
   split of the whole space as `helicityEquiv` and of the massless Dirac expansion by
   chirality are done, see Done); the Weyl equation for the left-handed / right-handed field
   of one helicity (needs a position-space Weyl operator, none yet);
   the Casimir `P² = ⟪p, p⟫ₘ` on each orbit (`W²` commuting with the little algebra for every
   `ρ` is done, see Done); possibly the contracted form
   `⁅X, ∑ μ, (η u) μ • W^μ(p)⁆ = (same at X p) + (same with X u)`. The massless and massive exponentials are done (see Done);
   still open: the action of `W^μ` in the induced helicity representations, and the action of
   `rotationAxis` on the Dirac `littleGroupRep` (done on `ℂ²` for `spinOneHalfRepresentation`,
   see Done).
4. Wigner's classification: massive spin, massless helicity, continuous spin. The helicity
   representations `helicityRepresentation` and their classification (one-dimensional,
   continuous, unitary, trivial on null rotations) are done (see Done), and so is the classification
   of every continuous finite-dimensional unitary irreducible (null rotations are automatically
   trivial, see Done), and so is the decomposition of every continuous finite-dimensional
   unitary representation into orthogonal helicity spaces, with an orthonormal basis of
   helicity states, an equivalence to a direct sum of helicity representations and unique
   multiplicities (see Done). Possible addition: the
   massive analogue (irreducible continuous unitary `SU(2)` representations are
   spin `j`, a much bigger step). The spin `n / 2` representations of `SL(2, ℂ)` on homogeneous
   polynomials are defined, with their weights, the `2 π` sign, spin zero, the helicity line and
   the identification with `LeftHandedWeyl.rep` for `n = 1`, and the monomial basis of the
   `2 j + 1` states with its one-dimensional z weight spaces, and irreducibility under `SU(2)`
   and `SL(2, ℂ)` (see Done). The orthonormal basis
   `spinStateBasis` and the unitarity of `SU(2)` in it are done (see Done). The unitary,
   continuous, irreducible spin `j` representation `spinRepresentation` of the lifted massive
   little group on `EuclideanSpace ℂ (Fin (n + 1))` and its induced `L²` representation
   `inducedUnitaryRepresentationSpin` are done (see Done), and so is its `n = 0` comparison with
   `inducedUnitaryRepresentationSpinZero` (see Done). The vector realization of spin one,
   `spinOneRepresentation`, and its unitary equivalence `spinOneEquiv` with
   `spinRepresentation c m 2` are done (see Done), and so are the irreducibility of
   `spinOneRepresentation` and its induced `L²` action `inducedUnitaryRepresentationSpinOne`
   with its comparison to `inducedUnitaryRepresentationSpin` for `n = 2` (see Done), and its
   equivalence `polarizationEquiv` with the Proca polarizations at rest,
   `PolarizationSpace.complexLittleGroupRep (restMomentum c m)` (see Done). The Proca
   momentum-space potential `procaMomentumSpacePotential` with its Lorenz condition and exact
   covariance, and the field components as plane-wave integrals (four-vector covariance,
   Klein–Gordon, position-space Lorenz condition, injectivity on `massiveOrbitMeasure`) are done
   (see Done), and so are the finite moments of the potential (any measurable `L`), smooth Proca
   fields, their density in the one-particle space and the covariance of the field of `L²`
   states (see Done), and so is the Proca equation `∂_μ F^{μν} = -(m c / ℏ)² A^ν`, for the
   complex field and for its real part `ElectromagneticPotential.procaPlaneWaveIntegral` with
   Physlib's `toFieldStrength`, with the general equivalence Proca ⇔ Klein–Gordon + Lorenz
   (see Done). Next for massive spin one: (a) possibly the Proca field of every `L²` state as an
   `L²`/distributional limit, as for spin zero; (b) the converse, every
   smooth Proca solution of positive frequency as such an integral. The real Proca field of `L²`
   states (covariance, dense smooth Proca solutions, injectivity) is done, and so is its field
   strength (tensor covariance, Klein–Gordon, it determines the wave function and the state, no
   gauge freedom; see Done). Possible addition: the dense set of states whose field strengths
   are smooth Klein–Gordon solutions (needs moments up to 4 of the state). The Lie-algebra side `homogeneousPolynomialRepresentation` with
   `W² = j (j + 1) ⟪p, p⟫ₘ` at every four-momentum is done (see Done); still open there: that it
   is the derivative of the group representation (e.g. `exp` of it is the substitution by
   `exp ρ_L(Y)`), the right-handed analogue `(0, j)` (`a = I`). Its finite covariance under
   `D(A)` and the single massless helicity `-n / 2` are done (see Done). The spin matrices `spinMatrix` with their
   commutation relations, `S² = j (j + 1)`, ladder entries, the `n = 1` Pauli form, the z rotation
   as `exp(-I θ S_z)` (on `spinStateBasis` matrices and on `spinRepresentation`) and `W^i = m c S_i`
   at rest are done (see Done), and so are the covariance `M(A) S_i M(A)⁻¹ = ∑ R_{ji} S_j` for
   `A ∈ SU(2)`, the rotations about every axis as `exp(-I θ S_i)` and the spin operators as a
   vector operator for the little group (see Done), and so are the rotations about an arbitrary
   unit axis `u` as `exp(-I θ u·S)` (`axisAngleRotation`, see Done), and so are Rodrigues'
   matrix and formula for its Lorentz image, its action on `spinOneRepresentation` and on the
   spin-one and spin `j` one-particle spaces (see Done), and so are the spin-one matrices in the
   Cartesian basis `spinOneMatrix` with `spinOneRepresentation` of `axisAngleRotation` as
   `exp(-I θ u·S)` and their match with `spinMatrix 2` through `spinOneEquiv` (see Done). Next
   for them: possibly the spin expectation value of a polarization state in the `L²` space (the
   pointwise vector-operator law, the cross product and the expectation value
   `I (v ⨯₃ star v)` are done, see Done); possibly a direct proof of
   `inducedUnitaryRepresentationSpinOne_ofSL2C_spinOneOperator` from the pointwise law. The spin
   operators `spinOperator` on the one-particle space and the
   Cartesian spin-one operators `spinOneOperator` are done (see Done). Next for
   them: the orbital angular momentum as the generator of the trivially induced rotations (an
   unbounded operator, `t ↦ T(R_i(t))` is strongly continuous), so `J = L + S`; the boost
   generators; spin
   operators for the spin one-half `ℂ²` (`n = 1`, already `spinOperator μ 1`; possibly stated
   with `spinMatrix_eq_half_smul_pauliMatrix` as `σ_i / 2`); `spinOneOperator` with light-front
   spin (needs a light-front spin-one action). The continuous-spin
   representations, on all functions and on `L²(Circle)` with unitarity and the parity
   classification, are done (see Done), and so is their irreducibility on `L²` for `μ ≠ 0`
   (closed invariant subspaces, see Done). Norm reconstruction at zero radius is done (see Done). Inducing them
   (`inducedUnitaryRepresentationContinuousSpin`) is done (see Done); possible additions there:
   the action of transformations whose Wigner element contains a null rotation (e.g. boosts
   along x). The parity classification of the induced continuous-spin spaces is done (see
   Done); still open there: inequivalence for different radii `μ` (needs the null-rotation
   phases, so a Wigner element with a null rotation). The parity statement for the induced
   helicity and massive spin spaces is done (see Done); still open: that distinct helicities
   (or distinct massive spins of equal parity) give inequivalent spaces. The rotations move the
   momenta, so this needs more than the `2 π` rotation, e.g. a commutant argument with the
   translations (an equivalence commutes with multiplication by every plane-wave phase).
5. Concrete realisations: massive spin 0 is done for finite superpositions (plane-wave expansion,
   covariance, Klein–Gordon) and for integrable wave functions (`planeWaveIntegral`, see Done).
   The field determines an integrable wave function, for spin 0 and spin 1/2, on the massive and
   the massless shell (see Done). States of bounded energy (finite moments) are dense, and their
   fields are smooth Klein–Gordon solutions, for any measure with finite cut-offs and on the
   massive orbit and on the massless orbit (wave equation; see Done). Next for spin 0: the field
   of every L² state as an `L²`/distributional limit, and the converse (every positive-frequency
   Klein–Gordon solution is such an integral). The Dirac
   plane-wave integral (linearity, covariance, derivatives, Dirac equation) is done (see Done).
   Klein–Gordon for its chiral components is done too, and so are the `ℂ²` (`spinOneHalfEquiv`)
   and helicity versions and the covariance of the field of every `L²` state of
   `inducedUnitaryRepresentationSpinOneHalf` (see Done), and so are smooth Dirac solutions for
   `ℂ²` states of finite moments and their density in the massive spin one-half `L²` space (see
   Done), and so is the same density for the massless Dirac (helicity) states (see Done). Next
   for it: the massless density stated for the bundled helicity one-particle spaces with their
   unitary action (e.g. `Lp (WithLp 2 (ℂ × ℂ)) 2 μ₀`, which needs an inner-product spin space for
   `helicityEquiv`), and Klein–Gordon for the
   chiral components of these dense states (`dAlembertian_planeWaveIntegral` with moment 2). The photon plane-wave integral, its smoothness and Maxwell's equations are done
   (see Done), and so are its real-linearity, its field-strength formula and translations (see
   Done), and so is the Poincaré covariance of its field strength under
   `inducedRepresentation ℏ L (helicityRepresentation c hE (-2 s))` (see Done), and so is its
   injectivity with `masslessOrbitMeasure`, for the potential and for the field strength (see
   Done), and so are the field and field strength of `inducedUnitaryRepresentationHelicity`
   states (translations, covariance, injectivity; see Done). Next for it:
   `HasFiniteMoments` of transformed states for upper triangular Lorentz parts (z rotations and
   boosts) is done (see Done). Next: other transformations, whose `lightFrontBoost` Wigner element
   has a null-rotation part (e.g. rotations about x or y); the gauge term `b` there is
   `ψ p` times the null-rotation parameter contracted with the polarization, and needs a moment
   bound on that parameter along the orbit. The massive analogue of the real-field lemma is
   done (see Done).
   Photon polarizations: the polarization space, its little-group representation and the linear
   polarizations (null rotations trivial, axial rotations rotate them) and the complex
   polarizations with the circular polarizations carrying `helicityRepresentation (-2 s)` are
   done (see Done). The real linear basis and rotation formulas are also done. Maxwell
   plane waves (`harmonicWave`, field strength, gauge shifts, `IsExtrema`) are done (see Done).
   Finite superpositions and the converse of Maxwell for `harmonicWave` are done (see Done).
   Physlib's `harmonicWaveX` as a sum of `harmonicWave` and its Doppler shift are done (see
   Done). Next for Maxwell: rotations of `harmonicWaveX` (a rotation about the x axis mixes the
   transverse amplitudes; Physlib's `IsPlaneWave` for general `harmonicWave`); a
   complex-polarization version taking `ℂ ⊗[ℝ] PolarizationSpace k`, so `circularPolarization` gives circularly
   polarized waves. The photon plane-wave expansion `ElectromagneticPotential.planeWaveExpansion`
   (Maxwell, translations) and the Poincaré covariance of its field strength under
   `inducedRepresentation ℏ L (helicityRepresentation c hE (-2 s))` are done (see Done), and so is
   its real-linearity in `ψ` and its injectivity for `E > 0`, also at the level of the
   gauge-invariant field strength (see Done). Next: the potential-level statement (new expansion = transformed old one plus an
   explicit gauge transformation, a finite sum of Physlib `gaugeTransform`s via
   `harmonicWave_add_smul`). The general translation lemma for `toFieldStrength` of
   `x ↦ A (x - a)` is done (`toFieldStrength_comp_sub`, see Done).
   Poincaré invariance of `dAlembertian` is done (see Done). Spin 1/2: the gamma-matrix covariance is done.
   The momentum-space solutions and their little-group spin representation `littleGroupRep`
   (intertwining at rest, irreducibility, covariance) are done, and so are the conjugation
   `littleGroupConj`, the equivalence `littleGroupRepEquiv` of the spin representations at `p`
   and `toLorentzGroup A • p`, and irreducibility on the orbit of `restMomentum c m` (`m ≠ 0`;
   for `m > 0` the whole positive-energy shell; see Done), and so are the `γ⁵` equivalence
   `littleGroupRepGamma5Equiv` of the masses `m` and `-m` and irreducibility at every `p` with
   `⟪p, p⟫ₘ = (m c)²`, `m ≠ 0` (both energy branches, antiparticles included; see Done). Possible
   additions: `littleGroupRepGamma5Equiv` applied to `uSpinor` gives `-vSpinor` (a lemma in
   `VSpinor.lean`, which would then import `Gamma5Equiv.lean`); transporting the Weyl little-group representations with
   `littleGroupConj` in the same way. The position-space Dirac operator, the Dirac equation
   for plane waves and finite superpositions, and its Lorentz covariance are done (see Done).
   The Dirac plane-wave expansion over an orbit (Dirac equation, covariance under
   `inducedRepresentation` with `littleGroupRep`) is done (see Done), and so are the linearity
   of `diracOperator` and the Klein–Gordon equation for Dirac fields and for that expansion.
   Linearity and injectivity of the scalar and Dirac expansions are done (see Done). Possible
   addition: the expansions as bundled linear maps on finitely supported wave functions
   (`orbit →₀ V`). Next: the converse (every positive-energy Dirac solution is such an
   expansion) needs the integral version of step 2.


The invariant is `sum_squares_linearBasis_equivFun_littleGroupRep`. The positive quarter turn about z sends the transverse amplitudes to `(-y, x)`.

Done: PolarizationSpace/TransportEquiv and Irreducible transfer real and complex irreducibility along orbits. PolarizationSpace/IrreducibleOnShell proves the real versus complex contrast at nonzero null momentum and covers complex polarizations at all timelike momenta.

Done: PauliLubanskiOperator.lean moved to PauliLubanskiOperator/Basic.lean. `PauliLubanskiOperator/SelfAdjoint.lean` identifies the adjoint and proves self-adjointness (measurable `L`). `PauliLubanskiOperator/Core.lean` (reviewers wanted the core, a separate named property, in its own file): the cut-off commutes with each component, convergence as the cut-off is lifted, and states of bounded four-momentum form a graph core. Shared helper `Restricted/Basic.lean` `toLp_indicator_ae_eq_zero_of_lt_norm` (a cut-off state vanishes beyond the bound; reviewers rejected repeating it, reuse it). Tip: a CLM applied to an indicator is `(Set.indicator_smul_apply S M f k).symm` by defeq with `ContinuousLinearMap.applyModule` (reviewers reject unfolding `Set.indicator`).

Done: states of bounded Euclidean four-momentum are a common Poincaré-invariant core with the
Casimir identities on it. `Vector/MinkowskiProduct.lean` section E
`abs_minkowskiProduct_le_norm_mul_norm` (`|⟪u, v⟫ₘ| ≤ ‖u‖ ‖v‖`, any `d`; reuse it to turn a
Euclidean momentum bound into a bound on `⟪k, a⟫ₘ`). `FourMomentumOperator/Basic.lean` section A
`mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm`, `fourMomentumOperator_ae_eq_zero_of_lt_norm`.
`InducedUnitaryRepresentation.lean` `inducedUnitaryRepresentation_ae_eq_zero_of_lt_norm` (any
`L`, `D`; new bound `‖actionCLM Λ_g‖ * r`). New `FourMomentumOperator/Core.lean` (cut-off
commutes, convergence, core for every `P_a` with `[CompleteSpace E]`; only the core property).
`P² = ⟪q, q⟫ₘ` on bounded states (`sum_…_fourMomentumOperator_of_ae_eq_zero_of_lt_norm`) is in
`FourMomentumOperator/Basic.lean` section C, beside the general identity: reviewers rejected it in
`Core.lean`, since it never uses the core. Likewise `PauliLubanskiOperator/Basic.lean` (sections
reordered: B is now the dense domain, C symmetry/four-momentum/square, so the bounded-state
corollaries can sit beside their identities) has `pauliLubanskiOperator_mem_domain_fourMomentumOperator`,
`fourMomentumOperator_pauliLubanskiOperator_comm` and, each right after the identity it restates,
`W·P = 0`, `W²`, `[P_a, W^μ] = 0` (section C) and four-vector covariance (section D) on bounded
states, no domain hypotheses (one-line corollaries; the nested domain proofs are the
`_of_ae_eq_zero_of_lt_norm` lemmas; put any further bounded-state corollary beside its identity,
not in a `Core.lean`). Tips: in `FourMomentumOperator/Core.lean` write `(fourMomentumOperator (E := E) μ a).graph`
in set-builder statements, and `_root_.smul_zero` (the bare name is the Lorentz-vector one). The
95-character `W²` name fits only on its own line after `lemma`. Next: massless operators (the
Pauli–Lubanski operator on the helicity spaces, `W^μ = λ P^μ`, needs the Lie-algebra generators of
the induced representation or a definition through the little-group generators), and the
commutation relations `[W^μ, W^ν]` (the matrix form needs a Levi-Civita identity for `Λ`).

Done: comparison of choices of transport. `SL2C/Basic.lean` `exists_eq_mul_of_toLorentzGroup_smul_eq` (two lifts taking `p` to the same `p'` differ by a little-group element `B`, `A' = A * B`). `PolarizationSpace/Transport.lean` section C: `transport_eq_comp_littleGroupRep` (`transport h' = transport h ∘ littleGroupRep v B` given `A₂ = A₁ * B`; the `hB` form avoids a membership proof in statements), `transport_eq_comp_transport` (product of Lorentz transformations) and `transport_apply_of_eq_one` in section A, beside `transport_mul_apply`; and `baseChange_transport_eq_comp_complexLittleGroupRep` (reviewers rejected it in `ComplexTransport.lean`, since it never mentions `complexTransport`; use `(transport h).baseChange ℂ` for complex transport along any `h`, not `complexTransport`, whose codomain `toLorentzGroup A • k` is not the target momentum). Photon lemmas sit with the definitions they mention (reviewers rejected them in `PhotonHelicityEquiv.lean`, since they never mention `photonHelicityEquiv`): `LinearPolarization.lean` section C, two lifts to one momentum rotate the linear polarizations by the angle of `w²` (`transport_linearPolarization_zero/_one`); `CircularPolarization.lean` section D, they multiply `circularPolarization c E s` by `helicityPhase ^ (-2 s)` (`baseChange_transport_circularPolarization`) so the line of one helicity is well defined (`span_baseChange_transport_circularPolarization_eq`); `PhotonHelicityEquiv.lean` section D keeps only `baseChange_transport_photonHelicityEquiv` (action on the two helicity amplitudes). `PhotonHelicityEquiv.lean` imports `ComplexTransport`; the other polarization files get `Transport` through `LinearPolarization.lean`. New `Poincare/StandardCircularPolarization.lean`: `ISL2C.standardCircularPolarization L s hp` (circular polarization carried along `L p`), its value at the reference momentum, nonzero, change of `L` (`_eq_smul`, `span_…_eq`), and the Poincaré covariance `baseChange_transport_standardCircularPolarization` (phase = helicity phase of the Wigner element `^ (-2 s)`, i.e. `helicityRepresentation c hE (-2 s) W 1`). Tips: a `variable (B : … q₀)` block with a `local notation` in a later section did not bring `B` into lemma statements here: pass `B`, `hB`, `h`, `h'` as explicit binders; `rw [wignerElement]` fails outside `WignerElement.lean`, use `lorentz_eq_mul_wignerElement L g p`, then `rw [hgk] at`. Docs: reviewers reject "two lifts to the same momentum" and a bare "the reference momentum" in docstrings: write "two `SL(2, ℂ)` matrices that take the momentum of a photon moving along the z axis to the same momentum".
Done: covariant polarization wave functions, for every orbit `q` (massive, massless, any). New
`Poincare/PolarizationRepresentation.lean`: `ISL2C.polarizationRepresentation ℏ q :
Representation ℂ ISL2C ((k : orbit q) → ℂ ⊗[ℝ] PolarizationSpace ↑k)` (`g ψ` at `k` is
`translationPhase ℏ g k' • (transport _).baseChange ℂ (ψ k')`, `k' = toRestrictedLorentzGroup
g⁻¹.lorentz • k`, transport along `toLorentzGroup g.lorentz` with
`toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul g.lorentz k`, defeq since `lorentz_inv` is
`rfl`), `_apply` (`rfl`), `_apply_tmul_mk` (on `a ⊗ₜ mk ε`), `_apply_eq_zero_iff`,
`_ofTranslation_apply`, `_ofSL2C_apply`. New `Poincare/PolarizationRepresentationEquiv.lean`:
`ISL2C.polarizationRepresentationEquiv ℏ L : (inducedRepresentation ℏ L (complexLittleGroupRep
q)).Equiv (polarizationRepresentation ℏ q)` (`φ k ↦ (transport (L.toLorentzGroup_smul_eq k.2))
.baseChange ℂ (φ k)`), `_apply`, `_symm_apply` (`rfl`), `_inducedRepresentation` (intertwining).
`Transport.lean` section A gained `transport_transport_inv`, `baseChange_transport_apply_congr`
(the dependent-type tool: a field `ψ : (i : ι) → ℂ ⊗ PolarizationSpace (f i)` transported from
`i = j` along `Λ = Γ` agrees; reuse it whenever two orbit points are only propositionally equal,
e.g. `toRestrictedLorentzGroup (g * h)⁻¹.lorentz • k` and the nested form), `_of_eq_one`,
`baseChange_transport_baseChange_transport_inv`, `baseChange_transport_inv_baseChange_transport`.
`StandardCircularPolarization.lean` (now imports `PolarizationRepresentation.lean`) section D:
`polarizationRepresentation_apply_of_eq_smul_standardCircularPolarization` (explicit phase) and
`polarizationRepresentation_apply_mem_span_standardCircularPolarization` (helicity is kept).
Tips: when rewriting with `baseChange_transport_apply_congr`, give `(Λ := …)` (and `(Γ := …)`)
explicitly, otherwise `e := rfl` or the `h'` argument fixes the wrong transformation and `rw`
fails with a misleading "not type-correct" note; `toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul`
does not `rw` on `g⁻¹.lorentz` (syntactically not `g.lorentz⁻¹`): use it through `exact` or a local
`have hg (g) (k) : … := …`; a goal `t * a * h = t * h' * a` with defeq `h`, `h'` closes by
`exact congrArg (· • x) (mul_right_comm _ _ _)` (`rw`/`ring` fail on the Circle coercion).
Done: named equivalences from Wigner's induced photon and massive spin-one representations to
the covariant polarization wave functions. `PolarizationRepresentationEquiv.lean` section B
`inducedRepresentationEquiv_trans_polarizationRepresentationEquiv` (any orbit: changing `L` does
not change the covariant wave function; via `baseChange_transport_eq_comp_complexLittleGroupRep`).
`StandardCircularPolarization.lean` `linearIndependent_standardCircularPolarization` (`.map'` of
`linearIndependent_circularPolarization`, then `fin_cases i <;> rfl`). New
`Poincare/PhotonPolarizationRepresentationEquiv.lean`: `ISL2C.photonPolarizationRepresentationEquiv
ℏ L hE` (`(inducedRepresentationCongr ℏ L (photonHelicityEquiv c hE)).trans
(polarizationRepresentationEquiv ℏ L)`, from the induced product of the helicity representations
`-2`, `2`; `_eq_trans` is `rfl`, use it instead of unfolding), `_apply` (`(ψ k).1 • scp L 1 k.2 +
(ψ k).2 • scp L (-1) k.2`), `_symm_apply`, intertwining, `_apply_of_apply_eq_one` (at the
reference momentum), independence of `L`
(`inducedRepresentationEquiv_trans_photonPolarizationRepresentationEquiv`, one line from the
general `PolarizationRepresentationEquiv.lean` section B
`inducedRepresentationEquiv_trans_inducedRepresentationCongr_trans_polarizationRepresentationEquiv`,
any `e : D.Equiv (complexLittleGroupRep q)`; reviewers rejected the repeated `rw` chain; the
97-character name fits only at column 2 after `lemma`, and is not in key results, it passes 100
characters there; `PolarizationRepresentationEquiv.lean` now imports `InducedRepresentationCongr`) and the
definite-helicity iffs `_apply_mem_span_iff_snd_eq_zero` / `_fst_eq_zero`. New
`Poincare/SpinOnePolarizationRepresentationEquiv.lean`: `ISL2C.spinOnePolarizationRepresentationEquiv
ℏ L hm` (`(inducedRepresentationCongr ℏ L (polarizationEquiv c hm).symm).trans …`, any `L`, not only
`standardBoost`), `_apply` (`∑ i, ψ k i ⊗ₜ mk k (toLorentzGroup (L k) • basis (inr i)) _`, Lorenz
condition by the named `StandardLorentzTransformation.lean` section A
`minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero` (any `m`; that file now imports
`RestMomentum/Basic.lean`; reviewers rejected the inline proof repeated four times, reuse it; they
want `_eq_zero` in the name, so its key-results entry drops the `Lorentz.ISL2C.` prefix)),
`_symm_apply`, intertwining, at rest, independence of `L`, `_apply_of_apply_eq_single` (axis `j`)
and `_apply_of_apply_eq_toLp` (`![1, s I, 0]` ↦ boosted circular polarization). Tip:
`LinearIndependent.pair_iff` cannot be used with dot notation; write
`LinearIndependent.pair_iff.1 h`. For any further "independent of `L`" statement through
`inducedRepresentationCongr`, use the general section B lemma. Docs: say which helicity each
label goes with (label `-2 s` acts on the amplitude of helicity `s`).
Done: the momentum-space potentials represent the covariant wave functions. New
`Vector/PolarizationSpace/ComplexMk.lean` (any `d`): `PolarizationSpace.complexMk k v hv`, the
class in `ℂ ⊗[ℝ] PolarizationSpace k` of a complex polarization vector `v : Fin 1 ⊕ Fin d → ℂ`
with the Lorenz condition `hv : ∑ μ, ((η μμ * k μ : ℝ) : ℂ) * v μ = 0` (the same form as the
Proca and photon Lorenz lemmas), `1 ⊗ mk (re v) + I ⊗ mk (im v)`; `complexMk_eq` (`rfl`),
`_congr`, `complexMk_sum_mul_ofReal` (`∑ i, a i * ε i μ ↦ ∑ i, a i ⊗ₜ mk (ε i)`, the workhorse;
`_mul_ofReal` is a corollary), `_zero`, `_add`, `_smul` (complex), `_sub`,
`complexMk_eq_zero_iff` (`∃ a : ℂ, v = a k`), `complexMk_eq_complexMk_iff` (gauge),
`_eq_zero_iff_of_minkowskiProduct_self_ne_zero` (massive: `v = 0`), `exists_complexMk_eq`
(surjective), `baseChange_transport_complexMk`; helpers in frontier
`Vector/MinkowskiProduct.lean` section F (they only involve the Minkowski product)
`sum_minkowskiMatrix_mul_mul_ofReal` / `sum_minkowskiMatrix_mul_sum_mul_ofReal` (the Lorenz
contraction of `∑ i, a i * ε i μ` is `∑ i, a i * ⟪k, ε i⟫ₘ`; use them to produce `hv` proofs)
and `minkowskiProduct_re_eq_zero` / `_im_eq_zero` (real and imaginary parts of a vector with the
Lorenz condition are orthogonal to `k`; reviewers rejected them in `ComplexMk.lean` before the
definition, since they never mention `PolarizationSpace`). Docs: reviewers want "class" glossed in
every docstring as the gauge equivalence class (adding a multiple of `k` ignored), and a vector
carried by `L p` described as "carried by the standard Lorentz transformation", not "boosted".
`Basic.lean` gained `mk_sum_smul`. `StandardCircularPolarization.lean`
`standardCircularPolarization_eq_complexMk` (`= complexMk p (Λ e_x + s I Λ e_y)`).
`MomentumSpacePotential/Basic.lean` (now imports `PhotonPolarizationRepresentationEquiv.lean`)
section D `complexMk_momentumSpacePotential` (`= ψ k • standardCircularPolarization L s k.2`) and
`complexMk_momentumSpacePotential_add_momentumSpacePotential` (helicity `+1` and `-1` potentials
summed: `= photonPolarizationRepresentationEquiv ℏ L hE ψ k`). `ProcaMomentumSpacePotential/Basic.lean`
(now imports `SpinOnePolarizationRepresentationEquiv.lean`) section G
`complexMk_procaMomentumSpacePotential` (`= spinOnePolarizationRepresentationEquiv ℏ L hm ψ k`)
and `complexMk_procaMomentumSpacePotential_inducedRepresentation` (classes transform by
`polarizationRepresentation`). Tips: in `rw [mk_congr _ …]` the `_` unifies with the first `mk`
in the goal, often the wrong one; give `(ε := …)` (and `(ε' := …)`) explicitly; `TensorProduct.lid`
applied through `LinearMap.comp` needs `.toLinearMap`, better apply it pointwise in a `congrArg`
and `simpa [complexMk_eq]`; `TensorProduct.induction_on` is deprecated, use `inductionOn` (no zero
case); a complex linear combination after `match_scalars` closes with
`linear_combination -(a.im : ℂ) * Complex.I_sq`.
Done: the Minkowski product of polarization classes. New
`Vector/PolarizationSpace/MinkowskiForm.lean`: `PolarizationSpace.minkowskiForm k :
LinearMap.BilinForm ℝ (PolarizationSpace k)` (any `d`, any `k`: well defined without hypotheses,
since a gauge mode is orthogonal to every Lorenz-condition vector, the named
`Vector/MinkowskiProduct.lean` section B
`minkowskiProduct_eq_zero_of_mem_span_of_minkowskiProduct_eq_zero`; reviewers rejected proving it
twice inside the definition, and rejected it in `PolarizationSpace/Basic.lean`, since it never
mentions `PolarizationSpace`; built as
`(liftQ (liftQ (LinearMap.mk₂ …)).flip).flip`, so `minkowskiForm_mk` is `by rfl`; term `rfl` and
`@[simp]` with a term `rfl` fail, the module system does not unfold it at reducible transparency),
`minkowskiForm_comm`, `isSymm_minkowskiForm`, `minkowskiForm_transport` (Lorentz invariance),
`minkowskiForm_littleGroupRep` (isometries), and for `k ≠ 0`, `0 ≤ ⟪k, k⟫ₘ` (massive or massless):
`minkowskiForm_self_nonpos`, `_self_eq_zero_iff` (only `0`), `_self_neg`,
`eq_zero_of_forall_minkowskiForm_eq_zero`. So `-minkowskiForm` is positive definite. Vector helpers
in frontier `Vector/MinkowskiProduct.lean` section B: `timeComponent_ne_zero_of_minkowskiProduct_self_nonneg`,
`minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero` and
`minkowskiProduct_self_eq_zero_iff_of_minkowskiProduct_eq_zero` (via a private split
`⟪ε, ε⟫ₘ = -‖(ε - t k)⃗‖² - t² ⟪k, k⟫ₘ`, `t = ε⁰ / k⁰`, no Cauchy–Schwarz). Photon:
`LinearPolarization.lean` section D `minkowskiForm_linearPolarization` (`-δ_ij`) and
`minkowskiForm_transport_linearPolarization`; `LinearBasis.lean` section C
`minkowskiForm_eq_neg_sum_linearBasis_equivFun_mul` (minus the form is the dot product of the
amplitudes; the Lorenz condition at `masslessMomentum c E i` as `p⁰ = p^i` is the named
`MasslessMomentum/Basic.lean` `minkowskiProduct_masslessMomentum_eq_zero_iff` (`E ≠ 0`; reviewers
rejected repeating the `mul_eq_zero`/`sub_eq_zero` chain, reuse it)). Massive:
`RestMomentum/PolarizationEquiv.lean` section C
`inner_polarizationEquiv_one_tmul` (spin-one inner product of real polarizations at rest is
`-minkowskiForm`). Cites Wikipedia Gupta–Bleuler formalism `#Overview`
(`wikipedia_gupta_bleuler`).
Done: the Hermitian Minkowski product of complex polarizations. New
`Vector/PolarizationSpace/HermitianMinkowskiForm.lean`: `PolarizationSpace.hermitianMinkowskiForm k :
ℂ ⊗[ℝ] PolarizationSpace k →ₗ⋆[ℂ] ℂ ⊗[ℝ] PolarizationSpace k →ₗ[ℂ] ℂ` (any `d`, any `k`;
conjugate-linear in the first argument, Mathlib's inner-product convention; built with
`LinearMap.mk₂'ₛₗ` from `LinearMap.BilinForm.baseChange ℂ (minkowskiForm k)` (needs the import
`Mathlib.LinearAlgebra.BilinearForm.TensorProduct`; write the full name, dot notation picks
`LinearMap.baseChange`) applied to `Complex.conjAe.toLinearMap.rTensor _ x`; technical
`hermitianMinkowskiForm_apply` is `rfl`, use `hermitianMinkowskiForm_tmul` (`star a * b * B x y`)
instead), `star_hermitianMinkowskiForm` (Hermitian), `isSymm_hermitianMinkowskiForm` (Mathlib's
sesquilinear `IsSymm`), `hermitianMinkowskiForm_complexMk` (`∑ μ, η μμ * star (v μ) * w μ`),
invariance `hermitianMinkowskiForm_baseChange_transport`, `_complexLittleGroupRep`,
`_complexTransport`, and for `k ≠ 0`, `0 ≤ ⟪k, k⟫ₘ`: `hermitianMinkowskiForm_complexMk_self`
(`= ⟪re v, re v⟫ₘ + ⟪im v, im v⟫ₘ`, the workhorse for positivity: every `x` is a `complexMk` by
`exists_complexMk_eq`), `im_hermitianMinkowskiForm_self`, `re_…_self_nonpos`, `_self_eq_zero_iff`,
`re_…_self_neg`, `eq_zero_of_forall_hermitianMinkowskiForm_eq_zero`. Photon:
`CircularPolarization.lean` section E `hermitianMinkowskiForm_circularPolarization` (`-1 - s * s'`),
`_self` (`-2`), `_neg` (`0`); `StandardCircularPolarization.lean` end of section A, the same three
for `standardCircularPolarization` at every momentum. Massive: `RestMomentum/PolarizationEquiv.lean`
`inner_polarizationEquiv` (spin-one inner product of complex polarizations at rest is
`-hermitianMinkowskiForm`). `ComplexMk.lean` section C `complexLittleGroupRep_complexMk` (the
lifted little group acts on classes through the components). Tips: in the polarization files
`smul_add` is ambiguous with `Vector.smul_add`, write `_root_.smul_add`; prove statements on
`ℂ ⊗[ℝ] PolarizationSpace k` by `TensorProduct.inductionOn` on both arguments with
`hermitianMinkowskiForm_tmul`; `Int.units_mul_self` needs `← Int.cast_mul, ← Units.val_mul` first.
Docs: reviewers rejected lemma docstrings restating the formula (`∑ μ, minkowskiMatrix μ μ * star
(v μ) * w μ`, `-1 - s * s'`): say it in words ("the Minkowski product of their components, with the
first conjugated"; "`-2` when their helicities agree and zero when they are opposite").
Done: the Lorentz-invariant inner product of covariant polarization wave functions.
`PolarizationRepresentation.lean` (now imports `HermitianMinkowskiForm.lean` and
`Mathlib.MeasureTheory.Group.Integral`) section C: `hermitianMinkowskiForm_polarizationRepresentation_apply`
(pointwise: `g` preserves the product at corresponding momenta, the phase has modulus one) and
`integral_hermitianMinkowskiForm_polarizationRepresentation_apply` (any
`SMulInvariantMeasure`, no integrability needed, via Mathlib's `integral_smul_eq_self`).
`PolarizationRepresentationEquiv.lean` section C `hermitianMinkowskiForm_polarizationRepresentationEquiv_apply`
(the equivalence is pointwise isometric). `PhotonPolarizationRepresentationEquiv.lean` section D:
`hermitianMinkowskiForm_photonPolarizationRepresentationEquiv_apply`
(`-2 * (star a₁ * b₁ + star a₂ * b₂)`), `neg_re_…_apply_self` (`2 (‖a₁‖² + ‖a₂‖²)`) and, for
`Lp ℂ 2 μ` helicity wave functions (any measure), `integral_hermitianMinkowskiForm_…` (`-2` times
the sum of the `L²` inner products). `SpinOnePolarizationRepresentationEquiv.lean` section D: the
same three (`-inner ℂ (ψ k) (ψ' k)`, `‖ψ k‖²`, `-inner ℂ f f'`; via `inner_polarizationEquiv`).
`MomentumSpacePotential/Basic.lean` section D `complexMk_momentumSpacePotential_inducedRepresentation`
(classes of photon potentials transform by `polarizationRepresentation`: the gauge term drops out;
one `rw` with `polarizationRepresentation_apply_of_eq_smul_standardCircularPolarization`) and new
section E: `sum_minkowskiMatrix_mul_star_momentumSpacePotential_mul_momentumSpacePotential`
(`∑ μ, η μμ * star (Ã_ψ k μ) * Ã_φ k μ = -2 * (star (ψ k) * φ k)`, same helicity) and `_neg`
(opposite helicities: `0`). `ProcaMomentumSpacePotential/Basic.lean` section G
`sum_minkowskiMatrix_mul_star_procaMomentumSpacePotential_mul_procaMomentumSpacePotential`
(`m ≠ 0`: `-inner ℂ (ψ k) (φ k)`). Tips: `rw [map_smulₛₗ]` on `hermitianMinkowskiForm k (a • x)
(b • y)` rewrites the linear slot first and then fails; use `simp only [map_smulₛₗ,
LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]`; the pretty printer shows `star z` as
`(starRingEnd ℂ) z` but `rw [Complex.conj_mul']` does not match it, use `simp only
[Complex.star_def, Complex.conj_mul']`; for `star a * b` as a complex inner product,
`simp only [Complex.star_def, ← RCLike.inner_apply']`; `inner_polarizationEquiv` takes `hm` first
(`c` implicit).
Next: irreducibility of the covariant representations (needs irreducibility of induced
representations); a Hilbert space of covariant wave functions itself (the fibres
`ℂ ⊗[ℝ] PolarizationSpace k` vary with `k`, so `Lp` does not apply directly; e.g. an
`InnerProductSpace.Core` from `-hermitianMinkowskiForm` on a type synonym of each fibre, then
square-integrable sections, or the image of the induced `L²` space under
`polarizationRepresentationEquiv`, where the integral lemmas above give the norm); the Proca and
photon potentials' Minkowski products under Poincaré transformations in position space.

Done: the massive helicity projections are orthogonal projections. New ForMathlib
`LinearAlgebra/Lagrange.lean`: `Lagrange.map_basisDivisor`, `Lagrange.map_basis` (mapping the
coefficients of a Lagrange basis polynomial by a field hom gives the basis polynomial of the mapped
nodes; with `algebraMap ℝ ℂ` it shows real nodes give real coefficients). `HelicityOperator.lean`
section E: `aeval_helicityOperator_apply_of_helicityOperator_eq_smul` (a polynomial in `H` on an
eigenstate multiplies by `p.eval a`) and `aeval_helicityOperator_apply_of_forall_helicityOperator_apply`
(any linear map `T` commuting with `H` commutes with every polynomial in it; the measure of the
target may differ; reuse it for any symmetry commuting with helicity). `HelicityProjection.lean`:
section A `helicityProjection_apply_of_helicityOperator_eq_smul` (keeps eigenstates of its value),
`_of_ne` (kills the others), `helicityProjection_helicityProjection_apply_self` /
`_apply_of_ne` (idempotent, mutually annihilating, on states with nonzero spatial momentum),
`helicityProjection_apply_eq_self_iff`; section B `aeval_helicityOperator_apply_eq_sum`
(functional calculus) and `helicityOperator_apply_eq_sum_smul_helicityProjection` (spectral
decomposition); new section C `isSelfAdjoint_helicityProjection` (via `Lagrange.map_basis`,
`Polynomial.aeval_eq_sum_range`, `Polynomial.coeff_map` and `Complex.conj_ofReal`; there is no
`StarModule ℝ` on CLMs, so keep the complex polynomial and do not use `aeval_map_algebraMap`;
`isSelfAdjoint_sum` needs `(R := … →L[ℂ] …)` given), `sum_norm_sq_helicityProjection_apply`
(Parseval), `norm_helicityProjection_apply_le`; new section E
`helicityProjection_mem_domain_fourMomentumOperator`, `fourMomentumOperator_helicityProjection`,
`inducedUnitaryRepresentation_ofTranslation_helicityProjection` (any `L`, `D`) and
`inducedUnitaryRepresentationSpin_ofSL2C_helicityProjection` (`SU(2)`, `μₘ`). Cites Wikipedia
Projection (linear algebra) `#Orthogonal_projections` (`wikipedia_projection_linear_algebra`).
Tips: write `∑ l : Fin (n + 1), … ((n / 2 : ℂ) - l) …` (without the ascription `l` elaborates as
`ℂ`); `(h : IsSelfAdjoint T).isSymmetric f g` does not `rw` on `inner ℂ (T f) _` (coercion to a
linear map); state it as a `have` with the CLM form, proved by that term.

Done: parity and time reversal of the helicity projections, and the spectral decomposition on the
massive orbit. `MassiveOrbitMeasure.lean` section C: `ae_massiveOrbitMeasure_spatialPart_ne_zero`
(zero spatial momentum is a null set, via `ae_massiveOrbitMeasure_iff` and Mathlib's
`Measure.ae_ne`) and `ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero` (every function
satisfies the "nonzero spatial momentum" hypothesis of the helicity lemmas; pass it as `hf` for any
massive-orbit state). `HelicityProjection.lean` section B
`helicityProjection_apply_eq_of_forall_helicityOperator_eq_smul` (any additive `T : Lp μ →+ Lp ν`
sending helicity `n / 2 - l` to `n / 2 - σ l`, `σ` injective: `P_{σ l} (T f) = T (P_l f)` on states
with nonzero spatial momentum; no linearity needed, so it covers antilinear `Θ`; feed it
`AddMonoidHom.ofClass T`, then `simp only [AddMonoidHom.coe_ofClass]`). New section F (any future
timelike `q`, `massiveOrbitMeasure hm ht`, arguments `n hm ht`): `helicityOperator_mul_helicityProjection_massiveOrbitMeasure`,
`isStarProjection_helicityProjection_massiveOrbitMeasure` (Mathlib's `IsStarProjection`),
`mem_range_helicityProjection_massiveOrbitMeasure_iff` (range = helicity eigenspace),
`helicityProjection_mul_helicityProjection_massiveOrbitMeasure_of_ne` (`= 0` for `l ≠ l'`),
`helicityOperator_massiveOrbitMeasure_eq_sum_smul_helicityProjection`,
`helicityProjection_massiveOrbitMeasure_ne_zero`,
and `norm_helicityProjection_massiveOrbitMeasure` (`= 1`, Mathlib's
`IsStarProjection.norm_eq_one_iff`). New `Poincare/HelicitySpectrum.lean` (imports `HelicityProjection.lean`; reviewers rejected
the spectrum lemma in `HelicityProjection.lean`, since its statement never mentions the
projections: a named property of `helicityOperator` whose proof needs the projections gets its
own file): `spectrum_helicityOperator_massiveOrbitMeasure` (`= range (n / 2 - l)`; it uses
`HelicityOperator.lean`'s new `aeval_helicityOperator_massiveOrbitMeasure_prod_eq_zero`, placed
there by reviewers since it never mentions the projections; `⊆` by Mathlib's
`spectrum.subset_polynomial_aeval` with the characteristic polynomial and `spectrum.zero_eq`, `⊇`
from a nonzero projected state). `TimeReversalSpin.lean` (now imports `HelicityProjection.lean`)
section E `timeReversalSpin_helicityProjection` (`Θ P_l = P_l Θ`) and
`norm_helicityProjection_timeReversalSpin`; `ParitySpin.lean` section D
`paritySpin_helicityProjection` (`P P_l = P_{l.rev} P`, `Fin.rev_injective`) and
`norm_helicityProjection_paritySpin`. Tips: `zero_apply` and `ContinuousLinearMap.zero_apply` do not
resolve for CLMs here; close `… = 0 f` by `exact` (defeq); to use `IsUnit` of a CLM, `rintro ⟨u, hu⟩`
and apply `congrArg (fun T => T g) u.inv_mul`; `(l'.rev : ℕ) + l' = n` by `rw [Fin.val_rev]; omega`.
Next for helicity: the spectrum for other measures (with `0` added when zero spatial momentum
carries weight), helicity under boosts along the momentum, light-front helicity.

Done: parity on every induced representation (wave functions, no measure yet). New
`SL2C/ParityLittleGroupEquiv.lean`: `Lorentz.SL2C.parityLittleGroupEquiv J hJ`, the automorphism
`X ↦ parityConjugation (J * X * J⁻¹)` of the lifted little group of `q`, for any `J : SL(2, ℂ)` with
`hJ : toLorentzGroup J • q = parity • q` (`coe_…_apply`, `coe_…_symm_apply` are `rfl`). Helpers
in `SL2C/ParityConjugation.lean`: `parityConjugation_mem_comap_stabilizer` (little group of `p` to
that of `parity • p`) and `parityConjugation_mul_mem_comap_stabilizer` (`parityConjugation J * J`
fixes `q`). New `Poincare/ParityWignerElement.lean`: `ISL2C.parityWignerElement L J p =
parityConjugation (J * (L p)⁻¹) * L (parity • p)` (any function `L`),
`parityWignerElement_mem_comap_stabilizer` (`L` standard, `p` on the orbit),
`wignerElement_parity_smul` (the Wigner element of `g` at `parity • p` is
`N(g' p)⁻¹ * parityConjugation (J * W(g', p) * J⁻¹) * N(p)`, `g' = ⟨b, parityConjugation g.lorentz⟩`,
any `b`; pure algebra, no orbit hypothesis), the square
`parityConjugation_mul_mul_inv_mul_parityWignerElement_parity_smul` (`= parityConjugation J * J`).
New
`Poincare/InducedParity.lean`: `ISL2C.inducedParity L J hJ D` (linear map on `orbit q → V`,
`ψ k ↦ D ⟨N k, _⟩ (ψ (momentumReversal q k))`; `_apply` is `rfl`), `norm_inducedParity_apply`
(unitary `D`), `inducedParity_inducedParity` (twice: `D ⟨parityConjugation J * J, _⟩`; for `J` in
`SU(2)` this is `D ⟨J * J, _⟩`, e.g. `D (-1)` for the rotation by `π` about y),
`inducedParity_inducedRepresentation` (`P (U_D(g) ψ) = U_{D ∘ σ}(⟨parity • a, parityConjugation A⟩)
(P ψ)`) and the helicity case `inducedParity_inducedRepresentation_helicityRepresentation`
(label `n` to `-n`). `HelicityPhase.lean` section B `helicityPhase_parityLittleGroupEquiv`
(inverse phase, any reversing `J`: only `J.1 1 1 = 0` and `det J = 1` are used, read off with
`toLorentzGroup_smul_masslessMomentum_eq_iff`), `HelicityRep.lean` section H
`helicityRepresentation_comp_parityLittleGroupEquiv`. Proof tips: after
`congrArg₂ (fun A v => D A v) (Subtype.ext ?_) _`, `dsimp only` removes `↑⟨x, h⟩` before rewriting
orbit points (else motive errors); `Lorentz.Vector.toLorentzGroup_smul_masslessMomentum_eq_iff`
plus `parity_smul_apply` gives the entries of any reversing `J`; a reversing `J` exists by
`exists_toLorentzGroup_smul_masslessMomentum_eq` (`0 < E`).

Done: parity on the `L²` one-particle spaces (the massive case and the massless orbit measure
included). `SL2C/ParityConjugation.lean` `continuous_parityConjugation`;
`SL2C/ParityLittleGroupEquiv.lean` (now imports `RestMomentum/Basic.lean`)
`continuous_parityLittleGroupEquiv`, `continuous_comp_parityLittleGroupEquiv_apply` (the `hD` for
`D ∘ σ`; reviewers placed it there, not in the `L²` file) and section B
`parityLittleGroupEquiv_one_restMomentum`
(`m ≠ 0`, `J = 1`: the identity, via `parityConjugation_of_mem_specialUnitaryGroup`).
`StandardBoost.lean` (now imports `ParityWignerElement.lean`) section E
`parityWignerElement_standardBoost` (`= 1` with `J = 1`). `ParityWignerElement.lean` section C
`measurable_coe_parityWignerElement`, `aestronglyMeasurable_parityWignerElement`, via
`Lorentz.SL2C.aestronglyMeasurable_comap_stabilizer_of_measurable_coe` (now public, moved to
`SL2C/Basic.lean` section B beside the other lifted-little-group lemmas, which now imports frontier
`LorentzGroup/Restricted/Basic.lean` for the orbit's measurable space: reviewers rejected it in
`StandardLorentzTransformation.lean`, since its statement never mentions standard transformations;
reuse it for any little-group family with measurable matrices). `MasslessOrbitEquiv.lean` (now imports
`MomentumReversal.lean`) section B `masslessOrbitEquiv_neg`; `MasslessOrbitMeasure.lean` section D
`measurePreserving_momentumReversal_masslessOrbitMeasure` (the name carries the measure, since the
massive `measurePreserving_momentumReversal` is in the same namespace). `InducedParity.lean` (now
imports `StandardBoost.lean`, `ParityLittleGroupEquiv.lean`) section D
`inducedParity_standardBoost_apply` (`ψ (momentumReversal _ k)`) and
`inducedParity_standardBoost_inducedRepresentation` (keeps `D`); section E (any measure kept by
momentum reversal, hypothesis `hμ : MeasurePreserving (momentumReversal q) μ μ`)
`inducedParity_ae_eq`, `aestronglyMeasurable_inducedParity`, `memLp_inducedParity`,
`eLpNorm_inducedParity`. New `Poincare/InducedUnitaryParity.lean`:
`ISL2C.inducedUnitaryParity L hL hJ D hD hD' μ hμ : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ` (a
`LinearIsometry`, `toLp` of `inducedParity`), `coeFn_…`, `norm_…`, `inner_…`,
`coeFn_inducedUnitaryParity_inducedUnitaryParity` (twice: `D ⟨parityConjugation J * J, _⟩`),
`inducedUnitaryParity_inducedUnitaryRepresentation` (`P U_D(g) = U_{D ∘ σ}(g') P`, invariant `μ`)
and `inducedUnitaryParity_inducedUnitaryRepresentationHelicity` (`lightFrontBoost`, `μ₀`: helicity
label `n` to `-n`). Tips: after rewriting with the general intertwining lemma, replace `D ∘ σ` by
`simp only [helicityRepresentation_comp_parityLittleGroupEquiv]` (or, massive,
`[parityLittleGroupEquiv_one_restMomentum hm.ne']`) (simp rewrites `D` with its dependent
continuity proofs). Reviewers reject a closing `rfl` for `D.comp (MulEquiv.refl _).toMonoidHom = D`:
rewrite with `MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl, MonoidHom.comp_id`. They also
reject `rw [inducedUnitaryRepresentationHelicity]` outside its file: use the technical
`inducedUnitaryRepresentationHelicity_eq` (it as `inducedUnitaryRepresentation` with
`lightFrontBoost` and `μ₀`), and `rw [parityWignerElement]` outside `ParityWignerElement.lean`: use
the technical `parityWignerElement_eq`.
Done: parity twice, surjectivity and the named parity operators on the `L²` spaces.
`HelicityPhase.lean` section B `helicityPhase_parityConjugation_mul` (any reversing `J`: the
element `parityConjugation J * J` has helicity phase `-1`, since `J.1 1 1 = 0` and
`‖J.1 0 1‖ = 1` from `toLorentzGroup_smul_masslessMomentum_eq_iff`); `HelicityRep.lean` section H
`helicityRepresentation_parityConjugation_mul_apply` (`(-1) ^ n`). `MasslessMomentum/Basic.lean`
(now imports `SL2C/RotationAxis.lean`) section E
`toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum` (the standard reversing `J`), and the
entries of any reversing `J`: `apply_one_one_eq_zero_of_toLorentzGroup_smul_masslessMomentum_eq_parity_smul`
(`J.1 1 1 = 0`) and `norm_apply_zero_one_eq_one_of_…` (`‖J.1 0 1‖ = 1`); reviewers rejected
repeating these as `have`s, both helicity-phase parity proofs now use them.
`InducedUnitaryParity.lean` section C (second `section MasslessParityTwice`, any measurable `L`,
any reversing `J`, any `μ` kept by momentum reversal):
`inducedUnitaryParity_inducedUnitaryParity_helicityRepresentation` (labels `n` then `-n`:
`(-1) ^ n • f`) and `inducedUnitaryParity_helicityRepresentation_surjective`; new section D
(standard boosts, `J = 1`, any `D`, any `μ`): `coeFn_inducedUnitaryParity_standardBoost`
(`f (momentumReversal _ k)` a.e.), `_standardBoost_inducedUnitaryParity` (involution),
`_standardBoost_surjective`, `_standardBoost_inducedUnitaryRepresentation` (keeps `D`).
Comparisons (section F of each file; `ParitySpin.lean` now imports `InducedUnitaryParity.lean`):
`inducedUnitaryParity_standardBoost_spinRepresentation` (`= paritySpin c hm n`),
`inducedUnitaryParity_standardBoost_trivial` (`= paritySpinZero`; pass
`(Representation.trivial ℂ _ ℂ) continuous_snd (fun _ _ => rfl)` explicitly) and
`inducedUnitaryParity_standardBoost_spinOneRepresentation` (`= -paritySpinOne`, intrinsic parity).
New `Poincare/ParityHelicity.lean`: `ISL2C.parityHelicity c hE n` (`lightFrontBoost`,
`J = rotationAxis 1 π`, `μ₀`; technical `parityHelicity_eq` is `rfl`), `coeFn_parityHelicity`
(phase `helicityPhase(parityWignerElement …) ^ n` times the reversed wave function), norm, inner,
`parityHelicity_inducedUnitaryRepresentationHelicity` (label `n` to `-n`),
`parityHelicity_neg_parityHelicity` (`(-1) ^ n • f`), `_of_even` (`= f`, e.g. the photon) and
`parityHelicity_surjective`. Tip: in the helicity twice proof, `simp only
[helicityRepresentation_comp_parityLittleGroupEquiv] at h` rewrites the composite with its
dependent continuity proofs; for surjectivity apply the twice lemma at `-n` and `simp only
[neg_neg] at h`.
Done: the explicit parity phase of massless states and parity of the photon field.
New `Poincare/ParityWignerElementLightFrontBoost.lean` (imports `LightFrontBoost.lean` and
`ParityWignerElement.lean`; reviewers rejected it as a section of `LightFrontBoost.lean`, which would
then import the parity file; imported by `ParityHelicity.lean`)
`coe_parityWignerElement_lightFrontBoost` (`p` on the shell, `0 < p⁰ ± p_z`: the Wigner element of
parity with `J = rotationAxis 1 π` is `!![(p_x + p_y I) / ρ, 0; 2 E / (c ρ), (p_x - p_y I) / ρ]`,
`ρ = √(p_x² + p_y²)`; proof: `adjugate_fin_two_of`, `coe_rotationAxis_one`, then `generalize` the
three square roots with `s s' = c ρ / (2 E)` (a local `have` from the new
`MassShell/Basic.lean` section C `Lorentz.Vector.sqrt_mul_sqrt_of_mem_massShell_zero`:
`√(p⁰ + p_z) √(p⁰ - p_z) = √(p_x² + p_y²)`, i.e. `p⁺ p⁻ = p_⊥²`; reviewers placed it there, in
`Lorentz.Vector`, since it never mentions the light-front boost, and rejected the invented term
"light-front boost scale"), `field_simp`, one
`linear_combination` with `I_sq`), `helicityPhase_parityWignerElement_lightFrontBoost`
(`(k_x - k_y I) / ρ = exp(-I φ)`) and its a.e. form; `MasslessOrbitMeasure.lean` section D
`ae_masslessOrbitMeasure_sub_pos` (`0 < k⁰ - k^i` a.e., via momentum reversal);
`ParityHelicity.lean` `coeFn_parityHelicity_eq_zpow_mul` (explicit phase `exp(-I n φ)`).
`SL2C/RotationAxis.lean` `toLorentzGroup_rotationAxis_one_pi_smul_basis_inr_zero` / `_one`
(`-e_x`, `e_y`). `ParityWignerElement.lean` `toLorentzGroup_parity_smul_smul` (`Λ_{L(P p)} v =
P Λ_{L p} Λ_J⁻¹ P Λ_N v`, any `L`, `J`; reuse it to carry polarizations to the reversed momentum).
New `MomentumSpacePotential/Parity.lean` (reviewers rejected it as section F of `Basic.lean`, which
would then import `InducedParity.lean`: a named property gets its own file)
`exists_momentumSpacePotential_inducedParity_add_mul` (any `L`, `J = rotationAxis 1 π`, label
`-2 s`: the potential of helicity sign `-s` of the parity wave function plus `b k` is
`η μμ` times the old one at `momentumReversal _ k`; proof uses `exists_lorentzGroup_smul_…` with
`Λ = Λ_{L k} Λ_J⁻¹ P` and a single `linear_combination`) and
`mul_momentumSpacePotential_inducedParity_sub_mul` (field strength: `η μμ η νν` times the old at
the reversed momentum). Named cast lemmas (reviewers rejected them as repeated local `have`s,
reuse them): `LorentzGroup/Basic.lean` `ofReal_parity_smul_apply` (`(((P • v) μ : ℝ) : ℂ) =
η μμ * v μ`) and `MomentumReversal.lean` `ofReal_momentumReversal_apply`; `η μμ² = 1` in `ℂ` goes
into `linear_combination (norm := (push_cast; ring))` as `congrArg Complex.ofReal
(minkowskiMatrix.η_apply_mul_η_apply_diag μ)`. Docs: reviewers reject docstrings that read a
composite formula aloud operator by operator (as first written for
`toLorentzGroup_parity_smul_smul`), and a bare `J`: say "an `SL(2, ℂ)` matrix `J` used to bring the
reversed reference momentum back". Photon `Vacuum/PlaneWaveIntegral.lean` (now imports `ParityHelicity.lean` and `MomentumSpacePotential/Parity.lean`)
section I (inside `section MasslessOrbit`): `toFieldStrength_planeWaveIntegral_inducedParity` (any
measure kept by momentum reversal, finite moments of both wave functions: `F'(x) = P • F(P • x)`)
and `toFieldStrength_planeWaveIntegral_parityHelicity` (one-particle states, `μ₀`). Tip: give
`planeWaveIntegral_momentumReversal` its function through a `set G := …` (higher-order pattern).
Next: surjectivity of `inducedUnitaryParity` for a general `D` and `J` (the twice formula gives
`D ⟨parityConjugation J * J, _⟩` pointwise, whose inverse is not yet an `Lp` map; e.g. build it as
the inducedUnitaryParity of `D ∘ σ⁻¹`); parity of the photon potential itself (the gauge term
`b k` of `exists_momentumSpacePotential_inducedParity_add_mul` involves the null-rotation entry
`2 E / (c ρ)` of the parity Wigner element, unbounded near the z axis, so a potential-level
statement needs a moment bound on it); whether parity keeps finite moments (same issue); time
reversal the same way (antilinear, `D` conjugated).
