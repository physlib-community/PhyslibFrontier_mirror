# Scratchpad: room temperature and room pressure superconductor

## Done

- London theory, in `PhyslibFrontier/Electromagnetism/LondonSuperconductor/`, cited from Jackson
  §12.9 (pp. 603–604), which is already in `docs/references.bib`:
  - `Basic.lean`: the structure `LondonSuperconductor` (n, q, m) and the London parameter
    Λ = m/(nq²).
  - `PenetrationDepth.lean`: the penetration depth λ_L = √(Λ/μ₀).
  - `FirstLondonEquation.lean`, `SecondLondonEquation.lean`: the London equations as predicates on
    Physlib's `ElectromagneticPotential 3` and `LorentzCurrentDensity 3`.
  - `ZeroResistance.lean`: steady J ⇒ E = 0, from the first London equation.
  - London's argument (perfect conductor vs superconductor): in `FirstLondonEquation.lean`
    section B, `time_deriv_londonParameter_smul_curl_currentDensity_add_magneticField_eq_zero`
    (first London eq + Physlib's `ThreeDimension.faradayLaw` ⇒ ∂ₜ(Λ∇×J + B) = 0, via
    `time_deriv_curl_commute` and `curl_smul`) and
    `londonParameter_smul_curl_currentDensity_add_magneticField_eq` (so it is constant in time,
    via `is_const_of_fderiv_eq_zero` on `Time`); in `SecondLondonEquation.lean` section B,
    `secondLondonEquation_iff_of_firstLondonEquation` (given the first, the second holds at all
    times iff at one time t₀). No `IsExtrema` needed. Time-differentiability is split out into
    `ElectromagneticPotential.magneticField_differentiable_time`
    (`PhyslibFrontier/Electromagnetism/Kinematics/MagneticField.lean`),
    `LorentzCurrentDensity.curl_currentDensity_differentiable_time` (new file
    `PhyslibFrontier/Electromagnetism/Dynamics/CurrentDensity.lean`) and
    `londonParameter_smul_curl_currentDensity_add_magneticField_differentiable_time`; review asked
    for this instead of repeated `have`s. References: Lean cites Jackson §12.9 pp. 603–604 (p. 603:
    "rather than being a perfect conductor, a superconductor is perfectly diamagnetic") and §5.15
    pp. 208–212 (eq. 5.143 on p. 211). Checked the text of Jackson §12.9 and the ch. 12 problems:
    Jackson does NOT write out the curl argument ∂ₜ(Λ∇×J + B) = 0; the Lean files say so. Tinkham
    §1.2 does, and Basic.md cites it, but it can't be cited in Lean until it is in
    `docs/references.bib` (not allowed in the `question` task); once it is, add it with its
    `[ref: key]` to `FirstLondonEquation.lean` and `SecondLondonEquation.lean`.
  - `MeissnerEffect.lean`: for static E, ∇×∇×B = −(μ₀/Λ)B and ∇²B = B/λ_L² from
    `ThreeDimension.ampereLaw`, `gaussLawMagnetic` and `Space.curl_of_curl`, both pointwise
    (`..._apply_eq`, second London equation assumed only at that point) and everywhere; "a
    uniform B is zero"; and the half-space decay
    `magneticField_eq_exp_neg_div_penetrationDepth_smul_of_bounded`: London only on x₀ ≥ 0,
    B = b(x₀), bounded on x₀ ≥ 0 ⇒ B = e^{−x₀/λ_L} b(0) there. The 1D step is the general ODE
    lemma
    `Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded` in
    `PhyslibFrontier/Mathematics/ForMathlib/ODE/ExponentialSolutions.lean` (e^{±kx}(f' ∓ k f)
    are constant; boundedness kills the growing mode). A first version stated it in the physics
    file with `S.penetrationDepth`; review asked to move pure ODE math out.
- Field direction and screening current below a flat surface (same setting as the half-space
  decay), in `MeissnerEffect.lean` section E: `magneticField_component_zero_eq_zero` (B₀ = 0 at
  every x, no boundedness needed: at x₀ = 0 from the 0-component of ∇×∇×B, then everywhere from
  Gauss's law b₀′ = 0 via `Space.div_comp_eval` in
  `PhyslibFrontier/SpaceAndTime/Space/Derivatives/Div.lean`; earlier it was only for x₀ ≥ 0),
  `norm_currentDensity_eq_exp_neg_div_penetrationDepth_mul_of_bounded`
  (|J| = e^{−x₀/λ_L}/(μ₀λ_L) |b(0)|), and
  `currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded`
  (J = e^{−x₀/λ_L}/(μ₀λ_L) · (0, b₂(0), −b₁(0)) for x₀ ≥ 0, from static Ampère and the decay).
  Supporting API: `Space.curl_comp_eval_zero` (∇ × g(x₀) = (0, −g₂′, g₁′),
  `PhyslibFrontier/SpaceAndTime/Space/Derivatives/Curl.lean`) and
  `ElectromagneticPotential.contDiff_of_magneticField_eq_comp_eval` (the profile b of
  B = b(x₀) is as smooth as B). In the Lean file Jackson §12.9 is cited only for the field decay
  (not checked whether it states the current profile); Basic.md cites Tinkham ch. 1 §1.2 for the
  screening currents, which is not in `docs/references.bib`, so it can't be cited in Lean yet.
  Review asked that each docstring restate its setting (half-space, static E, B = b(x₀),
  bounded) rather than refer to another lemma's setting.
- Total screening current, `MeissnerEffect.lean` section F:
  `integral_currentDensity_Ioi_eq_of_bounded`: ∫_{Ioi 0} J(y + s ê₀) ds = μ₀⁻¹ (0, b₂(0), −b₁(0))
  for y on the surface, via `integral_smul_const` and Mathlib's `integral_exp_mul_Ioi`. Stated
  as a lemma, with no `sheetCurrent` definition (that would want its own file). Review asked
  that Basic.md cite a source for the comparison with the current-sheet boundary condition
  (Jackson §5.9 is now cited) and not call B₀ = 0 "the continuity of the normal component of B"
  (B is smooth here, there is no jump; it is now stated as an analogy).
- Supporting API added for the half-space step: `Space.deriv_comp_eval`,
  `Space.laplacianVec_apply`, `Space.laplacian_comp_eval`
  (`PhyslibFrontier/SpaceAndTime/Space/Derivatives/`), and
  `ElectromagneticPotential.magneticField_space_contDiff`
  (`PhyslibFrontier/Electromagnetism/Kinematics/MagneticField.lean`).
- Perfect conductor vs superconductor, explicit example: `firstLondonEquation_constantEB_zero`
  (`FirstLondonEquation.lean` section C; review asked it to sit by its definition), and in
  `SecondLondonEquation.lean` section C `not_secondLondonEquation_constantEB_zero` and
  `exists_firstLondonEquation_not_secondLondonEquation` (smooth V, J with `IsExtrema`, first
  London eq, not second). Built on Physlib's `constantEB` (Vacuum/Constant.lean, with
  `constantEB_isExtrema`) with E₀ = 0, J = 0; no new potential needed. Supporting API in new file
  `PhyslibFrontier/Electromagnetism/Vacuum/Constant.lean`: `constantEB_magneticField`
  (Bᵢ = −B₀(i+1, i+2)) and `constantEB_magneticField_ne_zero`.
- `Evidence/Basic.md` describes exactly this Lean. There is no `Challenge.lean`.
- Layout, following the Code handbook's `Organization.md`: each named property (zero resistance, the
  Meissner effect) and each important definition built on the structure (each London equation, the
  penetration depth) has its own file. `Basic.lean` is kept for the structure and the London
  parameter.
- Limitation of the half-space result: Physlib's `IsExtrema` needs smooth V and J on all space,
  so a sample in vacuum (J jumps to 0 at the surface, B'' jumps) is not covered; the region
  x₀ < 0 must carry some smooth current. Treating a sample in vacuum needs either Maxwell's
  equations on a region, or Physlib's distributional electromagnetism
  (`Physlib/Electromagnetism/Distributional/`).

## Reading of the goal

The goal asks for a material that can be made in a lab and is superconducting (zero DC resistance
and the Meissner effect) at about 293 K and 1 atm (≈ 0.1 MPa). An answer would be a composition, a
crystal structure and a synthesis route, with a reason to believe it superconducts there. No such
material is known.

## Why there is no `Challenge.lean`

A faithful statement, "some material that can be made in a lab superconducts at 293 K and 1 atm",
can't be written:

1. *A material*: Physlib has no model of nuclei and electrons with Coulomb interactions in the
   thermodynamic limit, and even basic properties of real materials (that the ground state is a
   crystal) are not theorems.
2. *Superconducting*: the microscopic definition is off-diagonal long-range order (ODLRO) [Yang
   1962]. It has never been proved for realistic interacting electrons, only in mean-field models
   such as the BCS functional [Hainzl et al. 2008], where pairing is built in.
3. *Can be made in a lab* is not a mathematical property, and many superconductors (the hydrides)
   are metastable, so a statement about the Gibbs state would miss them.

What can be written now is far weaker, e.g. "the BCS T_c formula exceeds 293 K for some
parameters" (trivial, free parameters) or the same for the McMillan formula (an empirical fit). A
challenge must not be weaker than the goal, so none was written. The goal itself can only be split
into precise sub-goals on PhyslibArena.

## Physics background (literature, not shown in Lean)

- BCS [Bardeen, Cooper, Schrieffer 1957; Tinkham ch. 3], constant N(0), cut-off ħω_D, weak
  coupling N(0)V ≪ 1: Δ(0) = ħω_D / sinh(1/(N(0)V)); k_B T_c ≈ 1.13 ħω_D e^{−1/(N(0)V)};
  2Δ(0)/(k_B T_c) = 2π/e^γ ≈ 3.53.
- Eliashberg theory has no upper bound on T_c as λ grows; McMillan and Allen–Dynes fit its T_c
  [Allen, Dynes 1975]. Proposed bound k_B T_c ≤ A_max ħω̄ for phonon pairing [Esterlis et al. 2018];
  rigorous 2D bounds from superfluid stiffness, k_B T_c ≤ E_F/8 for one parabolic band [Hazra,
  Verma, Randeria 2019]. None rules out room temperature.
- Hydrides [Ashcroft 1968, 2004]: H₃S at 203 K near 150 GPa [Drozdov et al. 2015], LaH₁₀ near
  250 K at about 170 GPa [Drozdov et al. 2019]; not stable at room pressure.
- Record at room pressure: about 133–135 K, HgBa₂Ca₂Cu₃O₈₊δ [Schilling et al. 1993]; no accepted
  theory of cuprate T_c.
- The 2020 (carbonaceous sulfur hydride) and 2023 (N-doped lutetium hydride) Nature claims of
  room-temperature superconductivity were retracted.

## Tried and didn't work

- Writing `Challenge.lean`: see above.
- Adding the BCS gap equation under the `goal` task: library files must cite
  `docs/references.bib`, which has no BCS references, and that task can't change it. London theory
  was done instead because Jackson covers it.

## Next steps

1. Sample in vacuum: the half-space with vacuum for x₀ < 0 (B uniform there, continuous at the
   surface), using Maxwell's equations on a region or distributional fields (see above). Note that
   in the smooth setting, assuming J = 0 for x₀ < 0 forces J(0) = 0 by continuity, hence b(0) = 0
   by the current profile: the smooth framework can only describe a vacuum outside with no field.
2. Add BCS 1957, Tinkham and Hainzl et al. 2008 to `docs/references.bib` in a task that may change
   it; then cite Tinkham §1.2 (with pages) in the London Lean files for the perfect-conductor
   argument.
3. Zero-temperature BCS gap equation, with a structure holding ħω_D, N(0) and V, e.g. in
   `PhyslibFrontier/CondensedMatter/BCS/` (Physlib has `CondensedMatter/`): for V > 0,
   1 = N(0)V ∫₀^{ħω_D} dξ / √(ξ² + Δ²) has exactly one solution Δ > 0, Δ = ħω_D / sinh(1/(N(0)V)).
   The integral is arsinh(ħω_D/Δ), so Mathlib's `Real.arsinh` and the fundamental theorem of
   calculus suffice.
4. Finite-temperature gap equation 1 = N(0)V ∫₀^{ħω_D} tanh(E/(2k_BT)) dξ / E, E = √(ξ² + Δ²):
   a solution Δ > 0 exists exactly below a unique T_c, and
   k_B T_c / (ħω_D e^{−1/(N(0)V)}) → 2e^γ/π at weak coupling.
5. Ginzburg–Landau theory, relating its λ to `LondonSuperconductor.penetrationDepth`, and its
   derivation from the BCS functional [Frank et al. 2012].
6. Small London-theory items still open: the London gauge relation J = −A/Λ (Jackson §12.9's
   route) implying both London equations when ∇φ = 0 (Physlib's `vectorPotential`,
   `electricField_eq`, `magneticField_eq`; check Jackson's wording before citing it for this);
   and the exponential half-space example (hand-checked in Basic.md) constructed in Lean, e.g.
   via `ElectromagneticPotential.ofStaticVectorPotential`.

None of these says which real material reaches 293 K.

## References

- J. Bardeen, L. N. Cooper, J. R. Schrieffer, Phys. Rev. 108, 1175 (1957).
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed., Dover (2004), ch. 1 and 3.
- C. N. Yang, Rev. Mod. Phys. 34, 694 (1962).
- C. Hainzl, E. Hamza, R. Seiringer, J. P. Solovej, Commun. Math. Phys. 281, 349 (2008),
  https://arxiv.org/abs/math-ph/0703086.
- R. L. Frank, C. Hainzl, R. Seiringer, J. P. Solovej, J. Amer. Math. Soc. 25, 667 (2012),
  https://arxiv.org/abs/1102.4001.
- P. B. Allen, R. C. Dynes, Phys. Rev. B 12, 905 (1975).
- I. Esterlis, S. A. Kivelson, D. J. Scalapino, npj Quantum Materials 3, 59 (2018),
  https://arxiv.org/abs/1806.00488.
- T. Hazra, N. Verma, M. Randeria, Phys. Rev. X 9, 031049 (2019),
  https://arxiv.org/abs/1811.12428.
- N. W. Ashcroft, Phys. Rev. Lett. 21, 1748 (1968); Phys. Rev. Lett. 92, 187002 (2004).
- A. P. Drozdov et al., Nature 525, 73 (2015), https://arxiv.org/abs/1506.08190; Nature 569, 528
  (2019), https://arxiv.org/abs/1812.01561.
- A. Schilling, M. Cantoni, J. D. Guo, H. R. Ott, Nature 363, 56 (1993).
