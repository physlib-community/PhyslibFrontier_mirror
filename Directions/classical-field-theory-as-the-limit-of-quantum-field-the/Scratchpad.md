# Classical limit of QFT and QM: scratchpad

## Approach

Treat Planck's constant `ℏ` as a real parameter: Weyl systems / CCR systems for the form `ℏ • ω`
(at `Constants.ℏ` the physical theory, `ℏ → 0` the classical limit). The phase space `V` is either a
particle's phase space (QM) or a space of test functions of a free field (QFT), so the Weyl-system
results serve both. Classical side: Physlib's `ClassicalMechanics.poissonBracket` (real-valued,
argument order `f p q`, momentum first).

## Done

- `QuantumMechanics/CCRSystem/DiracCorrespondence.lean`:
  exact commutator–Poisson bracket identities for linear particle and smeared scalar field
  observables at arbitrary `ℏ`, and in
  `Operators/SchrodingerRepresentationField.lean` for the particle Schrödinger operators on
  Schwartz functions with momentum scaled by `ℏ`
  (`schrodingerRepresentationFieldCLM_dirac_correspondence`).
  Both modules link to Dirac, chapter IV, §21, pp. 86–87.

- `WeylSystem/Basic.lean`: commutator `[W(x), W(y)] = -2i sin(ω(x,y)/2) W(x+y)`, group
  commutator `e^{-iω(x,y)}`, exact commutativity for the zero form (`ℏ = 0`), `norm_apply_le_one`,
  `norm_smul_apply_le` (`‖c • W(x)‖ ≤ ‖c‖`), and `inner_apply_apply_apply`
  (`⟨W(y) ψ, W(x) W(y) ψ⟩ = e^{iω(y,x)} ⟨ψ, W(x) ψ⟩`), and `apply_neg_apply` (`W(-y) W(y) ψ = ψ`).
- `PhyslibFrontier/QuantumMechanics/WeylSystem/HbarFamily/Basic.lean` (moved there from
  `WeylSystem/HbarFamily.lean` when the folder `HbarFamily/` was made): the structure
  `WeylSystem.HbarFamily ω A`, with one field `toWeylSystem : ∀ ℏ : ℝ, WeylSystem (ℏ • ω) A` and a
  `CoeFun` through it (so `W ℏ x` is the Weyl operator at `ℏ`), and for it in a C*-algebra:
  commutators `→ 0` and group commutators `→ 1` as `ℏ → 0`, and `dirac_correspondence`,
  `(iℏ)⁻¹(W ℏ x * W ℏ y - W ℏ y * W ℏ x) → -ω(x,y) W ℏ (x+y)`;
  `dirac_correspondence_poissonBracket` states it with Physlib's Poisson bracket for a particle.
  Later `ℏ`-limit results for Weyl systems should be stated for `HbarFamily` (a similar structure
  could be defined for `CCRSystem`). Docstrings there write the operators as `W ℏ x`, to match
  the Lean code.
- For `ℏ • ω` alternating, use Mathlib's `LinearMap.BilinForm.IsAlt.smul` (`hω.smul ℏ`).
- `PhyslibFrontier/ClassicalMechanics/HamiltonianMechanics/LinearObservable.lean`: the linear
  observable `⟪a, q⟫ + ⟪b, p⟫` and its Poisson bracket `⟪a, b'⟫ - ⟪b, a'⟫`.
- Classical states as limits, `WeylSystem/HbarFamily/DisplacedState.lean`: for a family on a
  Hilbert space, `W.displacedState ℏ ξ Ψ = W ℏ (ℏ⁻¹ • ξ) Ψ` (the displacement operator
  `e^{iA(ξ)/ℏ}`). Exact: `⟨W ℏ x⟩` in it is `e^{iω(ξ,x)} ⟨Ψ, W ℏ x Ψ⟩`. For `Ψ ℏ` quasi-free with
  covariance `|ℏ| • η` (all `ℏ ≠ 0`): `⟨W ℏ x⟩ → e^{iω(ξ,x)}` on `𝓝[≠] 0`, and the same for
  products `(List.ofFn fun i => W ℏ (x i)).prod` with limit `∏ i, e^{iω(ξ, x i)}`. Particle
  version: `ξ = (p, -q)` is the point with momentum `p` and position `q`, and
  `Space.symplecticForm n (p, -q) x = ClassicalMechanics.linearObservable x p q`. The classical
  value of `A_cl(x)` at a point `ξ` of an abstract phase space is `ω(ξ, x)`.
- A concrete family, `WeylSystem/HbarFamily/SchrodingerRepresentation.lean`:
  `HbarFamily.schrodingerRepresentation n`, with `W ℏ (q, p) = weylOperator (q, ℏ • p)`
  (`Q = r`, `P = -iℏ∂`), built with `WeylSystem.comp` along `(q, p) ↦ (q, ℏ p)`. Regular for every
  `ℏ`. For `ℏ ≠ 0` it has a quasi-free ground state with covariance
  `|ℏ| • Space.vacuumCovariance n` (`exists_isQuasiFree_schrodingerRepresentation`, from the vacuum
  of `W_S` in coordinates rescaled by `√|ℏ|`), and the displaced ground states have the classical
  limit (`tendsto_inner_displacedState_schrodingerRepresentation`).
- Scalar field at a fixed time (first field-theory step). Phase space: pairs `x = (f, g)` of real
  Schwartz functions on `Space d`, `f` smearing the field and `g` its canonical momentum.
  - `ClassicalFieldTheory/ScalarField/Basic.lean`: `ScalarField.symplecticForm d`,
    `∫ f g' - ∫ g f'`, antisymmetric and nondegenerate.
  - `ClassicalFieldTheory/ScalarField/SmearedField.lean`: `ScalarField.smearedField x π φ`,
    `∫ f φ + ∫ g π`, for `π` and `φ` in the real `L²(Space d)`. It is
    `ClassicalMechanics.linearObservable` on `L²`, so Physlib's Poisson bracket applies, and the
    bracket of two smeared fields is `symplecticForm d x y`.
  - `QFT/ScalarField/Basic.lean`: `QuantumScalarField d A`, an abbreviation for
    `HbarFamily (ScalarField.symplecticForm d) A`, with the equal-time commutation relations in
    Weyl form and Dirac's correspondence with the classical field Poisson bracket.
  - `QFT/ScalarField/CoherentState.lean`: `W.coherentState ℏ π φ Ω`, the displaced state for
    `ξ = (π, -φ)`, and its limit (also for products of Weyl operators), which is the classical field
    `φ` with momentum `π`.

- Field operators `(W ℏ).generator x` (not only Weyl operators) in displaced quasi-free states.
  - `WeylSystem/IsQuasiFree/Generator.lean`, section E: `Φ(x) W(y)Ψ = W(y)(Φ(x)Ψ + ω(y,x)Ψ)`,
    mean `ω(y,x)`, variance `η(x,x)/2`.
  - `WeylSystem/IsQuasiFree/WickRule.lean`, section C: Wick's rule in `W(y)Ψ`
    (`wick_rule_apply`; uncontracted fields give `ω(y, x_i)`).
  - `HbarFamily/DisplacedState.lean`, section E: mean `ω(ξ,x)` exactly, variance `|ℏ|η(x,x)/2`,
    Wick's rule as an exact expansion in `ℏ`, and
    `tendsto_inner_displacedState_prod_generator`: all correlation functions tend to
    `∏ ω(ξ, x_i)` (also for a particle, with `linearObservable`).
  - `QFT/ScalarField/CoherentState.lean`, section C: the same for the smeared field operators,
    mean `smearedField x π φ`.
  - Statements take `φ` with `(χ, φ)` in the graph of the product of the fields; it exists by
    `mem_domain_prod_generator_displacedState`. Mathlib's `LinearPMap.image_iff` turns such a graph
    membership into `φ = T ⟨χ, hχ⟩`.
- Dynamics of coherent states (first dynamics step).
  - `HbarFamily/DisplacedState.lean`: if a unitary `U` has `U (W ℏ x ψ) = W ℏ (S x) (U ψ)`
    (Schrödinger-picture evolution for the linear classical motion `S` of phase-space points `ξ`),
    then `U` maps the state displaced to `ξ` to `U Ψ` displaced to `S ξ` (`map_displacedState`),
    with its classical limit (`tendsto_inner_map_displacedState`). These work for fields too.
  - `ClassicalMechanics/AnisotropicHarmonicOscillator/PhaseSpaceFlow.lean`: `phaseSpaceFlow t` on
    points `ξ = (p, -q)`, a symplectic flow, equal to Physlib's trajectory on each axis.
  - `ClassicalMechanics/AnisotropicHarmonicOscillator/NormalCoordinates.lean`: `normalCoordinates`.
  - `ClassicalMechanics/AnisotropicHarmonicOscillator/NormalVacuumCovariance.lean`:
    `normalVacuumCovariance` (`Space.vacuumCovariance` of the normal coordinates, the ground state
    covariance in units of `ℏ`), which the flow preserves.
  - `HbarFamily/SchrodingerRepresentation.lean`: irreducibility for `ℏ ≠ 0` and squeezed vacua.
  - `QuantumMechanics/HarmonicOscillator/QuantumEvolution.lean`:
    `S.quantumEvolution ℏ t Ω`, the unique unitary fixing
    the ground state `Ω` that carries out the flow (identity if there is none), with coherent states
    following the classical trajectory.

- `CCRSystem/SymmetricProduct.lean`: exact Dirac correspondence for quadratic monomials
  against linear and quadratic monomials for particles and smeared fields. The classical
  product rules in section C of `LinearObservable.lean` and `SmearedField.lean` match the
  commutators term by term under symmetric ordering.

- `HamiltonianMechanics/ComplexPoissonBracket.lean`: complex extension via real and imaginary
  parts, bracket of phase factors using the real chain rule in `PoissonBracket`. `LinearObservable` and `SmearedField`
  specialize it. `HbarFamily/DisplacedState` and `QFT/ScalarField/CoherentState` identify the
  limiting mean of `HbarFamily.scaledCommutator` (in `ScaledCommutator.lean`) with this bracket for particles and fields.
  `HbarFamily/SchrodingerRepresentation` gives existence for particles at all phase-space points.

- `WeylSystem.PhaseSpace` names the real vector space assumptions in the family modules.
  The Schrödinger limit uses the mean commutator divided by `iℏ`.

- `QuantumEvolution.lean` section B: strongly continuous one-parameter group laws.
  `HeisenbergWeylOperator.lean`: backward flow of labels and classical limits of arbitrary
  multi-time Weyl products and scaled two-time commutators in oscillator coherent states.

- `QuadraticObservable.sum_bracket_pair` expands the four pairings for both evaluations.
- `HamiltonianMechanics/QuadraticObservable.lean` and `CCRSystem/QuantizeQuadratic.lean`:
  finite real quadratic sums, with one bracket expression for the classical Poisson bracket
  (particles and smeared fields) and the exact CCR commutator after symmetric ordering.

- `ClassicalMechanics/HarmonicOscillator/ModeHamiltonian` and `CCRSystem/ModeDerivation`:
  one mode energy, exact Heisenberg equations and convergence of mean rates to Poisson
  brackets for particles and smeared fields assuming convergence of both mode means.
- Any finite quadratic Hamiltonian: `CCRSystem/QuadraticDerivation.lean` defines
  `quadraticDerivation H` (`(iℏ)⁻¹[·, quantizeQuadratic H]`), with its exact action on field
  operators and the classical limit of mean rates (general, particles, smeared fields), matched by
  `QuadraticObservable.poissonBracket_linear_evaluate` and
  `ScalarField.poissonBracket_smearedField_evaluate`. `modeDerivation` is now
  `quadraticDerivation` of the one-mode energy.
- Coupled multimode sums: `ClassicalMechanics/Vibrations/CoupledOscillators/Basic.lean` has the
  structure `CoupledOscillators ι` (masses `m i`, symmetric stiffness matrix `K`), and
  `CoupledOscillators/ModeHamiltonian.lean` its energy `modeHamiltonian x y` (kinetic terms at `Sum.inl i`, couplings at `Sum.inr (i, j)`), its
  Poisson brackets with linear observables and smeared fields, and Hamilton's equations for
  canonical field modes. Canonical labels are given as hypotheses
  (`ω (x i) (y j) = if i = j then 1 else 0`, zero pairings among positions, among momenta), not
  as a new definition.
- Quantum coupled oscillators, `CCRSystem/CoupledModeDerivation.lean`: defines
  `CCRSystem.coupledModeDerivation` (equal to `A.quadraticDerivation (C.modeHamiltonian x y)`,
  see `coupledModeDerivation_eq`), and states its results in terms of it: exact action on field
  operators (`coupledModeDerivation_apply_field`), conservation (`_apply_field_eq_zero`), and for canonical
  labels velocity (`_position`), force (`_momentum`) and Newton's equation (`_twice_position`),
  at every nonzero `ℏ`. The classical limit of mean rates is
  `tendsto_coupledModeDerivation_smearedField` for fields and
  `tendsto_coupledModeDerivation_linearObservable` for particles.
  Note that `Bool` cases in `rintro (_ | _)` come as `false` first, so `Sum.inr (i, j)` gives
  `x j` before `x i`.
- A ring of oscillators, `ClassicalMechanics/Vibrations/CoupledOscillators/Ring/Basic.lean`:
  `CoupledOscillators.ring N m κ μ hm` on `ZMod N` (mass `m`, nearest-neighbour spring `κ`,
  anchoring spring `μ`), its restoring force (`ring_sum_K_smul`, lattice Laplacian plus
  mass term, for any real module, and `ring_sum_K_mul` for real numbers), the classical field
  momentum rate (`poissonBracket_smearedField_momentum_ring`), and in
  `CoupledModeDerivation.lean` the discretized Klein–Gordon equation for the operators
  (`CCRSystem.coupledModeDerivation_twice_position_ring`).

- Normal modes of the ring. `ClassicalMechanics/Vibrations/CoupledOscillators/Ring/FrequencySq.lean`:
  `ringFrequencySq` (`ω_k² = (μ + 4κ sin²(πk/N))/m`, also in cosine form), even in `k`,
  nonnegative, and plane waves `stdAddChar (-(j * k))` are eigenvectors of the stiffness matrix
  with eigenvalue `m ω_k²` (`ring_sum_K_mul_stdAddChar`). `QuantumMechanics/CCRSystem/FourierMode.lean`:
  `A.fourierMode x k = ∑ j, stdAddChar (-(j * k)) • A (x j)` (Mathlib's `ZMod.dft`, see
  `fourierMode_eq_dft`, so its inversion `ZMod.dft_dft` applies), its adjoint (`k ↦ -k`),
  with `q_k = A.fourierMode x k` and `p_k = A.fourierMode y k`: `[q_k, p_l] = iℏ N δ_{k+l,0}` for
  canonical labels, exact Heisenberg equations of the modes under `D`, the
  `coupledModeDerivation` of a ring (`D q_k = p_k/m`, `D p_k = -m ω_k² q_k`,
  `D² q_k = -ω_k² q_k`, at every `ℏ ≠ 0`), and the classical limit of the mean of `D² q_k` for
  smeared fields.

- Existence of quasi-free states for every phase space.
  - `WeylSystem/QuasiFreeCovariance/Basic.lean`: the structure `QuasiFreeCovariance ω` (symmetric `η`,
    antisymmetric `ω`, `2ω(x,y) ≤ η(x,x) + η(y,y)`). In `QuasiFreeCovariance/QuantumHilbertSpace.lean`:
    `η.QuantumHilbertSpace` (Mathlib's `RKHS.OfKernel`) and its displaced vacua. In
    `QuasiFreeCovariance/WeylIsometry.lean`: the isometries `η.weylIsometry x` with their
    Weyl relation (`weylIsometry_mul_weylIsometry`), value at zero and adjoint
    (`star_weylIsometry`). In `QuasiFreeCovariance/WeylSystem.lean`: `η.weylSystem`, `η.vacuum`
    (cyclic, quasi-free, regular).
  - `WeylSystem/HbarFamily/QuasiFreeRepresentation.lean`: `HbarFamily.quasiFreeRepresentation η R`,
    for a time reversal `R` of phase space (`ω(Rx,Ry) = -ω(x,y)`); when `R` preserves `η`
    (`hη`), vacuum covariance `|ℏ| • η` and the classical limit of its coherent states, with no
    separate quasi-free assumption on the vacuum.

## Notes

- `HbarFamily` asks for a Weyl system at every real `ℏ`, negative ones too. This is why the
  covariances above are `|ℏ| • η`. A general Weyl system for `ω` only gives one for `ℏ ≥ 0`, by
  `x ↦ W(√ℏ x)`. For the particle, `(q, p) ↦ (q, ℏ p)` works for every `ℏ`.
- A proof of `(W.comp f hf).IsRegular` by `IsRegular.comp _ _` cannot find `hf` by unification.
  Give `f` and `hf`, or prove regularity pointwise with `simpa`. `IsIrreducible.comp` for the
  `HbarFamily` Schrödinger representation timed out; use `isIrreducible_iff_inner_apply_eq_zero`.
- Opening both `WeylSystem` and `WeylSystem.HbarFamily` makes `schrodingerRepresentation`
  ambiguous.
- `WeylSystem.twistedRegularRepresentation` for `ℏ • ω` gives an `HbarFamily` for every phase space,
  but has no quasi-free vector state. Use `QuasiFreeCovariance` for states.
- `SchwartzMap.toLp` needs its measure written out in `rw` arguments (`π.toLp 2 volume`), or the
  pattern is not found. There is no `toLp_neg` or `toLp_add`; use `map_neg` of
  `SchwartzMap.toLpCLM ℝ ℝ 2 volume`.
- `Mathematics/ForMathlib/Analysis/Distribution/SchwartzSpace.lean` has
  `SchwartzMap.inner_toL2_eq_integral_inner`: the `L²` inner product of a Schwartz function with any
  element of `L²` is an integral (real or complex values). Mathlib's
  `SchwartzMap.inner_toL2_toL2_eq` needs two Schwartz functions with complex values. General
  analysis facts like this belong there, not in the `ScalarField` namespace.
- References: N. P. Landsman, Between classical and quantum (arXiv:quant-ph/0506082, readable on
  ar5iv), Section 4.2 (coherent states) and Sections 5.1 and 5.2 (the limit `ℏ → 0` of expectation
  values in coherent states, and of the dynamics; 5.2 credits Hepp 1974). The web tool could not
  read Project Euclid pages or arXiv PDFs.

## Next steps

1. Coupled oscillators: ladder operators `a_k = (√(m ω_k) q_k + i p_k/√(m ω_k))/√(2ℏN)` for
   the ring with `ω_k > 0`, the energy as `∑ ℏ ω_k (a_k† a_k + ½)`, and the quantum evolution of
   the ring as a product of one-mode evolutions (general `CoupledOscillators`: diagonalize
   `M^{-1/2} K M^{-1/2}`). The continuum limit of the ring to the Klein–Gordon field
   (`ω_k → √(k² + μ/m)`) is not yet stated. The infinite chain without anchoring is in
   `CondensedMatter/LatticeModels/HarmonicChain/`; its `HarmonicChain.dispersion` is not yet
   related to `ringFrequencySq` at `μ = 0`.
2. More on classical states: the displaced ground state of `HbarFamily.schrodingerRepresentation`
   as an explicit Gaussian wave packet.
3. More on dynamics. For the oscillator: show that `quantumEvolution` of
   `QuantumMechanics/HarmonicOscillator/QuantumEvolution.lean` is `e^{-it(H - E₀)/ℏ}` for the quantum
   Hamiltonian (Physlib's `QuantumMechanics.HarmonicOscillator.hamiltonian` is at
   `Constants.ℏ`).
   Then anharmonic potentials (Hepp).
4. The free scalar field of mass `m > 0` (do this first; it was built and compiled at about 290
   lines, then left out to keep the change small).
   - `QFT/ScalarField/OneParticleEnergy.lean`: `E(w) = √((2π‖w‖)² + m²)`, positive, and
     `E^s` has temperate growth (`Function.hasTemperateGrowth_one_add_norm_sq_rpow` composed with
     `w ↦ (2π/m) w`).
   - `QFT/ScalarField/VacuumCovariance.lean`: `weightedFourier s : 𝓢(Space d, ℝ) →ₗ[ℝ] L²(ℂ)`, the
     composite `toLpCLM ∘ smulLeftCLM (E^s) ∘ fourierCLM ∘ postcompCLM ofRealCLM`, and
     `vacuumCovariance : QuasiFreeCovariance (symplecticForm d)` with
     `η(x,x) = ‖A x.1‖² + ‖B x.2‖²`, `A` at `s = -1/2`, `B` at `s = 1/2`. By
     `SchwartzMap.integral_inner_fourier_fourier`, `∫ f g = re ⟪A f, B g⟫`, so the uncertainty
     relation is `norm_sub_sq_real` and `norm_add_sq_real`. The real inner product on `L²(ℂ)` is
     the real part of the complex one by `L2.inner_def` and `integral_re`, not by `rfl`.
   - `QFT/ScalarField/FreeField.lean`: `QuantumScalarField.free` as
     `HbarFamily.quasiFreeRepresentation` with `R = LinearMap.prodMap id (-id)`, and the limits of
     Weyl products and field correlations from `CoherentState.lean`. Then update the overview
     there. Cite Fewster–Rejzner, Section 4.3, Examples, and give a section for Hepp.
5. Dynamics of the free field: the classical Klein–Gordon flow on pairs of test functions
   (`f̂, ĝ` rotated with frequency `E`; check that it keeps Schwartz functions) preserves
   `ScalarField.symplecticForm` and the vacuum covariance, and coherent states follow it (use
   `map_displacedState` and `tendsto_inner_map_displacedState`, with the unitary from
   `IsQuasiFree.exists_linearIsometryEquiv_apply_comp`, as for `quantumEvolution`).
