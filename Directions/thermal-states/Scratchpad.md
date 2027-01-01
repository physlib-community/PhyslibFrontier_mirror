Done: CanonicalEnsemble/GibbsDensityMatrix and HamiltonianMatrix give the Gibbs density matrix and hamiltonianMatrix in the energy basis, positivity and unit trace for nonempty finite ensembles, the trace formula for any operator and agreement of the Hamiltonian expectation with meanEnergy. No prior thermal state API found in Frontier.

Done: hamiltonianMatrix_apply_self simplifies diagonal entries in the mean energy proof.

Done (finite KMS step, Birke–Fröhlich §2.1, equations (2.1), (2.3), (2.4)):

- HamiltonianMatrix: hamiltonianMatrix_isHermitian, and exp_smul_hamiltonianMatrix (the exponential of a multiple of the Hamiltonian is diagonal), with its addition and inverse laws.
- New file CanonicalEnsemble/ToFiniteTarget: `toFiniteTarget` is Physlib's `QuantumMechanics.FiniteTarget` on `EuclideanSpace ℂ ι` with Hamiltonian `Matrix.toEuclideanCLM hamiltonianMatrix`. toFiniteTarget_timeEvolution writes Physlib's `timeEvolution t` as the matrix `e^{-itH/ℏ}`.
- GibbsDensityMatrix: gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix, the density matrix is `e^{-βH} / Z` for a finite ensemble.
- New file CanonicalEnsemble/HeisenbergEvolution: `heisenbergEvolution z` is `A ↦ e^{izH/ℏ} A e^{-izH/ℏ}` at complex time `z`, as an `AlgEquiv` of `Matrix ι ι ℂ`. It has the matrix entries (heisenbergEvolution_apply), group law, inverse, adjoint, and conservation of diagonal observables, energy and trace. toEuclideanCLM_heisenbergEvolution shows that at real times it is conjugation by `toFiniteTarget.timeEvolution`.
- Same file: the Gibbs state is stationary (heisenbergEvolution_gibbsDensityMatrix, trace_gibbsDensityMatrix_mul_heisenbergEvolution), and satisfies the KMS identity `kms_condition` with imaginary time shift `iℏβ`.

Done (general KMS step, Birke–Fröhlich §2.2, equation (2.8); Bratteli–Robinson 2, Def. 5.3.1 / Prop. 5.3.7):

- New file ProbabilisticTheory/CStarAlgebra/DynamicalSystem/Basic: `CStarDynamicalSystem 𝒜`, a strongly continuous one-parameter group `evolution : ℝ → 𝒜 ≃⋆ₐ[ℂ] 𝒜` (coerced to a function, `τ t A`). Group law, inverse (`evolution_symm`), `timeReversal`. Strong continuity follows Bratteli–Robinson; Birke–Fröhlich §2.2 only ask for weak measurability.
- New file ProbabilisticTheory/CStarAlgebra/DynamicalSystem/KMSState: `IsKMSState τ β ω` for a Physlib state `ω : (ofCStarAlgebra 𝒜).State` (values on all operators via `ω.extend`). For all `A B` there is `F : ℂ → ℂ`, analytic on `im ⁻¹' Set.uIoo 0 (ℏ * β)`, continuous and bounded on `im ⁻¹' Set.uIcc 0 (ℏ * β)`, with `F t = ω(A τ_t B)` and `F (t + iℏβ) = ω(τ_t(B) A)`. Any real `β` is allowed (strip below the axis for `β < 0`). `isKMSState_timeReversal_iff`: KMS at `β` for `τ` iff KMS at `-β` for the time reversal.
- HeisenbergEvolution: differentiable_heisenbergEvolution_apply (entries entire in `z`), norm_heisenbergEvolution_apply_le (growth `e^{|Im z||E_i - E_j|/ℏ}`), continuous_heisenbergEvolution_ofReal.
- New file CanonicalEnsemble/HeisenbergDynamics: `heisenbergDynamics : CStarDynamicalSystem (Matrix ι ι ℂ)` (needs `open scoped Matrix.Norms.L2Operator`), with heisenbergDynamics_apply.
- New file CanonicalEnsemble/GibbsState: `gibbsState` (Physlib state, built with `State.complexEquiv.symm`, needs `open scoped Matrix.Norms.L2Operator MatrixOrder`), `gibbsState_extend` (`ω.extend A = Tr(ρ A)`), and `isKMSState_gibbsState`.

Done (stationarity step, Birke–Fröhlich (2.9); Bratteli–Robinson 2, Prop. 5.3.3):

- New file Mathematics/ForMathlib/Analysis/Complex/PeriodicStrip: `Complex.apply_ofReal_eq_of_isBounded_strip`, a bounded function on `0 ≤ im z ≤ a`, continuous there, analytic inside and with equal values on the two edges, is constant on the real axis. The proof uses Fourier coefficients along vertical segments, so no gluing or Morera argument is needed.
- New file DynamicalSystem/ReversibleAction: `reversibleAction : Multiplicative ℝ →* Reversible _ _`, so that stationarity is Physlib's `State.IsInvariant`. `isInvariant_reversibleAction_iff` turns it into `ω.extend (τ t A) = ω.extend A`, and `extend_evolution_mul_evolution` says correlations depend only on time differences.
- KMSState: `IsKMSState.extend_evolution` and `IsKMSState.isInvariant` for `β ≠ 0`, and `isKMSState_zero_iff` (KMS at `β = 0` iff `State.IsTracial`).
- GibbsState: `isInvariant_gibbsState`, at every temperature.

Careful: a KMS state at `β = 0` need not be stationary. The condition is then only traciality, and on a commutative algebra every state is tracial. So `β ≠ 0` is needed in the stationarity lemmas.

Done (uniqueness step, Birke–Fröhlich (2.4) "characterizing equilibrium states"):

- New file Mathematics/ForMathlib/Analysis/Complex/Hadamard: `Complex.eqOn_zero_of_isBounded_strip` and `Complex.eqOn_of_isBounded_strip` (any sign of `a`, strip `im ⁻¹' uIcc 0 a`), from Mathlib's three-lines theorem after rotating the strip by `I`.
- KMSState: `IsKMSState.apply_add_eq_extend_evolution_mul`, every bounded continuous analytic continuation `G` (on the strip `im ⁻¹' uIcc 0 (ℏ * β)`) of `ω(A τ_t B)` satisfies `G(t + iℏβ) = ω(τ_t(B) A)` (the `F` of the definition is unique). Holds for every `β`, including `0`.
- HeisenbergEvolution: heisenbergEvolution_single, apply_heisenbergEvolution_eq_sum, and for any linear functional `φ`, differentiable_apply_heisenbergEvolution and isBounded_apply_heisenbergEvolution (bounded on `im ⁻¹' uIcc 0 a`). isKMSState_gibbsState now uses these.
- New file CanonicalEnsemble/KMSState: extend_mul_eq_extend_mul_heisenbergEvolution (`ω(B A) = ω(A α_{iℏβ}(B))` for a KMS state of heisenbergDynamics), extend_single_eq_zero_of_isKMSState, extend_single_self_eq_of_isKMSState (occupations in Boltzmann ratio), eq_of_isKMSState (at most one KMS state at each `β`, any real `β`). GibbsState: isKMSState_iff_eq_gibbsState.

Notes: `ℏ` is kept (Physlib's `Constants.ℏ`), so the KMS shift is `I * ℏ * β`, not `I * β` as in Birke–Fröhlich. Times are plain `ℂ`, real times are cast from `ℝ`. Proofs go through heisenbergEvolution_apply (entries) or gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul (`ρ A = α_{iℏβ}(A) ρ`); both are short to reuse. To move `NormedSpace.exp` through `Matrix.toEuclideanCLM`, use `NormedSpace.map_exp` under `open scoped Matrix.Norms.Operator`, with continuity from `LinearMap.continuous_of_finiteDimensional` (see toFiniteTarget_timeEvolution). Positive functionals have no `mk₀` apply lemma: rewrite with `LinearMap.comp_apply` etc. on the goal, or close by a term up to defeq (see gibbsState). The L2-operator topology on matrices is the entrywise one, so continuity goes through `continuous_pi`.

References: Birke–Fröhlich (2.8) in §2.2 is the identity form `ω(α_t(a) b) = ω(b α_{t+iβ}(a))` for smeared `a`; the strip/tube form appears only in §2.5 ((2.33)–(2.35)). The C⋆-dynamical system is their (2.5). The PDF text could not be read with the fetch tool, so §2.2 / §2.5 are linked through the arXiv HTML anchors (`https://arxiv.org/html/math-ph/0204023v1#S2.E5`, `#S2.E8`, `#S2.SS5`), checked there. Bratteli–Robinson items carry their Springer DOI links.

Done (convexity and symmetry step, Bratteli–Robinson 2, Thm. 5.3.30 for convexity):

- New file ProbabilisticTheory/CStarAlgebra/State: `State.mix_apply` (values of Physlib's `Channel.mix ω₁ ω₂ t` on observables, for any `ProbabilisticTheory`) and `State.extend_mix` (on all operators, `t ω₁(A) + (1 - t) ω₂(A)`). `Channel.mix_apply` does not fire on states because of the `State` FunLike instance; use `State.mix_apply`, with `rw` (simp does not pick it up after `extend_apply`).
- KMSState §E: `IsKMSState.mix`, and `convex_isKMSState` (the image of the KMS states in real linear maps is convex, in the style of Physlib's `Channel.channelSpace_convex`).
- KMSState §F: `IsKMSState.comap` (pull back along a ⋆-homomorphism `π` with `π (τ t A) = σ t (π A)`), `isKMSState_comap_iff` (for a ⋆-isomorphism), `isKMSState_comap_iff_of_commute` (symmetries of one system).
- GibbsState §D: `gibbsState_comap_of_commute` and `trace_gibbsDensityMatrix_mul_of_commute`, the Gibbs state is invariant under every symmetry of the finite dynamics (from uniqueness).

Done (entire analytic operators, Bratteli–Robinson 1, Def. 2.5.20; Bratteli–Robinson 2, Def. 5.3.1):

- New file DynamicalSystem/EntireAnalytic: `IsEntireAnalytic τ A` (∃ entire `f : ℂ → 𝒜` with `f t = τ t A`). Lemmas take the extension `f` explicitly (`hf : Differentiable ℂ f`, `hfA : ∀ t : ℝ, f t = τ t A`); no `τ_z` function with junk values was defined. eq_of_differentiable (uniqueness, identity theorem), apply_add_ofReal_of_differentiable (`f (z + t) = τ t (f z)`), norm_apply_of_differentiable, isBounded_image_strip_of_differentiable, isEntireAnalytic_apply_of_differentiable (`f w` is entire analytic), IsEntireAnalytic.apply / add / smul / mul / star, isEntireAnalytic_one / zero. Adjoints use Mathlib's `differentiableAt_star_conj_iff`.
- Basic: norm_apply, differentiable_apply_comp. State: `State.differentiable_extend_mul` (`z ↦ ω(A f z)` is entire). EntireAnalytic §D: isBounded_extend_mul_of_differentiable (the correlation is bounded on strips when `f` extends an evolution). KMSState §G: `IsKMSState.extend_mul_apply` (`ω(A f(iℏβ)) = ω(BA)` for entire analytic `B`), isKMSState_of_forall_isEntireAnalytic and isKMSState_iff_of_forall_isEntireAnalytic (the converse, when every operator is entire analytic).
- HeisenbergEvolution: differentiable_heisenbergEvolution (matrix-valued, under `open scoped Matrix.Norms.L2Operator`). HeisenbergDynamics: isEntireAnalytic_heisenbergDynamics. CanonicalEnsemble/KMSState: extend_mul_eq_extend_mul_heisenbergEvolution now comes from extend_mul_apply. New isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution is Birke–Fröhlich (2.4) as a characterization.

Done (independent systems; Physlib's `𝓒 + 𝓒1`, microstates `ι × ι1`, operators combined with Mathlib's `⊗ₖ` under `open scoped Kronecker`):

- HamiltonianMatrix §C: hamiltonianMatrix_add (`H ⊗ₖ 1 + 1 ⊗ₖ H₁`).
- GibbsDensityMatrix §D: gibbsDensityMatrix_add (`ρ ⊗ₖ ρ₁`, from Physlib's probability_add), trace_gibbsDensityMatrix_mul_kronecker.
- HeisenbergEvolution §D: heisenbergEvolution_kronecker. HeisenbergDynamics §C: heisenbergDynamics_kronecker.
- GibbsState §E: gibbsState_extend_kronecker (product of Gibbs states), gibbsState_extend_kronecker_one / gibbsState_extend_one_kronecker (each subsystem in its own Gibbs state), extend_kronecker_of_isKMSState (every KMS state of the composite is this product, from uniqueness).
- No general product state of two C⋆-states exists in Physlib or here; the statements are on `A ⊗ₖ B`. Also `heisenbergEvolution_add` is already the group law in time, so composite lemmas are named `_kronecker`.

Done: Matrix.Kronecker bundles both subsystem ⋆-homomorphisms and gives kronecker_induction_on. HeisenbergDynamics intertwines both maps. CanonicalEnsemble/KMSState §B generalizes uniqueness to proportionality for linear functionals; §C uses it on B ↦ ρ(A ⊗ₖ B). isKMSState_add_iff characterizes joint KMS by KMS marginals and factorization for every real β. GibbsState §E identifies both comaps as Gibbs states.

Done: Hadamard §B gives `norm_le_of_isBounded_strip` and `exists_tendstoUniformlyOn_strip` for both signs and coinciding edges. KMSState §H proves `isKMSState_of_dense` (strip test on a dense set of evolved operators), `isKMSState_iff_of_dense_isEntireAnalytic` (identity on a dense invariant set in both arguments) and `isKMSState_iff_of_dense` (assuming density of all entire analytic operators).

Done: DynamicalSystem/GaussianSmearing and EntireAnalytic prove density of entire analytic operators using a fixed Gaussian with scaled orbit τ (ε * s) A and complex center z. KMSState now gives isKMSState_iff_extend_mul_apply without a density hypothesis and isKMSState_iff_gaussianSmearing for explicit Gaussian tests. The latter requires every complex center.
Done: `gaussianSmearingIntegrand` names the unnormalized integrand used in the norm and integrability estimates.
Done: State.expectation embeds states into the pointwise function space with compact range. KMSState §I proves joint closedness, weak-star compactness, closedness of the inverse temperatures admitting equilibrium and continuity under uniqueness.
Done: ExtremeKMSState characterizes extremality by mixtures, proves existence, coexistence, weak-star generation and selection of extremal phases at both ends of the interval of real expectations. GibbsState proves finite Gibbs extremality.
Done: documented the fixed inverse temperature in the extremality and expectation results.
Done: Matrix.KroneckerPi provides kroneckerPi and single-site ⋆-homomorphisms. HeisenbergEvolution and HeisenbergDynamics give independent evolution, KMSState gives KMS restriction, GibbsDensityMatrix gives product densities, and GibbsState §F proves complex correlation factorization and isKMSState_nsmul_iff at the ensemble inverse temperature for any finite number of copies.

Done: KMSState §J proves central reweighting. ExtremeKMSState §§D–E prove factorization on the original center, zero variance, sharp central projections and the commutative multiplicativity criterion.

Done: State §D gives the GNS unit cyclic vector and separation for the commutant. KMSState §§K–L identify the KMS null space with the representation kernel and prove faithfulness on simple rings. ExtremeKMSState §F proves scalar action of central operators in extremal phases.

Done: State defines gnsWeakClosure and CStarAlgebra/FactorState defines IsFactor using self-adjoint central operators. DynamicalSystem/FactorState extends the analytic identity by weak operator continuity, gives central reweightings and proves IsExtremeKMSState.isFactor at every β. GibbsState gives isFactor_gibbsState.

Done: GNSRadonNikodym represents dominated positive functionals uniquely by positive contractions in the GNS commutant, including weighted components of mixtures. DynamicalSystem/FactorState §D translates KMS to the inserted analytic identity.


Done: clarified the GNS spaces and represented states in the comparison, mixture and equilibrium lemmas.

Done: DynamicalSystem/ModularConjugation constructs the antiunitary involution J for every KMS state, including β = 0. modularConjugation_star_apply identifies J π(star A) J on cyclic vectors with right multiplication by the half shift for analytic A. eq_zero_of_mem_gnsWeakClosure_apply_one proves separation for the weak closure.

Done: clarified the input and output of modular conjugation in the overview and half-shift lemma.

Done: placed both definitions immediately after the local notation, before the supporting lemmas.

Done: RightAction builds the cyclic right action commuting with the GNS algebra. RightAction §C characterizes equilibrium components by commutation with the right action.

Done (commutation theorem, Bratteli–Robinson 1, Thm. 2.5.14; Bratteli–Robinson 2, Thm. 5.3.30):

- New file Mathematics/ForMathlib/Analysis/VonNeumannAlgebra/Commutant: von Neumann's density theorem (bicommutant inside the weak operator closure) and a commutation criterion for commutants of commuting ⋆-algebras (real-subspace argument, proved in the file). Mathlib had neither.
- RightAction §B: `rightActionStarSubalgebra`, mem_gnsWeakClosure_iff_commute_rightAction, and Tomita's commutation theorem tomita_commutation_theorem. The proof needs no unbounded modular operator: real orthogonality to both subspaces makes `z ↦ ⟨x, π(f z) Ω⟩` antiperiodic and bounded on strips. §C: isKMSState_iff_mem_gnsWeakClosure.
- FactorState: an equilibrium state is extremal iff it is a factor state (isExtremeKMSState_iff_isFactor), for every β. It replaces the earlier commutative-case and conditional criteria.

Done (general Hermitian Hamiltonian; `Matrix.IsHermitian` API, Birke–Fröhlich §2.1):

- DynamicalSystem/Basic §D: `CStarDynamicalSystem.transport E` carries a time evolution along a ⋆-isomorphism (`transport_apply`, `transport_apply_map`).
- New file CanonicalEnsemble/OfHermitian/Basic: `hH.canonicalEnsemble` (eigenvalues as energies, counting measure, `IsFinite`), `H = U D U†` (`eq_eigenvectorUnitary_mul_hamiltonianMatrix_mul_star`), `exp_smul_eq` (`e^{cH} = U e^{cD} U†`), `trace_exp_smul_eq_partitionFunction`. The change of basis `eigenbasisStarAlgEquiv` (`A ↦ U A U†`, from the eigenbasis to the system's basis) lives in Mathematics/ForMathlib/Analysis/Matrix/EigenbasisStarAlgEquiv. HamiltonianMatrix has `trace_exp_smul_hamiltonianMatrix` for a finite ensemble.
- New file CanonicalEnsemble/OfHermitian/HeisenbergDynamics: `hH.heisenbergDynamics` (transport along `A ↦ U A U†`), `heisenbergDynamics_apply` (`e^{itH/ℏ} A e^{-itH/ℏ}`), and `heisenbergDynamics_hamiltonianMatrix` (diagonal case agrees with `heisenbergDynamics`).
- New file CanonicalEnsemble/OfHermitian/GibbsDensityMatrix: `hH.gibbsDensityMatrix kB T = e^{-βH}/Tr e^{-βH}` (trace one, positive semidefinite, stationary, agrees with `gibbsDensityMatrix` for a diagonal Hamiltonian).
- New file CanonicalEnsemble/OfHermitian/GibbsState: `hH.gibbsState` (comap of the ensemble's Gibbs state), `isKMSState_gibbsState`, `isKMSState_iff_eq_gibbsState` (uniqueness for every Hermitian `H`), extremality, factor property, and agreement with `gibbsState` for a diagonal Hamiltonian.
- The API is stated for `Temperature` (so `β ≥ 0`), like the ensemble API; negative `β` is in OfHermitian/GibbsDensityMatrix, OfHermitian/GibbsState §D and OfHermitian/KMSState (a later entry).

Done (general Hermitian Hamiltonian, Physlib's `FiniteTarget` and complex times):

- New file CanonicalEnsemble/OfHermitian/HeisenbergEvolution: `hH.heisenbergEvolution z` (conjugation by `e^{izH/ℏ}` at complex `z`, an `AlgEquiv`), `heisenbergEvolution_apply`, `heisenbergEvolution_eq_eigenbasisStarAlgEquiv` (carried from the ensemble), group law, `heisenbergEvolution_of_commute` (conserved observables, energy), trace conservation, analyticity in `z` (`differentiable_heisenbergEvolution`), and agreement with the ensemble for a diagonal `H`. HeisenbergDynamics: `heisenbergDynamics_eq_heisenbergEvolution`, `heisenbergDynamics_of_commute`, `heisenbergDynamics_self`.
- OfHermitian/GibbsDensityMatrix §B: `commute_gibbsDensityMatrix`, stationarity at complex times, `trace_gibbsDensityMatrix_mul_self` (= mean energy), `gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul` and `kms_condition` (Birke–Fröhlich (2.4)) for any Hermitian `H`. The old `exp_mul_gibbsDensityMatrix_mul_exp` is gone (nothing used it after this).
- OfHermitian/GibbsState: `isInvariant_gibbsState`, `gibbsState_extend_self` (energy expectation is the mean energy).
- New file QuantumMechanics/FiniteTarget/OfHermitian: `hH.toFiniteTarget` (Physlib's `FiniteTarget` on `EuclideanSpace ℂ ι` with Hamiltonian the operator of `H`), `toFiniteTarget_timeEvolution` (`e^{-itH/ℏ}`), `toEuclideanCLM_commute_timeEvolution`.
- New file CanonicalEnsemble/OfHermitian/ToFiniteTarget: `toEuclideanCLM_heisenbergDynamics` (dynamics is conjugation by `timeEvolution`), `timeEvolution_mul_toEuclideanCLM_gibbsDensityMatrix_mul` (the Gibbs density operator is stationary in the Schrödinger picture), agreement with `toFiniteTarget` of the ensemble for a diagonal `H`.

Done (real inverse temperatures of either sign, Hermitian Hamiltonian): OfHermitian/GibbsDensityMatrix defines `hH.gibbsDensityMatrixAt β = e^{-βH}/Tr e^{-βH}` for every real `β` as the basic definition (`gibbsDensityMatrix kB T` is it at `T.β kB`, so prove new facts for the `At` version and specialize; `gibbsDensityMatrix_neg` for `-H`), with trace one, positivity, stationarity and the KMS identity (`kms_condition_at`) at any `β`, and `gibbsDensityMatrixAt_zero` (maximally mixed). `exists_gibbsDensityMatrixAt_eq` reduces any real `β` to the `Temperature` API for `H` or `-H`, with `Temperature.exists_β_eq` in the new Thermodynamics/Temperature/Basic. `heisenbergEvolution_neg` and `heisenbergDynamics_neg` (the dynamics of `-H` is the time reversal of that of `H`) are in OfHermitian/HeisenbergEvolution and HeisenbergDynamics. OfHermitian/GibbsState §D: `isKMSState_timeReversal_iff` carries the Gibbs state of `-H` to a KMS state at `-β` (`isKMSState_neg_gibbsState`, `isKMSState_neg_iff_eq_gibbsState`). New file OfHermitian/KMSState: `eq_of_isKMSState` (uniqueness at every real `β`, from the two Gibbs state characterizations), `isKMSState_iff_extend_eq` (KMS at `β` iff `ω(A) = Tr(ρ_β A)`), `existsUnique_isKMSState`, extremality and the factor property at every `β`, and population inversion at `β < 0` (`extend_eigenbasisStarAlgEquiv_single_le_of_isKMSState`). There is no `GibbsState` definition at negative `β`, only `hH.neg.gibbsState kB T`. Positivity of the exponential of any Hermitian matrix is proved once in Mathematics/ForMathlib/Analysis/Normed/Algebra/MatrixExponential (`exp_posDef`, with Mathlib's `IsSelfAdjoint.exp_nonneg` for semidefiniteness), and used, on `-βH` (Hermitian by `IsHermitian.smul`), for positivity and trace of the density matrix.

Possible next steps (none started): independent systems (`𝓒 + 𝓒1`, copies) at negative `β`; distinct extremal KMS states at the same β are disjoint; KMS states on the CCR/Weyl side (QuantumMechanics/WeylSystem/IsKMSOnWeylOperators) have not been compared with `IsKMSState` (note the free evolution is not norm continuous on the Weyl algebra built from the twisted regular representation, so it is not a `CStarDynamicalSystem` as it stands); perturbations of the dynamics.

Done: RightAction uses qualified IsKMSState declarations. The shared insertion criterion isKMSState_iff_inner_mul_apply now lives in KMSState §H. State §D provides inner_eq_mul_inner_of_commute.

Done: shortened the insertion identity docstring while distinguishing the two GNS spaces.
Done: ModularConjugationCriterion gives the modular conjugation test. GNSRadonNikodym provides State.eq_of_mix_inner_smul_one.

Done: general lemmas sit with their objects. ForMathlib/Analysis/InnerProductSpace/Amplification has the amplification `ContinuousLinearMap.amplification` of an operator to finite families of vectors, and .../WeakOperatorTopology has `ContinuousLinearMapWOT.commute_of_mem_closure`. ForMathlib/LinearAlgebra/Complex/Module has `ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul` (plain functions with additivity hypotheses); apply it on a ⋆-subalgebra (as a subtype) to reduce an identity to self-adjoint elements, as the commutation criterion in Commutant does. PeriodicStrip has `Complex.eq_zero_of_half_shift_eq_neg`.

Note: the Rieffel–van Daele papers (1975 Bull. LMS, 1977 Pacific J. Math.) could not be read with the fetch tool (paywall, scanned PDF), so Commutant cites Longo–Morinelli (arXiv:2401.02345, Section 2) for the real-subspace fact `H'' = H` behind the argument and says the criterion is proved in the file. A writer who can read the 1977 paper may add a page-precise citation.
