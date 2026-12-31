# Quasi-free states: scratchpad

Reference: Dereziński, math-ph/0511030, Section 9.1 (bosonic quasi-free vectors, (9.70),
Theorems 9.2–9.4). Convention there and here: `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` and
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`, so `Var Φ(y) = η(y, y)/2`. With this normalisation Dereziński's
Thm 9.3(1) is off by a factor 2: the two-point function is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`,
and the sharp bound is `|ω(x, y)| ≤ √η(x, x) √η(y, y)` (his 9.3(2) has an extra factor 2).

## Done

- `QuantumMechanics/WeylSystem/IsQuasiFree.lean`: `WeylSystem.IsQuasiFree W η Ψ` (vector states of
  a Weyl system on a Hilbert space with Gaussian Weyl expectation values). Normalisation,
  `η(y, y) ≥ 0`, uniqueness of `η(y, y)`, overlaps `⟨W(x) Ψ, W(y) Ψ⟩` from `η`, coordinate change
  (`comp`), Bogoliubov transformations (`of_comp`), existence of a quasi-free vacuum (from
  `VacuumProjection.lean`) and of squeezed vacua for every symplectic `S`
  (`exists_isQuasiFree_vacuumCovariance_compl₁₂`).
- Same file, section C: two-point function as a difference-quotient limit
  (`tendsto_inner_apply_smul_sub_apply_smul_sub`: `t⁻² ⟨W(tx)Ψ - Ψ, W(ty)Ψ - Ψ⟩ →
  (η(x,y)+η(y,x))/4 + iω(x,y)/2`), Robertson–Schrödinger relation
  `robertson_schrodinger_uncertainty`, and Heisenberg `heisenberg_uncertainty`.
- Same file, section D: quasi-free ⇒ regular (Dereziński Thm 9.1; he calls a representation
  quasi-free when it has a *cyclic* quasi-free vector). `norm_apply_smul_sub_sq`
  (`‖W(tx)Ψ - Ψ‖² = 2(1 - e^{-t²η(x,x)/4})`), `continuous_apply_smul_apply`, `isRegular` (cyclic
  as `DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)`, the form used by
  `IsIrreducible.denseRange_linearCombination`), `isRegular_of_isIrreducible`. The general step is
  `WeylSystem.isRegular_of_denseRange_linearCombination` in `IsRegular.lean` (continuity of
  `t ↦ W(tx)Ω` for a cyclic `Ω` gives regularity).
- Same file, section E: field operators `Φ(x) = WeylSystem.generator x`, no regularity needed.
  `tendsto_inv_smul_inner_apply_smul_sub_one` (`⟨Ψ, W(tx)Ψ⟩` flat at `t = 0`),
  `inner_smul_apply_smul_sub_smul_apply_smul_sub` (closed form of the overlap of difference
  quotients at two times), `mem_domain_generator` (Ψ is in every field's domain), `tendsto_smul_apply_smul_sub`,
  `inner_generator_eq_zero` (mean zero), `inner_generator_generator` (two-point function
  `⟨Φ(x)Ψ, Φ(y)Ψ⟩`), `norm_generator_sq` (variance `η(x,x)/2`). The domain proof uses the new
  general test `WeylSystem.mem_domain_generator_of_tendsto_inner` in `Generator.lean`: if the
  overlaps of the difference quotients at two times `s, t → 0` converge, the quotients are Cauchy.
  The derivative of `u ↦ e^{uc}` for real `u` is not a lemma here: Mathlib has it
  (`hasDerivAt_exp_smul_const`, or `((hasDerivAt_id t).ofReal_comp.mul_const c).cexp`), so sections
  C and E derive it inline. Don't add a ForMathlib wrapper for it (review of change 140).
- Same file, section F: Wick's rule in Weyl form. `inner_apply_mul_apply` (`⟨Ψ, W(x)W(y)Ψ⟩ =
  ⟨W(x)⟩⟨W(y)⟩ e^{-G(x,y)}`, `G` the two-point function) and `wick_rule_weyl`
  (`⟨Ψ, W(x₁)⋯W(xₙ)Ψ⟩ = ∏ᵢ ⟨W(xᵢ)⟩ · ∏_{i<j} e^{-G(xᵢ,xⱼ)}`, products as
  `(List.ofFn fun i => W (x i)).prod`, pairs as `∑ i, ∑ j ∈ Finset.Ioi i`). Uses the general
  `WeylSystem.prod_ofFn_apply` in `Basic.lean` (`W(x₁)⋯W(xₙ) = e^{-iΣ_{i<j}ω(xᵢ,xⱼ)/2} W(Σxᵢ)`).
  The splitting `η(Σyᵢ, Σyᵢ) = Σᵢ η(yᵢ,yᵢ) + Σ_{i<j}(η(yᵢ,yⱼ)+η(yⱼ,yᵢ))` is the ForMathlib
  lemma `LinearMap.BilinForm.apply_sum_sum` (`Mathematics/ForMathlib/LinearAlgebra/BilinearForm.lean`).
  Its proof and `prod_ofFn_apply` share the step `Fin.sum_univ_sum_Ioi_succ`
  (`Mathematics/ForMathlib/BigOperators/Fin.lean`): a sum over pairs `i < j` in `Fin (n + 1)`
  splits into the pairs `0 < j` and the pairs of successors. Use these for later pair sums
  (review of change 141 asked not to reprove such identities inline).
- Same file, section I: GNS uniqueness and unitary Bogoliubov transformations.
  `IsQuasiFree.exists_linearIsometryEquiv` (cyclic quasi-free states of two Weyl systems with the
  same `η(y, y)`: a unitary `U` with `U Ψ = Ψ'`, `U W(x) = W'(x) U`), `isUnitarilyEquivalent`,
  `exists_linearIsometryEquiv_apply_comp` (`U Ψ = Ψ'`, `U W(x) = W(S x) U` when
  `η'(S y, S y) = η(y, y)`), specialise to the same vector when `S` keeps `η`,
  `..._of_isIrreducible`. Section J: squeeze operator
  `exists_linearIsometryEquiv_isQuasiFree_vacuumCovariance_compl₁₂`. The general step is
  `WeylSystem.exists_linearIsometryEquiv_of_inner_apply_eq` in `IsUnitarilyEquivalent.lean`
  (cyclic states with equal expectation values; `isUnitarilyEquivalent_of_inner_apply_eq` now
  uses it). Also `IsQuasiFree.ne_zero`.
- Same file, section G: Wick's rule for field operators (Thm 9.2, (2) ⇒ (1)).
  `mem_domain_prod_generator` (`Ψ` is in the domain of `Φ(x₁)⋯Φ(xₙ)`, written
  `(List.ofFn fun i => W.generator (x i)).prod` in Physlib's monoid of `LinearPMap`s; split off a
  factor with `LinearPMap.mem_graph_mul_iff`, ForMathlib),
  `inner_apply_prod_generator` (`⟨Ψ, W(y)Φ(x₁)⋯Φ(xₙ)Ψ⟩` as a sum over Physlib's `WickContraction n`),
  `wick_rule` (the case `y = 0`: sum over full contractions of products of two-point functions),
  `inner_prod_generator_eq_zero_of_odd`. The induction removes the first field, as a derivative of
  `W(t x₀)`, with the general recursion `WickContraction.sum_prod_mul_prod_uncontracted_succ`
  (`QFT/PerturbationTheory/WickContraction/ExtractEquiv.lean`).
- The domain result is general (`Generator.lean`, section H): if `⟨ψ, W(y)ψ⟩` is smooth on every
  finite-dimensional subspace, then all products of fields are defined on `ψ`
  (`mem_domain_prod_generator_of_contDiff_inner`). It uses Hadamard's lemma
  `ContDiff.exists_contDiff_smul_eq_sub` (ForMathlib) and needs no regularity.
- `SpaceAndTime/Space/VacuumCovariance.lean`: `Space.vacuumCovariance n`, `q·q' + p·p'` on
  `Space n × Space n`, with its diagonal and symmetry.
- `SpaceAndTime/Space/OccupationCovariance.lean`: `Space.occupationCovariance ρ`,
  `∑ i, (1 + 2ρ_i) (q_i q'_i + p_i p'_i)` for mean occupation numbers `ρ : Fin n → ℝ≥0`.
- `QuantumMechanics/WeylSystem/ArakiWoods.lean`: Araki–Woods representation of `n` oscillators
  (Dereziński 9.3, Thm 9.4 (1), (2), (4)). No tensor product of Hilbert spaces is needed: it is
  `WeylSystem.comp` of a Weyl system on the doubled phase space `Space (n + n) × Space (n + n)` with
  `Space.arakiWoodsMap a b : (q, p) ↦ ((a q, b q), (a p, -b p))`
  (`SpaceAndTime/Space/ArakiWoodsMap.lean`). Left: `a = √(1 + ρ)`, `b = √ρ`. Right:
  exchanged, for the form `-ω`. They commute (`commute_leftArakiWoods_rightArakiWoods`), are
  regular, and the doubled vacuum is quasi-free with `occupationCovariance ρ` in both. The mean
  energy of oscillator `i` is `ρ_i + 1/2`. A realisation on `L²(ℝ²ⁿ)` exists for every `ρ`.
  For `simp` with `Fin.append` on `Fin (n + n)`, switch off `Fin.natAdd_eq_addNat`.

The section letters above are from before `IsQuasiFree.lean` was split. The results are now in the
folder `WeylSystem/IsQuasiFree/`: `Basic.lean` (definition, overlaps, regularity, Bogoliubov
transformations, uniqueness), `Generator.lean` (field operators), `UncertaintyRelation.lean`,
`WickRule.lean` and `Vacuum.lean` (vacuum and squeezed vacua).
- Free thermal states, the KMS part (Thm 9.4 (11), (12)):
  `SpaceAndTime/Space/FreeEvolution.lean` (`Space.freeEvolution ε t`, the Heisenberg rotation of
  phase-space vectors; symplectic, keeps `occupationCovariance`);
  `SpaceAndTime/Space/FreeTwoPointFunction.lean` (`Space.freeTwoPointFunction ρ ε x y z`);
  `WeylSystem/IsKMSOnWeylOperators.lean` (the definition `IsKMSOnWeylOperators`);
  `WeylSystem/IsQuasiFree/IsKMSOnWeylOperators.lean` (`IsQuasiFree.isKMSOnWeylOperators`: KMS on
  all pairs of Weyl operators if `ρ_i (e^{βε_i} - 1) = 1`). `ħ = 1`, so the strip has height `β`. The classical `phaseSpaceFlow`
  for time `t` is `freeEvolution` for `-t` in normal coordinates
  (`AnisotropicHarmonicOscillator.normalCoordinates_phaseSpaceFlow`).

- `StatisticalMechanics/BoseEinsteinOccupation.lean`: positive occupations, balance equation,
  Boltzmann ratio, coth factor and cold limit. `Space/ThermalCovariance.lean`: weighted covariance
  and convergence to vacuum. `WeylSystem/IsQuasiFree/ThermalCovariance.lean`: KMS on Weyl operators,
  one doubled vacuum for all positive temperatures, convergence of finite Weyl correlations.

- `WeylSystem/IsFreeEvolution.lean`: unique strongly continuous free evolution fixing a cyclic
  quasi-free vector with invariant covariance. `Space.freeEvolution_arakiWoodsMap` intertwines
  opposite rotations with the original evolution; one doubled Schrödinger vacuum and group work
  for both representations at every occupation. This constructs the group, not its generator.
  The cyclic extensionality lemma in `Basic.lean` uses `QuantumHilbertSpace` only for the source.

- KMS converse for occupation covariance: `IsQuasiFree.isKMSOnWeylOperators_iff` in
  `IsQuasiFree/IsKMSOnWeylOperators.lean`. Strip uniqueness and differentiation in amplitude
  give field exchange; position and momentum probes isolate the occupation term in
  `FreeTwoPointFunction.lean` (`mul_exp_sub_one_eq_one_of_freeTwoPointFunction_I_mul`).
  `IsQuasiFree/IsKMSOnWeylOperators.lean` also gives positivity of
  each `β ε_i`, Bose–Einstein classification and uniqueness of finite Weyl correlations.
  `IsQuasiFree/ThermalCovariance.lean` recovers thermal covariance.

- `QuantumMechanics/CARSystem/IsQuasiFree.lean`: fermionic quasi-free vectors (Section 10.1),
  signed Wick recursion on lists, odd and four-point functions, determination
  by the imaginary part of `CARSystem.twoPointFunction`, restriction along label maps and vacuum criteria via annihilators or
  phase partners (`isQuasiFree_of_apply_eq_I_smul`). `CARSystem/TwoPointFunction.lean` gives
  the general covariance bound and vacuum value. `CARSystem/Basic.lean` gives
  `inner_annihilation_prod` for single contractions.

- `CARSystem/OfAnnihilation.lean`: finite complex mode labels, occupation and vacuum Wick
  formulas from annihilators or number projections. `TransverseFieldIsingChain/SiteCARSystem.lean`
  applies this to every Fock occupation state, including the vacuum; `FermionBoundary/QuasiparticleCARSystem.lean`
  treats joint Bogoliubov occupation eigenvectors.

- `CARSystem/ArakiWyssTwoPointFunction.lean`, `ArakiWyssMap.lean` and `LeftArakiWyss.lean`: finite left Araki–Wyss restriction, Wick rule, diagonal
  two-point function and recovery of occupations. `SiteCARSystem.lean` realizes these
  correlations on a doubled chain, including all occupation basis states.

## Next steps
1. More of Thm 9.4: for `ρ_i > 0` the doubled vacuum is cyclic for the left representation (6).
   Also Araki–Woods for infinitely many modes, on a general phase space.
2. The converse in Thm 9.2 ((1) ⇒ (2)): a state whose moments obey Wick's rule is quasi-free. This
   needs `⟨Ψ, W(y)Ψ⟩` from the moments, for example from the convergent series of `‖Φ(y)ⁿΨ‖`.
3. Quasi-free states as states on `WeylAlgebra` (Physlib `ProbabilisticTheory.State` needs a
   `PartialOrder`/`StarOrderedRing` on the algebra), and then `IsKMSState` for the thermal state:
   `IsKMSOnWeylOperators` is for Weyl operators only. Possible small addition: in an irreducible
   Weyl system a quasi-free state is unique up to a phase (needs Schur's lemma, which the
   library does not have yet).
4. Construct the parity-twisted right Araki–Wyss representation and prove commutation.
   Extend to infinitely many fermionic modes.
5. Example in the Schrödinger representation: the Gaussian ground state wavefunction.
