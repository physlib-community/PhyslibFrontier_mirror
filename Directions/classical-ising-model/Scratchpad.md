# Classical Ising model: scratchpad

## Design

- Files go under `PhyslibFrontier/CondensedMatter/LatticeModels/`, beside Physlib's
  `Physlib/CondensedMatter/LatticeModels/` (the home of spin lattice models). Declarations are in
  the namespace `Physlib.CondensedMatter`, as Physlib's `Crystal` is.
- `IsingSpin` is an inductive type with values `up` and `down`, value `toReal = ±1`, and the spin
  flip as negation. A spin configuration is a plain function `σ : V → IsingSpin`, so `-σ` flips
  every spin. `IsingSpin` has the discrete `MeasurableSpace` (`⊤`) and a `Nonempty` instance.
- `IsingModel V` holds a locally finite graph on the sites `V` and one coupling constant. The
  external field is zero. Nothing in the definition assumes a sign of the coupling: lemmas that
  need a ferromagnet take `0 ≤ I.coupling` as a hypothesis.
- The square lattice is `Crystal.hypercubicGraph 2`, a `Crystal.PeriodicGraph` of
  `Crystal.bravais 2`. The graph is defined for every dimension `d`, since nothing in its basic
  lemmas is special to `d = 2`. A neighbour of `x` is written `Pi.single j (u : ℤ) +ᵥ x`, with an
  axis `j : Fin d` and a sign `u : ℤˣ`.
- Symmetries of the lattice are graph automorphisms `φ : I.graph ≃g I.graph`, acting on a region as
  `Λ.image φ` and on a configuration as `σ ∘ φ`. Prove statements for a general `φ` and specialise
  to `squareLatticeTranslation J a`. Reflections and rotations of the square lattice need only
  their own automorphism.
- The energy of a region `Λ : Finset V` is a function of a configuration of the whole lattice. It
  sums `I.bondEnergy σ e` over `I.bonds Λ`, the bonds with at least one end in `Λ`, each counted
  once (as in Georgii–Häggström–Maes, arXiv:math/9905031, Section 2.5). The spins outside `Λ` are
  the boundary condition, so no separate boundary term is needed.
- The finite-volume Gibbs distribution is Physlib's `CanonicalEnsemble`:
  `I.canonicalEnsemble Λ τ : CanonicalEnsemble (Λ → IsingSpin)` for a boundary condition
  `τ : V → IsingSpin`. The configuration of the whole lattice made from `σ : Λ → IsingSpin` and
  `τ` is `IsingSpin.withBoundaryCondition σ τ` (in `IsingSpin/WithBoundaryCondition.lean`, since it
  uses only `IsingSpin` and not `IsingModel`; defined as `Function.extend Subtype.val σ τ`).
  `IsingModel/CanonicalEnsemble/Basic.lean` opens `IsingSpin` to use it. Use its lemmas (`_apply_coe`, `_apply_of_mem`,
  `_apply_of_notMem`, `_neg`, `_const`, `_of_subset`, `_restrict`, `_restrict_of_subset`) rather
  than unfolding it. For the order of configurations use `_mono`, `_down_le`, `_inf` and `_sup`, and
  for an injective map of the sites `_comp`. For nested regions `Λ ⊆ Λ'`, the configuration of `Λ'` with spins `ρ` in `Λ`
  and `σ` elsewhere is `fun x : Λ' => withBoundaryCondition ρ (withBoundaryCondition σ τ) x`, and
  the restriction of `σ` to `Λ` is `fun x : Λ => σ ⟨x, h x.2⟩`.
- Physlib's `CanonicalEnsemble ι` needs `ι : Type`, so `IsingModel/CanonicalEnsemble/Basic.lean` takes
  `V : Type`, not `V : Type*`. The ensemble has an `IsFinite` instance, so Physlib's lemmas for
  finite ensembles apply (`partitionFunction_of_fintype`, `probability_pos`,
  `sum_probability_eq_one`, `meanEnergy_of_fintype`). `μProd kB T` is the Gibbs distribution as
  a probability measure on `Λ → IsingSpin`.
- Statements about a flipped boundary condition come from `canonicalEnsemble_neg`, which writes
  the flipped ensemble as `CanonicalEnsemble.congr` along `MeasurableEquiv.neg`. Physlib's
  `*_congr` lemmas then give each thermodynamic quantity.
- Observables are functions `f : (V → IsingSpin) → ℝ` of the configuration of the whole lattice.
  `I.expectationValue Λ τ kB T` is a linear map on them, so `map_add`, `map_neg`, `map_smul` and
  `map_sum` apply. The magnetisation at `x` is the expectation value of `fun σ => (σ x).toReal`,
  bundled as `IsingSpin.spinObservable x` for the states of the infinite lattice.
- Infinite-volume statements take local observables, `f : localObservables V`, so `f.1` is the
  function. Prove them for increasing `f.1` first and extend with `exists_monotone_sub_monotone`.
- `IsingSpin` has a `LinearOrder` with `down ≤ up`, and configurations have the pointwise order.
  An increasing observable is a `Monotone f`. The plus and minus boundary conditions are written
  `fun _ => up` and `fun _ => down`.
- The FKG and Holley inequalities come from Mathlib's `fkg` and `holley`
  (`Mathlib/Combinatorics/SetFamily/FourFunctions.lean`). They need non-negative functions, so the
  proofs first subtract the value with every spin of the region down. The lemmas
  `apply_withBoundaryCondition_sub_down_nonneg` and `_monotone` give what both need.
- Folders follow the definitions. `canonicalEnsemble` is in `IsingModel/CanonicalEnsemble/Basic.lean`
  (formerly `IsingModel/CanonicalEnsemble.lean`), and what is built from it goes in that folder.
  Results about `expectationValue` go in `IsingModel/CanonicalEnsemble/ExpectationValue/`, one file
  for each property.
- The HTML version <https://arxiv.org/html/math/9905031> of Georgii–Häggström–Maes can be read by
  the fetch tool (use its offset 100000 for the end of Section 4.3). Equation (15) says that every
  Gibbs measure lies between the minus and plus states, and Theorem 4.15 that there is one Gibbs
  measure exactly when the two magnetisations agree.
- The finite-volume single-site magnetisation is `tanh (β J ∑ neighbours)`
  (`expectationValue_singleton_toReal`). With the DLR equation
  `constantBoundaryState_expectationValue` it gives inequalities between magnetisations of the
  infinite-volume states.
- Physlib's `Temperature.β` is `0` at zero temperature. High-temperature lemmas phrased with
  `tanh (β J)` therefore cover `T = 0` too; low-temperature lemmas will need `0 < T.val`.
- References: Friedli–Velenik, Statistical Mechanics of Lattice Systems, Chapter 3 would be the
  natural textbook to cite, but its site could not be read to check page numbers, so it is not
  cited yet. The PDFs on arXiv could not be read by the fetch tool either, so no new PDF page
  numbers could be checked. `CanonicalEnsemble/Basic.lean` therefore cites the Wikipedia article
  "Gibbs measure", section "Formal definition on lattices", whose content was checked. In the
  literature the Gibbs distribution of a region with a boundary condition is equation (4) in
  Section 2.6 of Georgii–Häggström–Maes, and equation (1.1) with the paragraph after it in
  Section 1.1.1 of Duminil-Copin (arXiv:1707.00520). A writer who can open the PDFs can add
  these two citations with their page links.

## Done

- `CondensedMatter/LatticeModels/IsingSpin/Basic.lean` (formerly `IsingSpin.lean`): `IsingSpin`,
  `toReal`, the spin flip, the
  product of the values of two spins (`toReal_mul_toReal_eq_one_iff`, `toReal_mul_toReal_le_one`),
  and the `MeasurableSpace`, `DiscreteMeasurableSpace` and `Nonempty` instances.
- `CondensedMatter/LatticeModels/IsingModel/Basic.lean`: `IsingModel`, `bondEnergy`, `bonds`
  (`mem_bonds`, `mk_mem_bonds`, `bonds_mono`), `energy`, spin-flip symmetry (`energy_neg`),
  locality (`energy_congr`), the bound `abs_energy_le`, and the aligned ground state for a
  non-negative coupling (`energy_const`, `energy_const_le`).
- `CondensedMatter/LatticeModels/IsingModel/CanonicalEnsemble/Basic.lean`: the finite-volume Gibbs
  distribution with a boundary condition, `canonicalEnsemble`, with its `IsFinite` instance and
  its partition function as a sum (`canonicalEnsemble_partitionFunction`). It depends on the
  boundary condition only through the neighbours of the region (`canonicalEnsemble_congr`).
  Flipping the boundary condition and the spins together changes nothing
  (`canonicalEnsemble_neg`, with `_energy`, `_partitionFunction`, `_probability`, `_μProd`). For
  a non-negative coupling and aligned boundary spins the aligned configuration has the lowest
  energy and the highest probability (`canonicalEnsemble_energy_const_le`,
  `canonicalEnsemble_probability_le_const`).
- Symmetries of the lattice: `bonds_image` and `energy_image` in `IsingModel/Basic.lean`, and
  `configurationEquiv`, `canonicalEnsemble_image` (with `_partitionFunction`, `_probability`) in
  `IsingModel/CanonicalEnsemble/Basic.lean`.
- `CondensedMatter/Crystal/Bravais/HypercubicGraph.lean`: `Crystal.hypercubicGraph`, its adjacency
  as a step along an axis and as coordinates differing by one in total, its degree `2 * d`, its
  connectedness, and the proof that neighbours are the sites at the smallest distance for
  orthogonal primitive vectors of equal length. `Crystal/Bravais/Basic.lean` has
  `bravais_site_ext_iff`, the `Unique` instance of the unit cell, and the distances between sites
  for such primitive vectors (`Embedding.dist_position_ofVectors_sq`,
  `Embedding.le_dist_position_ofVectors`).
- `CondensedMatter/LatticeModels/IsingModel/SquareLattice/Basic.lean`: `IsingModel.squareLattice J`, its
  four neighbours per site, the bound of the energy by the number of sites, and the translation
  invariance of the energy and the partition function.
- `CondensedMatter/LatticeModels/IsingSpin/WithBoundaryCondition.lean`: `withBoundaryCondition`
  and its lemmas; `CanonicalEnsemble/Basic.lean` now uses it everywhere instead of `Function.extend`.
- Nested regions `Λ ⊆ Λ'`: in `IsingModel/Basic.lean`, `notMem_of_mem_bonds_sdiff` (with the other
  facts about `bonds` in section C), `energy_eq_energy_add_sum_sdiff` (the energy of `Λ'` is that
  of `Λ` plus the bonds of `Λ'` not touching `Λ`) and `energy_sub_energy_of_subset` (changing spins only inside `Λ`
  changes the energy of `Λ'` as much as that of `Λ`). In `IsingModel/CanonicalEnsemble/Basic.lean`,
  `canonicalEnsemble_energy_sub_of_subset` and the finite-volume DLR consistency
  `canonicalEnsemble_probability_of_subset`: the probability of `σ` in `Λ'` is the marginal
  probability of the spins of `σ` in `Λ' \ Λ` (a sum over the configurations `ρ` of `Λ`) times the
  probability of `σ` restricted to `Λ` in the ensemble of `Λ` with boundary condition
  `withBoundaryCondition σ τ`.
- `CondensedMatter/LatticeModels/IsingModel/CanonicalEnsemble/ExpectationValue/Basic.lean`: `expectationValue`, as a sum
  (`_eq_sum`), of a constant (`_const`), monotone in the observable (`_mono`), bounded
  (`abs_expectationValue_le`), averaging in two steps for nested regions
  (`expectationValue_expectationValue_of_subset`), the spin flip (`_neg`, `_neg_toReal`) and
  symmetries of the lattice (`_image`). The nested regions use the exchange of spins
  `IsingSpin.exchangeOfSubset` (with `exchangeOfSubset_involutive`, in
  `IsingSpin/WithBoundaryCondition.lean`) and `canonicalEnsemble_withBoundaryCondition`.
- `CondensedMatter/LatticeModels/IsingModel/CanonicalEnsemble/ExpectationValue/FortuinKasteleynGinibreInequality.lean`:
  for a ferromagnet, the FKG inequality (`fortuin_kasteleyn_ginibre_inequality`) and the
  non-negative covariance of two spins. The proof uses the order of spins in
  `IsingSpin/Basic.lean`, `withBoundaryCondition_mono`, `_inf`, `_sup`,
  `energy_inf_add_energy_sup_le` and `canonicalEnsemble_probability_mul_le_inf_mul_sup` (in
  `CanonicalEnsemble/Basic.lean`, for ordered boundary conditions `τ ≤ τ'`).
- `CondensedMatter/LatticeModels/IsingSpin/LocalObservables.lean`: the subalgebra
  `IsingSpin.localObservables V`, `spinObservable x`, boundedness, and
  `exists_monotone_sub_monotone` (every local observable is a difference of increasing ones, which
  extends results from increasing observables to all local ones). `IsingSpin/Basic.lean` has
  `toReal_sub_toReal_of_lt`.
- `.../ExpectationValue/BoundaryConditionMonotonicity.lean`: for a ferromagnet,
  `expectationValue_mono_boundaryCondition`, `antitone_expectationValue_up` and
  `monotone_expectationValue_down` (in the region).
- `.../ExpectationValue/ThermodynamicLimit.lean`: `exists_tendsto_expectationValue` (convergence as
  the region grows, for local observables and constant boundary conditions of a ferromagnet).
- `.../ExpectationValue/ConstantBoundaryState.lean`: `constantBoundaryState hJ kB T s`, a linear map
  on local observables (`s = up` plus state, `s = down` minus state), with convergence,
  normalisation, monotonicity, spin flip, invariance under graph automorphisms (also for square
  lattice translations), the comparison of the two states, a non-negative plus magnetisation, and
  independence of the boundary condition when the two states agree.
- In `ConstantBoundaryState.lean`: the DLR equations for the plus and minus states
  (`constantBoundaryState_expectationValue`), the uniqueness criterion
  `constantBoundaryState_down_eq_up_iff` (the states agree exactly when the plus magnetisation
  vanishes at every site; on the square lattice `squareLattice_..._iff`, at the origin), and
  uniqueness of the two states at high temperature for degrees `≤ Δ` with `Δ tanh (β J) < 1`
  (square lattice: `tanh (β J) < 1 / 4`). Here "uniqueness" means plus = minus.
- Supporting results: `IsingModel.energy_singleton`, `IsingSpin.sum_univ`,
  `expectationValue_mem_localObservables`, `expectationValue_singleton_toReal` and its `_sub_le`
  (both in `ExpectationValue/SingleSite.lean`), `exists_monotone_add_smul_sum_spinObservable`,
  `constantBoundaryState_spinObservable_le_one`, and in
  `Mathematics/ForMathlib/Trigonometry/Tanh.lean` the inequalities `Real.tanh_nonneg_iff` and
  `Real.tanh_add_sub_tanh_sub_le`.

- `.../ExpectationValue/IsGibbsState.lean`: DLR states on local observables, convexity,
  comparison with the minus and plus states, extremality, the uniqueness criterion and
  high-temperature uniqueness (including the square lattice), and convergence for arbitrary
  boundary conditions under uniqueness. `IsingSpin.linearMap_eq_of_eq_on_monotone` extends equality
  from increasing observables. `IsGibbsState.lean` defines Gibbs states as linear functionals on
  local observables. `IsGibbsMeasure.lean` proves that each has a unique representing Gibbs measure
  (`IsGibbsState.existsUnique_isGibbsMeasure`).

- `IsingModel/BrokenBonds.lean`, `BoundaryBonds.lean` and `CanonicalEnsemble/PeierlsBound.lean`: energy in terms of
  broken bonds, removal of a wall by flipping its interior, and finite-volume Peierls bounds
  for one prescribed boundary and for a cover by such boundaries (`peierls_bound_of_cover`).

- `IsingSpin/CylinderObservable.lean`, `IsingSpin/LocalState.lean` and `.../ExpectationValue/IsGibbsMeasure.lean`: local expectations
  determine finite measures. Pattern DLR is equivalent to the Gibbs state equations for a
  probability measure. Transferred comparison, convergence and high-temperature at-most-uniqueness.
  Under state uniqueness, local expectations converge as finite regions exhaust the lattice,
  even when boundary conditions vary with the region.

- `PatternMeasure.lean`: finite marginals. `LocalState.lean`: `existsUnique_localState` via Kolmogorov extension.
  `IsGibbsMeasure.lean`: representation of Gibbs states, uniqueness criteria and high-temperature
  uniqueness. `ConstantBoundaryMeasure.lean`: plus and minus measures, local convergence and
  coexistence iff nonzero plus magnetisation at the origin on the square lattice.

- `IsingModel/MinimalWallInteriors.lean`: inclusion-minimal separating boundaries cover
  the down-spin event with plus exterior. `ExpectationValue/PeierlsBound.lean` gives the
  finite and infinite magnetisation bounds and distinct measures when `HasWallCountBound`
  holds with growth factor C in some volume containing each finite region and C exp(-2 β J) < 1/3.

- `IsingSpin/LocalObservables.lean`: `spinProduct` on lists of sites (append for multiplication).
  `ExpectationValue/GriffithsKellyShermanInequalities.lean`: both GKS inequalities for plus
  boundary conditions and the plus state, and inverse-temperature monotonicity for every
  spin product. Use `spinProduct_singleton` for magnetisation.

- Minimal walls on the square lattice are connected
  (`preconnected_boundaryBonds_of_mem_minimalWallInteriors` in
  `IsingModel/SquareLattice/MinimalWallInteriors.lean`), in `Crystal.squarePlaquetteGraph`. This
  avoids planar duality: a set of bonds meeting every plaquette evenly is a boundary, by the
  discrete Poincaré lemma `exists_vadd_sub_eq_of_add_eq_add`. Boxes are `Crystal.hypercubicBox`,
  bonds `Crystal.latticeBond`. `IsingModel/SquareLattice.lean` moved to `SquareLattice/Basic.lean`.
  Facts on boundary bonds of the square lattice, including that a plaquette-closed part of a wall
  is a wall, are in `SquareLattice/BoundaryBonds.lean`.
- Low-temperature coexistence on the square lattice: distinct plus and minus measures and
  non-uniqueness when `log 216 < 2 J β`
  (`squareLattice_constantBoundaryMeasure_down_ne_up_of_log_lt`, in
  `SquareLattice/PeierlsBound.lean`). The wall count is `squareLattice_hasWallCountBound`
  (`C = 72`, in `SquareLattice/HasWallCountBound.lean`); the fact that a minimal wall crosses the
  first ray within its perimeter, `exists_lt_card_latticeBond_mem_boundaryBonds`, is in
  `SquareLattice/MinimalWallInteriors.lean`. It uses
  `Mathematics/ForMathlib/Combinatorics/SimpleGraph/ConnectedSets.lean` (counting connected
  sets), `squarePlaquetteGraph_degree_le`, `squareBondColumn` and `boundaryBonds_injective`.

## Next steps

1. Optional: the DLR consistency as a statement about measures (`μProd` of `Λ'` conditioned with
   `ProbabilityTheory.cond` on the spins outside `Λ`), if later steps need it in that form.
2. Define the critical inverse temperature of the square lattice, for `0 < J`. Use
   `constantBoundaryState_up_spinProduct_mono_β` with `spinProduct_singleton` to show that the
   plus magnetisation increases with `β`, so coexistence persists at lower temperature. The set
   of coexisting `β` is non-empty by
   `squareLattice_constantBoundaryMeasure_down_ne_up_of_log_lt` and bounded below by the
   high-temperature uniqueness at `tanh (β J) < 1 / 4`.
3. Phase diagram on the square lattice: uniqueness below and coexistence above the critical
   point `β_c J = (1 / 2) * log (1 + √2)` (Kramers–Wannier duality and
   sharpness of the transition). Uniqueness is so far only proved for `tanh (β J) < 1 / 4`;
   it is wanted up to `tanh (β J) = √2 - 1`.
