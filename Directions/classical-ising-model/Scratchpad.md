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
  `IsingModel/CanonicalEnsemble.lean` opens `IsingSpin` to use it. Use its lemmas (`_apply_coe`, `_apply_of_mem`,
  `_apply_of_notMem`, `_neg`, `_const`, `_of_subset`, `_restrict`, `_restrict_of_subset`) rather
  than unfolding it. For nested regions `Λ ⊆ Λ'`, the configuration of `Λ'` with spins `ρ` in `Λ`
  and `σ` elsewhere is `fun x : Λ' => withBoundaryCondition ρ (withBoundaryCondition σ τ) x`, and
  the restriction of `σ` to `Λ` is `fun x : Λ => σ ⟨x, h x.2⟩`.
- Physlib's `CanonicalEnsemble ι` needs `ι : Type`, so `IsingModel/CanonicalEnsemble.lean` takes
  `V : Type`, not `V : Type*`. The ensemble has an `IsFinite` instance, so Physlib's lemmas for
  finite ensembles apply (`partitionFunction_of_fintype`, `probability_pos`,
  `sum_probability_eq_one`, `meanEnergy_of_fintype`). `μProd kB T` is the Gibbs distribution as
  a probability measure on `Λ → IsingSpin`.
- Statements about a flipped boundary condition come from `canonicalEnsemble_neg`, which writes
  the flipped ensemble as `CanonicalEnsemble.congr` along `MeasurableEquiv.neg`. Physlib's
  `*_congr` lemmas then give each thermodynamic quantity.
- References: Friedli–Velenik, Statistical Mechanics of Lattice Systems, Chapter 3 would be the
  natural textbook to cite, but its site could not be read to check page numbers, so it is not
  cited yet. The PDFs on arXiv could not be read by the fetch tool either, so no new PDF page
  numbers could be checked. `CanonicalEnsemble.lean` therefore cites the Wikipedia article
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
- `CondensedMatter/LatticeModels/IsingModel/CanonicalEnsemble.lean`: the finite-volume Gibbs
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
  `IsingModel/CanonicalEnsemble.lean`.
- `CondensedMatter/Crystal/Bravais/HypercubicGraph.lean`: `Crystal.hypercubicGraph`, its adjacency
  as a step along an axis and as coordinates differing by one in total, its degree `2 * d`, its
  connectedness, and the proof that neighbours are the sites at the smallest distance for
  orthogonal primitive vectors of equal length. `Crystal/Bravais/Basic.lean` has
  `bravais_site_ext_iff`, the `Unique` instance of the unit cell, and the distances between sites
  for such primitive vectors (`Embedding.dist_position_ofVectors_sq`,
  `Embedding.le_dist_position_ofVectors`).
- `CondensedMatter/LatticeModels/IsingModel/SquareLattice.lean`: `IsingModel.squareLattice J`, its
  four neighbours per site, the bound of the energy by the number of sites, and the translation
  invariance of the energy and the partition function.
- `CondensedMatter/LatticeModels/IsingSpin/WithBoundaryCondition.lean`: `withBoundaryCondition`
  and its lemmas; `CanonicalEnsemble.lean` now uses it everywhere instead of `Function.extend`.
- Nested regions `Λ ⊆ Λ'`: in `IsingModel/Basic.lean`, `notMem_of_mem_bonds_sdiff` (with the other
  facts about `bonds` in section C), `energy_eq_energy_add_sum_sdiff` (the energy of `Λ'` is that
  of `Λ` plus the bonds of `Λ'` not touching `Λ`) and `energy_sub_energy_of_subset` (changing spins only inside `Λ`
  changes the energy of `Λ'` as much as that of `Λ`). In `IsingModel/CanonicalEnsemble.lean`,
  `canonicalEnsemble_energy_sub_of_subset` and the finite-volume DLR consistency
  `canonicalEnsemble_probability_of_subset`: the probability of `σ` in `Λ'` is the marginal
  probability of the spins of `σ` in `Λ' \ Λ` (a sum over the configurations `ρ` of `Λ`) times the
  probability of `σ` restricted to `Λ` in the ensemble of `Λ` with boundary condition
  `withBoundaryCondition σ τ`.

## Next steps

1. Optional: the DLR consistency as a statement about measures (`μProd` of `Λ'` conditioned with
   `ProbabilityTheory.cond` on the spins outside `Λ`), if later steps need it in that form.
2. Contours: the energy is `-I.coupling * (I.bonds Λ).card` plus `2 * I.coupling` times the
   number of bonds with opposite spins. This is the starting point of the Peierls argument.
3. Expectation values of observables in `canonicalEnsemble` (the magnetisation of a site, spin
   correlations) as integrals against `μProd`. With `canonicalEnsemble_neg_μProd` the
   magnetisation changes sign when the boundary condition is flipped.
4. Correlation inequalities for the ferromagnet (GKS, FKG), monotonicity in the boundary
   condition, and the plus and minus states as limits over increasing regions.
5. Infinite-volume Gibbs measures (DLR equations). Physlib's `ProbabilisticTheory.LocalNet` and
   `LocalNet.CompatibleStates` can describe them as states on quasilocal observables, with the
   regions `Finset V` ordered by inclusion.
6. Phase diagram on the square lattice: uniqueness at high temperature, distinct plus and minus
   states at low temperature (Peierls), then the critical point
   `β_c J = (1 / 2) * log (1 + √2)` (Kramers–Wannier duality and sharpness of the transition).
