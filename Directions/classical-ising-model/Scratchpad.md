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
  `τ` is written `Function.extend Subtype.val σ τ`, with no definition of its own. Mathlib's
  `Function.extend_neg`, `Function.Injective.extend_apply` and `Function.extend_apply'` are the
  lemmas to use with it. If later files need it often, a named definition with its own lemmas
  may be worth adding.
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

- `CondensedMatter/LatticeModels/IsingSpin.lean`: `IsingSpin`, `toReal`, the spin flip, the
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

## Next steps

1. Nested regions: for `Λ ⊆ Λ'`, the energy of `Λ'` is the energy of `Λ` plus the energies of the
   bonds of `Λ'` that do not touch `Λ`. From this the consistency (DLR) property: the Gibbs
   distribution of `Λ'` conditioned on the spins outside `Λ` is the Gibbs distribution of `Λ`.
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
