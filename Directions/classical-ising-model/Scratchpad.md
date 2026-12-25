# Classical Ising model: scratchpad

## Design

- Files go under `PhyslibFrontier/CondensedMatter/LatticeModels/`, beside Physlib's
  `Physlib/CondensedMatter/LatticeModels/` (the home of spin lattice models). Declarations are in
  the namespace `Physlib.CondensedMatter`, as Physlib's `Crystal` is.
- `IsingSpin` is an inductive type with values `up` and `down`, value `toReal = ±1`, and the spin
  flip as negation. A spin configuration is a plain function `σ : V → IsingSpin`, so `-σ` flips
  every spin.
- `IsingModel V` holds a locally finite graph on the sites `V` and one coupling constant. The
  external field is zero. Nothing in the definition assumes a sign of the coupling: lemmas that
  need a ferromagnet take `0 ≤ I.coupling` as a hypothesis. The square lattice will be the special
  case `graph := g.toSimpleGraph` for a `Crystal.PeriodicGraph g` of `Crystal.bravais 2`.
- The energy of a region `Λ : Finset V` is a function of a configuration of the whole lattice. It
  sums `I.bondEnergy σ e` over `I.bonds Λ`, the bonds with at least one end in `Λ`, each counted
  once (as in Georgii–Häggström–Maes, arXiv:math/9905031, Section 2.5). The spins outside `Λ` are
  the boundary condition, so no separate boundary term is needed.
- References: Friedli–Velenik, Statistical Mechanics of Lattice Systems, Chapter 3 would be the
  natural textbook to cite, but its site could not be read to check page numbers, so it is not
  cited yet.
- Physlib's `CanonicalEnsemble ι` needs `ι : Type` with a `MeasurableSpace`. `IsingSpin` has no
  `MeasurableSpace` instance yet.

## Done

- `CondensedMatter/LatticeModels/IsingSpin.lean`: `IsingSpin`, `toReal`, the spin flip, and the
  product of the values of two spins (`toReal_mul_toReal_eq_one_iff`, `toReal_mul_toReal_le_one`).
- `CondensedMatter/LatticeModels/IsingModel/Basic.lean`: `IsingModel`, `bondEnergy`, `bonds`
  (`mem_bonds`, `mk_mem_bonds`, `bonds_mono`), `energy`, spin-flip symmetry (`energy_neg`),
  locality (`energy_congr`), the bound `abs_energy_le`, and the aligned ground state for a
  non-negative coupling (`energy_const`, `energy_const_le`).

## Next steps

1. Finite-volume Gibbs distribution with a boundary condition, in
   `IsingModel/CanonicalEnsemble.lean`: for `Λ : Finset V` and `τ : V → IsingSpin`, a
   `CanonicalEnsemble (Λ → IsingSpin)` with energy `I.energy Λ (Function.extend Subtype.val σ τ)`
   and counting measure, with its `IsFinite` instance. This gives the partition function and the
   probabilities from Physlib. Prove that they depend on `τ` only through the neighbours of `Λ`
   (from `energy_congr`) and are unchanged when `τ` and `σ` are both flipped (from `energy_neg`).
   Needs `MeasurableSpace IsingSpin := ⊤`.
2. The square lattice: the nearest-neighbour `Crystal.PeriodicGraph` of `Crystal.bravais 2` from
   its two bonds, with four neighbours at each site, and the Ising model on it.
3. Nested regions: for `Λ ⊆ Λ'`, the energy of `Λ'` is the energy of `Λ` plus the energies of the
   bonds of `Λ'` that do not touch `Λ`. From this the consistency (DLR) property: the Gibbs
   distribution of `Λ'` conditioned on the spins outside `Λ` is the Gibbs distribution of `Λ`.
4. Contours: the energy is `-I.coupling * (I.bonds Λ).card` plus `2 * I.coupling` times the
   number of bonds with opposite spins. This is the starting point of the Peierls argument.
5. Correlation inequalities for the ferromagnet (GKS, FKG), monotonicity in the boundary
   condition, and the plus and minus states as limits over increasing regions.
6. Infinite-volume Gibbs measures (DLR equations). Physlib's `ProbabilisticTheory.LocalNet` and
   `LocalNet.CompatibleStates` can describe them as states on quasilocal observables, with the
   regions `Finset V` ordered by inclusion.
7. Phase diagram on the square lattice: uniqueness at high temperature, distinct plus and minus
   states at low temperature (Peierls), then the critical point
   `β_c J = (1 / 2) * log (1 + √2)` (Kramers–Wannier duality and sharpness of the transition).
