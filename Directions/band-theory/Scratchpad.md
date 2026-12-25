# Band theory: scratchpad

## Design

- Band theory builds on Physlib's `Crystal` (`Physlib/CondensedMatter/Crystal/`), not on
  `TightBindingChain`, which has its own lattice and Brillouin zone. Declarations are in the
  namespace `Physlib.CondensedMatter`, as Physlib's `Crystal` is.
- Wave vectors live in the same real inner product space `E` as the positions of the sites of a
  `Crystal.Embedding C E`. The reciprocal lattice uses the physics convention, with the factor
  `2π`: `k` is in it when `⟪k, R.vector a⟫ ∈ 2πℤ` for every translation `a`.
- The reciprocal lattice depends only on the vectors of the translations, not on the positions in
  the unit cell. So the honeycomb lattice of graphene, with two sites per cell, has the reciprocal
  lattice of its triangular Bravais lattice. Results are stated for a general crystal with a
  basis `B : Module.Basis ι ℤ G` of the translation group, and specialised to `ofVectors`.
- Reciprocal primitive vectors are the predicate `R.IsReciprocalBasis B b`, a structure with the
  fields `inner_vector_basis_self` (`⟪b i, R.vector (B i)⟫ = 2π`) and `inner_vector_basis_of_ne`
  (`⟪b i, R.vector (B j)⟫ = 0` for `i ≠ j`), so it needs no `DecidableEq`. To prove it for explicit
  vectors, use `isReciprocalBasis_iff` (the `if i = j then 2π else 0` form) or, for `ofVectors v`,
  `isReciprocalBasis_ofVectors_iff` (the condition `⟪b i, v j⟫ = 2π δᵢⱼ`). State later results
  about reciprocal primitive vectors with this predicate, not with the bare hypothesis.
- One definition per file: a new definition (for example the honeycomb crystal) gets its own file
  under `CondensedMatter/Crystal/`.
- The Bloch phases of `k` are the character `R.blochPhase k : AddChar G Circle`. State periodicity
  in `k` with it: a quantity that depends on `k` only through `R.blochPhase k` is periodic under the
  reciprocal lattice by `blochPhase_eq_blochPhase_iff`. A Bloch Hamiltonian should be built from it.
- The first Brillouin zone is the set `R.firstBrillouinZone`, with its whole boundary included.
  Physlib's `TightBindingChain.BrillouinZone` is half open; its closure is our zone.
- Reference for graphene: Castro Neto et al., arXiv:0709.1163, Section II.A. Eq. (1) gives the
  primitive vectors `a₁ = (a/2)(3, √3)`, `a₂ = (a/2)(3, -√3)`, Eq. (2) the reciprocal vectors
  `b₁ = (2π/3a)(1, √3)`, `b₂ = (2π/3a)(1, -√3)`, Eq. (3) the Dirac points
  `K = (2π/3a, 2π/(3√3a))`, `K' = (2π/3a, -2π/(3√3a))`, Eq. (4) the nearest-neighbour vectors
  `δ₁ = (a/2)(1, √3)`, `δ₂ = (a/2)(1, -√3)`, `δ₃ = -a(1, 0)`, Eq. (6) the bands
  `E± = ±t √(3 + f(k)) - t' f(k)`. The fetch tool could not read the arXiv PDF, so page numbers
  are not known. The equations were read in arXiv's HTML rendering, and files link to its section
  anchors, for example `https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1` for Section II.A.

## Done

- `CondensedMatter/Crystal/Embedding/ReciprocalLattice.lean`: `Crystal.Embedding.reciprocalLattice`
  as an `AddSubgroup E`; plane waves with the periodicity of the crystal
  (`mem_reciprocalLattice_iff_exp_eq_one`, `mem_reciprocalLattice_iff_exp_position_vadd`);
  membership checked on generators or on a basis of the translation group
  (`mem_reciprocalLattice_iff_of_closure`, `mem_reciprocalLattice_iff_of_basis`); the same test
  for Bravais lattices (`mem_reciprocalLattice_ofVectors_iff`) and for a chain in `ℝ`
  (`mem_reciprocalLattice_ofVectors_const_iff`); the reciprocal lattice is closed
  (`isClosed_reciprocalLattice`).
- `CondensedMatter/Crystal/Embedding/BlochPhase.lean`: `Crystal.Embedding.blochPhase`; plane waves
  pick it up under translations (`exp_inner_position_vadd`); sums and differences of wave vectors;
  equal phases exactly for wave vectors that differ by a reciprocal lattice vector
  (`blochPhase_eq_blochPhase_iff`); the phases of a Bravais lattice (`blochPhase_ofVectors`).
- `CondensedMatter/Crystal/Embedding/FirstBrillouinZone.lean`:
  `Crystal.Embedding.firstBrillouinZone`; the bisecting planes
  (`mem_firstBrillouinZone_iff_inner_le`); symmetric under `k ↦ -k`, convex and closed; every wave
  vector reduces to the zone (`exists_sub_mem_firstBrillouinZone`,
  `exists_mem_firstBrillouinZone_blochPhase_eq`); uniqueness away from the boundary and equal
  lengths on it; the zone of a chain, and its agreement with `TightBindingChain.BrillouinZone`.
- `CondensedMatter/Crystal/Embedding/IsReciprocalBasis.lean`: the predicate
  `Crystal.Embedding.IsReciprocalBasis` with `isReciprocalBasis_iff`; each reciprocal primitive
  vector and each integer combination of them is in the reciprocal lattice
  (`IsReciprocalBasis.mem_reciprocalLattice`, `IsReciprocalBasis.sum_zsmul_mem_reciprocalLattice`);
  for a space-filling embedding the reciprocal lattice is exactly these combinations
  (`IsReciprocalBasis.mem_reciprocalLattice_iff_exists_sum`); `isReciprocalBasis_ofVectors_iff`
  for Bravais lattices.
- `CondensedMatter/Crystal/Bravais/Basic.lean`: the vectors of the translations of `ofVectors v`
  (`vector_ofVectors`, `vector_ofVectors_basisFun`), which Physlib does not state.
- `Mathematics/ForMathlib/LinearAlgebra/Basis/Basic.lean`:
  `Module.Basis.addSubgroupClosure_range_eq_top`, a `ℤ`-basis generates the additive group. Use it
  with Physlib's `isSpaceFilling_iff` and with `mem_reciprocalLattice_iff_of_closure`.

## Next steps

1. Bloch waves: the functions on the sites (or on `E`) that are multiplied by `R.blochPhase k` under
   translations, each a plane wave times a function with the periodicity of the crystal, and
   Bloch's theorem. The Brillouin zone as a torus, the quotient `E ⧸ R.reciprocalLattice`, on which
   `R.blochPhase` is injective (needed for Chern numbers).
2. Existence of reciprocal primitive vectors (`IsReciprocalBasis`) for linearly independent
   primitive vectors (the dual basis for the inner product, times `2π`), their linear
   independence, and that the reciprocal of the reciprocal lattice is the lattice of translation
   vectors. With reciprocal primitive vectors that span `E`, the first Brillouin zone is bounded,
   so it is compact.
3. The honeycomb crystal: translation group `Fin 2 → ℤ`, two sites per cell (sublattices A and
   B), its embedding in the plane with the vectors of Eq. (1), the three nearest-neighbour bonds
   of Eq. (4) as a `Crystal.PeriodicGraph`, the reciprocal vectors of Eq. (2) as an
   `IsReciprocalBasis`, and the Dirac points `K`, `K'` of Eq. (3), which have different Bloch phases
   and are corners of the first Brillouin zone.
4. Tight-binding models on a crystal: translation-invariant hopping amplitudes on finitely many
   bonds, the Bloch Hamiltonian `H(k)` as a Hermitian matrix on the unit cell, periodic in `k`
   under the reciprocal lattice, and the bands as its eigenvalues.
5. Graphene: the nearest-neighbour Bloch Hamiltonian, the bands `±t |Σⱼ exp (I * ⟪k, δⱼ⟫)|` and
   Eq. (6), the degeneracy at `K` and `K'`, and the Dirac cone with Fermi velocity `3ta/2`.
6. Gapped honeycomb models (a sublattice mass term), then monolayer semiconductors such as MoS₂
   with spin–orbit coupling and valleys.
7. Crystal symmetries acting on wave vectors (rotations, inversion, time reversal) and the
   degeneracies they force.
8. Berry curvature and Chern numbers of bands.
