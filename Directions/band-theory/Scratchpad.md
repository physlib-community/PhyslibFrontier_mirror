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
  reciprocal lattice by `blochPhase_eq_blochPhase_iff`. The Bloch Hamiltonian is built from it.
- A tight-binding model `Crystal.TightBindingModel C` has no embedding. It is given by the matrix
  elements `T.matrixElement x y` between sites (`y` hops to `x`; `x = y` is the on-site energy). The
  embedding `R` enters only with the wave vector, in `R.blochWave k` and `T.blochHamiltonian R k`.
- Wave functions on the sites are all functions `C.Site → ℂ`, so that they include Bloch waves,
  which are not normalisable on an infinite crystal. Sums over sites are `∑ᶠ`, with finite support
  from `T.hasFiniteSupport_matrixElement_mul`.
- The Bloch Hamiltonian uses the phase of the cell, not of the position of the site, so it is
  periodic under the reciprocal lattice. For graphene its off-diagonal entry is therefore
  `exp (-I * ⟪k, δ₃⟫)` times the sum of `exp (I * ⟪k, δⱼ⟫)`, with the same absolute value.
- The first Brillouin zone is the set `R.firstBrillouinZone`, with its whole boundary included.
  Physlib's `TightBindingChain.BrillouinZone` is half open; its closure is our zone.
- Reference for graphene: Castro Neto et al., arXiv:0709.1163, Section II.A. Eq. (1) gives the
  primitive vectors `a₁ = (a/2)(3, √3)`, `a₂ = (a/2)(3, -√3)`, Eq. (2) the reciprocal vectors
  `b₁ = (2π/3a)(1, √3)`, `b₂ = (2π/3a)(1, -√3)`, Eq. (3) the Dirac points
  `K = (2π/3a, 2π/(3√3a))`, `K' = (2π/3a, -2π/(3√3a))`, Eq. (4) the nearest-neighbour vectors
  `δ₁ = (a/2)(1, √3)`, `δ₂ = (a/2)(1, -√3)`, `δ₃ = -a(1, 0)`, Eq. (6) the bands
  `E± = ±t √(3 + f(k)) - t' f(k)`. Use `https://arxiv.org/pdf/0709.1163#page=4` for
  Eqs. (1)–(6), including the valley centres in `Honeycomb/EnergyBand.lean`.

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
- `CondensedMatter/Crystal/Embedding/BlochWave.lean`: `Crystal.Embedding.blochWave`, the Bloch wave
  on the sites with wave vector `k` and given amplitudes in the reference cell, linear in these
  amplitudes; Bloch waves are the wave functions multiplied by the Bloch phases under translations
  (`eq_blochWave_iff`); a plane wave times a cell-periodic function (`blochWave_eq_exp_mul`);
  unchanged by adding a reciprocal lattice vector to `k`.
- `CondensedMatter/Crystal/TightBindingModel/Basic.lean`: the structure `Crystal.TightBindingModel`
  (translation invariant, Hermitian, finite range) and `TightBindingModel.hamiltonian`, which acts on
  wave functions on the sites, commutes with translations (`hamiltonian_comp_vadd`) and takes a Bloch
  wave to a Bloch wave with the same `k` (`hamiltonian_blochWave_eq_blochWave`). A lemma about the
  Hamiltonian and Bloch waves whose statement has no `blochHamiltonian` belongs in this file.
- `CondensedMatter/Crystal/TightBindingModel/BlochHamiltonian.lean`:
  `TightBindingModel.blochHamiltonian`; Hermitian; periodic under the reciprocal lattice; the
  Hamiltonian acts on Bloch waves by it (`hamiltonian_blochWave`), so the Schrödinger equation of a
  Bloch wave is the eigenvalue equation of the matrix (`hamiltonian_blochWave_eq_smul_iff`).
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
- `CondensedMatter/Crystal/Honeycomb/Basic.lean`: the sublattices `Crystal.HoneycombSublattice`
  (`A`, `B`), the crystal `Crystal.honeycomb : Crystal (Fin 2 → ℤ)`, and graphene in the plane
  `Crystal.Embedding.honeycomb a : Embedding honeycomb (EuclideanSpace ℝ (Fin 2))`, with the
  carbon-carbon distance `a`. Its translations are those of `ofVectors` with the vectors of Eq. (1)
  (`vector_honeycomb_eq_vector_ofVectors`, so
  `reciprocalLattice_honeycomb_eq_reciprocalLattice_ofVectors` is `rfl`). The A site
  of cell `n` is at `vector n`, the B site at `vector n + δ₃` with `δ₃ = !₂[-a, 0]`; the B sites
  of cells `(1, 0)`, `(0, 1)`, `0` are at `δ₁`, `δ₂`, `δ₃` from the A site of cell `0`
  (`position_honeycomb_B_sub_position_honeycomb_A`). Space filling (`isSpaceFilling_honeycomb`).
- `CondensedMatter/Crystal/Honeycomb/ReciprocalVector.lean`: the reciprocal primitive vectors
  `Crystal.Embedding.honeycombReciprocalVector a : Fin 2 → EuclideanSpace ℝ (Fin 2)` of Eq. (2)
  (simp lemmas `honeycombReciprocalVector_zero`, `_one`), `isReciprocalBasis_honeycomb`, and
  `mem_reciprocalLattice_honeycomb_iff` (integer combinations `∑ i, m i • b i`;
  `sum_zsmul_honeycombReciprocalVector` gives them in coordinates). Every lemma in a file must
  mention that file's definition: a lemma about only `Embedding.honeycomb` and the reciprocal
  lattice belongs in `Honeycomb/Basic.lean`.
- `CondensedMatter/Crystal/Honeycomb/DiracPoint.lean`: the valleys `Crystal.HoneycombValley`
  (`K`, `K'`) and `Crystal.Embedding.honeycombDiracPoint a` of Eq. (3); different Bloch phases at
  `K` and `K'`; `-K` has the Bloch phases of `K'` (time reversal exchanges the valleys); both lie
  in the first Brillouin zone, at distance `4π/(3√3a)`, and are corners of it (equidistant from
  `0`, `b₁` (resp. `b₂`) and `b₁ + b₂`:
  `norm_honeycombDiracPoint_sub_sum_honeycombReciprocalVector_eq_norm`,
  `norm_honeycombDiracPoint_K_sub_honeycombReciprocalVector_zero_eq_norm`,
  `norm_honeycombDiracPoint_K'_sub_honeycombReciprocalVector_one_eq_norm`).
- Review lessons: keep integer or other bare-math inequalities out of physics files as standalone
  lemmas; inline them in the one proof that needs them (as in
  `honeycombDiracPoint_mem_firstBrillouinZone`). The same holds for inner-product facts such as
  `‖k - g‖ = ‖k‖ ↔ ⟪k, g⟫ = ‖g‖ ^ 2 / 2`. Mathlib has that one as
  `AffineSubspace.mem_perpBisector_iff_dist_eq` with `mem_perpBisector_iff_inner_eq`. The corner
  lemmas don't need it: they compute both squared lengths. Lemma names must match the statement
  exactly.
  Docstrings, module overviews included, are read strictly for compound sentences: one claim per
  sentence, and a lemma docstring is one short sentence (give coordinates in a second one).
  Every docstring with a formula in `a` says "with the carbon-carbon distance `a`". Name lemmas
  after defined vectors (`honeycombReciprocalVector a 0`), not after unnamed coordinates.
  Formulas in docstrings use the Lean indices: write integer coordinates as `n 0`, `n 1` (not
  `n₀`, `n₁` next to the paper's `a₁`, `a₂`), and the zero cell as `0`, as the statement does.
  Don't mix Lean indices with the paper's names in one formula (no `n 0 a₁ + n 1 a₂`): give the
  coordinates of the statement, or say in words that index `0` is `a₁` ("the first ... `a₁`").
  Physics claims in overviews must be exact: graphene's bands touch at all six corners of the
  zone, and `K`, `K'` are the two of them up to reciprocal lattice vectors. Don't describe `b i`
  by plane-wave phases (`2π` is no phase); state the scalar products `⟪b i, a j⟫ = 2π δᵢⱼ`.
- Tips for explicit plane vectors: write them `!₂[x, y]`; compute inner products with
  `simp [PiLp.inner_apply, Fin.sum_univ_two]`, then `field_simp`, `ring_nf`, then `simp` (it
  rewrites `√3 ^ 2 = 3`) and `ring`. Norms: `← sq_eq_sq₀`, `← real_inner_self_eq_norm_sq`. If
  `√3 ^ 4` appears, rewrite it as `(√3 ^ 2) ^ 2` and use `Real.sq_sqrt`.

- `Crystal/TightBindingModel/EnergyBand.lean`: `T.energyBand R k` in nonincreasing order,
  indexed by `Fin (Fintype.card C.UnitCell)`. Spectrum and stationary Bloch waves in both
  directions, reciprocal periodicity, zone reduction, trace and determinant, degeneracy via
  repeated roots. For real matrix elements `BlochHamiltonian.lean` gives conjugation under
  wave vector reversal, so the bands are even. `Crystal/Honeycomb/EnergyBand.lean` applies
  this to opposite shifts from the valley centres (`energyBand_honeycombDiracPoint_K_add`).

- `Honeycomb/NearestNeighbourGraph.lean`: `Crystal.honeycombNearestNeighbourGraph` from
  three bonds, bipartition, adjacency from A to B, both neighbour finsets, degree three,
  minimum distance and equality precisely for neighbours. Opposite-label squared distance and same-label bound in `Honeycomb/Basic`.

- `PeriodicGraph/TightBindingModel.lean`: uniform real hopping, label energies, site and Bloch
  neighbour sums, zero-wave-vector row sum and even bands. `Honeycomb/TightBindingModel.lean`:
  `honeycombTightBindingModel V t`, both rows and all entries for any embedding.
  Use `sum_honeycomb_unitCell` from `Honeycomb/Basic` to expand sums over the two labels.

- `Embedding/IsReciprocalBasis`: existence iff real independence, dual expansions, uniqueness
  and double reciprocity for space-filling crystals with reciprocal primitive vectors.
  `Embedding/FirstBrillouinZone`: radius bound by rounding reciprocal coordinates and compactness.
  For honeycomb use `(isReciprocalBasis_honeycomb ha).isCompact_firstBrillouinZone
  (isSpaceFilling_honeycomb ha)`. `Honeycomb/ReciprocalVector`: real basis and translation test.

- `IsReciprocalBasis.exists_mem_reciprocalLattice_norm_sub_le` bounds the distance from any
  wave vector to a reciprocal lattice point by half the sum of the primitive reciprocal lengths.

- `Honeycomb/EnergyBand`: ordered nearest-neighbour bands, including graphene in the cell
  phase convention, touching criterion, valley energies and global direct gap for arbitrary
  sublattice energies. Uses trace and determinant in `Honeycomb/TightBindingModel` and
  cancellation of the three cell phases at K in `Honeycomb/DiracPoint`.

- `Honeycomb/StructureFactor`: cell and bond phases, cosine form and exact zeros modulo
  reciprocal translations. `Honeycomb/EnergyBand`: cosine dispersion and all gap minima
  and contacts for nonzero nearest-neighbour hopping.

- `Embedding/BlochPhaseQuotient`: continuous phases for each translation on the reciprocal
  quotient, injectivity and primitive phase coordinates. `FirstBrillouinZone`: coverage of
  the quotient. `BrillouinTorusEquiv`: `hb.brillouinTorusEquiv h` identifies the quotient
  with a product of circles for reciprocal basis `hb` and space filling `h`.

- Continuity in the wave vector. `TightBindingModel/BlochHamiltonian`: `continuous_blochHamiltonian`
  (each entry is a finite sum, uniformly in `k`). `Mathematics/ForMathlib/Analysis/InnerProductSpace/
  Spectrum`: Weyl's inequality for the ordered eigenvalues of symmetric operators
  (`eigenvalues_le_add_of_re_inner_le`, proved by intersecting the span of the top `i + 1`
  eigenvectors of one operator with the span of the eigenvectors from `i` on of the other).
  `.../Analysis/Matrix/Spectrum`: `abs_eigenvalues₀_sub_le` (difference at most the `L2Operator`
  norm of the difference of the matrices) and `continuous_eigenvalues₀`.
  `TightBindingModel/EnergyBand`: `continuous_energyBand`; for a space-filling crystal with
  reciprocal primitive vectors each band attains its highest and lowest energy
  (`exists_forall_energyBand_le`, `exists_forall_le_energyBand`, by compactness of the zone),
  also for every honeycomb model (`exists_forall_energyBand_honeycomb_le`, `exists_forall_le_energyBand_honeycomb`).

- `Honeycomb/StructureFactor` section D: `f(K + q)` is `(3a/2)(q 1 - I q 0)` up to
  `(9/2) a² ‖q‖²` for every `q` (uses `coe_blochPhase_honeycombDiracPoint_K_apply_one_zero` and
  `_zero_one` in `Honeycomb/DiracPoint`), hence `|‖f(K+q)‖ - (3a/2)‖q‖| ≤ (9/2) a² ‖q‖²`.
  `Honeycomb/FermiVelocity`: `honeycombFermiVelocity a t = 3 a |t| / 2` (`ħ = 1`); both bands of
  nearest-neighbour graphene are cones `±v_F ‖q‖` at either valley, with quadratic error bounds, and
  the upper band has slope `v_F` (`tendsto_..._div_norm`); for a gapped model the splitting is that
  of a massive Dirac fermion, `√((V A - V B)² + 4 (v_F ‖q‖)²)`, with error `9 |t| a² ‖q‖²`.
  `Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le` (ForMathlib `Analysis/SpecialFunctions/Sqrt`) is the
  Lipschitz bound used for the massive Dirac splitting.
  `exists_norm_eq_energyBand_honeycombDiracPoint_add_eq` in `Honeycomb/EnergyBand` reduces the
  valley `K'` to `K`.
  The scalar products of a plane vector with `a₁`, `a₂` are `inner_vector_honeycomb_one_zero` and
  `_zero_one` in `Honeycomb/Basic`.
  `Complex.norm_exp_I_mul_ofReal_sub_one_sub_I_mul_ofReal_le` (ForMathlib
  `Analysis/SpecialFunctions/Trigonometric/Bounds`) bounds `exp (I x) - 1 - I x` by `x²`.

## Next steps

4. Graphene: include next-nearest hopping `t'` (Eq. (6) of Castro Neto et al., bands shifted by
   `-t' f(k)`, so the cone is tilted and the Dirac point energy moves).
4b. Dirac Hamiltonian: the `2 × 2` Bloch Hamiltonian near a valley is `v_F (σ · q)` up to the
   phase convention, with the chirality of the two valleys; eigenvectors of the gapped cone.
5. Descend Hamiltonian and band data to the torus.
6. Bloch's theorem: with periodic boundary conditions (a finite
   translation group) the Bloch waves span the wave functions on the sites.
7. Eigenstates of gapped honeycomb models, then monolayer semiconductors such as MoS₂
   with spin–orbit coupling and valleys.
8. Crystal symmetries acting on wave vectors (rotations, inversion, time reversal) and the
   degeneracies they force beyond the spinless time reversal results above.
9. Berry curvature and Chern numbers of bands.
10. The agreement of a `TightBindingModel` on `ZMod N` with Physlib's `TightBindingChain`.
