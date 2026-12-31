# Symanzik polynomials and Feynman graphs: scratchpad

Goal: the two graph polynomials `𝒰` and `ℱ` of Bogner and Weinzierl, "Feynman graph
polynomials", arXiv:1002.3458 (`bogner_weinzierl_2010`), and their properties. Equation numbers
below are those of the review.

Reading taken: `𝒰` and `ℱ` are defined from the graph, as sums over spanning trees and spanning
2-forests (eq. 27), not as determinants (eq. 9). The determinant forms are theorems to prove
later.

## Done

All in `PhyslibFrontier/QFT/PerturbationTheory/FeynmanDiagrams/FeynmanGraph/`, namespace
`FeynmanGraph`.

- `Basic.lean`: `structure FeynmanGraph (V E)` with one field `ends : E → Sym2 V`, so self-loops
  and parallel edges are allowed. Nothing else: each further definition has its own file.
- `ToSimpleGraph.lean`: `G.toSimpleGraph T`, the simple graph formed by a set `T` of internal
  edges (`edgeSet_toSimpleGraph`, `toSimpleGraph_adj`, `toSimpleGraph_eq_of_image_ends_eq`,
  `toSimpleGraph_mono`, `toSimpleGraph_insert` (adding `e` with `ends e = s(u, v)` adds
  `SimpleGraph.edge u v`)).
- `IsConnected.lean`: `G.IsConnected`, connectedness of `G.toSimpleGraph Set.univ`, and
  `IsConnected.of_toSimpleGraph_connected`.
- `LoopNumber.lean`: `G.loopNumber = card E + k - card V` with `k` the number of connected
  components (eq. 70), `loopNumber_add_card` (showing the subtraction never truncates for any
  graph), and `IsConnected.loopNumber_add_card` (eq. 23, where `k = 1`).
- `DeleteEdge.lean`: `G.deleteEdge e`, deleting an internal edge (`deleteEdge_ends`,
  `toSimpleGraph_deleteEdge`, `isSpanningTree_deleteEdge_iff`, `isSpanningTwoForest_deleteEdge_iff`,
  `IsSpanningTwoForest.exists_deleteEdge_of_notMem`). For a self-loop `e`:
  `toSimpleGraph_deleteEdge_univ_of_isDiag`, `isConnected_deleteEdge_iff_of_isDiag`,
  `loopNumber_deleteEdge_add_one_of_isDiag`, `IsSpanningTree.exists_deleteEdge_of_isDiag`, and
  `firstSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag` (`𝒰_G = x_e 𝒰_{G - e}`).
- `ContractEdge.lean`: `G.contractEdgeRel e` and `G.contractEdge e`, contracting an internal
  edge (`contractEdge_ends`, `quot_mk_contractEdgeRel_eq_iff`, `isDiag_map_contractEdgeRel`,
  `natCard_quot_contractEdgeRel_add_one`,
  `connected_toSimpleGraph_contractEdge_of_connected_toSimpleGraph`,
  `reachable_toSimpleGraph_of_reachable_toSimpleGraph_contractEdge`,
  `connected_toSimpleGraph_of_connected_toSimpleGraph_contractEdge`,
  `IsSpanningTree.of_contractEdge`, `IsSpanningTree.contractEdge`,
  `isSpanningTree_contractEdge_iff`, `IsSpanningTree.exists_contractEdge_of_mem`), and the
  deletion-contraction recurrence
  `firstSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge`
  (`𝒰_G = 𝒰_{G/e} + x_e 𝒰_{G - e}` for any non-self-loop edge `e`).
- `IsSpanningTree.lean`: `G.IsSpanningTree T` for `T : Set E` (no self-loop in `T`, `ends`
  injective on `T`, `G.toSimpleGraph T` a Mathlib tree). Proved: `notMem_of_isDiag`, `finite`,
  `card_add_one` (`|T| + 1 = |V|`), `isConnected`, `IsConnected.exists_isSpanningTree`,
  `card_compl` (`|Tᶜ|` is the loop number), `eq_univ_of_loopNumber_eq_zero`, and
  `exists_compl_eq_singleton_of_loopNumber_eq_one`.
- `IsSpanningTwoForest.lean`: `G.IsSpanningTwoForest F` for `F : Set E` (no self-loop, `ends`
  injective on `F`, `G.toSimpleGraph F` acyclic with exactly two connected components; a piece
  may be a single vertex). Proved: `notMem_of_isDiag`, `finite`,
  `reachable_toSimpleGraph_of_not_reachable`, `ncard_add_two`, `nontrivial`, `card_add_two`
  (`|F| + 2 = |V|`), `card_compl` (connected graph: `|Fᶜ| = L + 1`),
  `IsSpanningTree.isSpanningTwoForest_diff_singleton` (tree minus an edge),
  `IsConnected.exists_isSpanningTwoForest` (needs `Nontrivial V`), `isSpanningTree_insert`
  (adding an edge `s(u, v)` with `u`, `v` not reachable in `F` gives a tree),
  `exists_ends_eq_and_not_reachable` and `exists_isSpanningTree_insert` (connected graph).
- `Kinematics/Basic.lean`: `structure FeynmanGraph.Kinematics (V E) (d) extends FeynmanGraph V E`
  with fields `externalMomentum : V → Lorentz.Vector d` and `mass : E → ℝ`.
- `Kinematics/TwoForestMomentumSquared.lean`: `K.twoForestMomentumSquared F` (`s_F`, eqs. 29–30).
  Proved: `twoForestMomentumSquared_eq_neg_minkowskiProduct`,
  `twoForestMomentumSquared_eq_minkowskiProduct_self` (under momentum conservation
  `∑ u, K.externalMomentum u = 0`), `twoForestMomentumSquared_eq_zero_of_externalMomentum_eq_zero`,
  and `twoForestMomentumSquared_lorentz_smul`.
- `Kinematics/IsEuclidean.lean`: `K.IsEuclidean` (nonpositive cut momentum squared for every
  spanning 2-forest).
- `Kinematics/MasslessSecondSymanzikPolynomial.lean`: `K.masslessSecondSymanzikPolynomial`
  (`ℱ₀`, eq. 31, in units `μ = 1`). Proved: `masslessSecondSymanzikPolynomial_eq_sum`,
  `masslessSecondSymanzikPolynomial_eq_zero_of_externalMomentum_eq_zero`,
  `masslessSecondSymanzikPolynomial_eq_zero_of_subsingleton`,
  `masslessSecondSymanzikPolynomial_lorentz_smul`,
  `masslessSecondSymanzikPolynomial_isHomogeneous`,
  `degreeOf_masslessSecondSymanzikPolynomial_le_one`, and
  `eval_masslessSecondSymanzikPolynomial_nonneg`.
- `Kinematics/MassTerm.lean`: `K.massTerm` (`∑ e, m_e² x_e`, in units `μ = 1`). Proved:
  `massTerm_eq_zero_of_mass_eq_zero`, `massTerm_isHomogeneous`, `degreeOf_massTerm_le_one`,
  `degreeOf_massTerm_eq_zero_of_mass_eq_zero`, `eval_massTerm_nonneg`, and `eval_massTerm_pos`.
- `Kinematics/SecondSymanzikPolynomial.lean`: `K.secondSymanzikPolynomial`
  (`ℱ = ℱ₀ + 𝒰 ∑ e, m_e² x_e`, eq. 28, in units `μ = 1`). Proved:
  `secondSymanzikPolynomial_eq_masslessSecondSymanzikPolynomial_of_mass_eq_zero`,
  `secondSymanzikPolynomial_eq_firstSymanzikPolynomial_mul_massTerm_of_externalMomentum_eq_zero`,
  `secondSymanzikPolynomial_lorentz_smul`, `secondSymanzikPolynomial_isHomogeneous`,
  `degreeOf_secondSymanzikPolynomial_le_two`,
  `degreeOf_secondSymanzikPolynomial_le_one_of_mass_eq_zero`,
  `eval_secondSymanzikPolynomial_nonneg`, and `eval_secondSymanzikPolynomial_pos`.
- `Kinematics/DeleteEdge.lean`: `K.deleteEdge e` (`deleteEdge_toFeynmanGraph`,
  `deleteEdge_externalMomentum`, `deleteEdge_mass`, `twoForestMomentumSquared_deleteEdge`,
  `massTerm_eq_C_mass_sq_mul_X_add_rename_deleteEdge`,
  `sum_filter_notMem_isSpanningTwoForest_eq_X_mul_rename_deleteEdge`). For a self-loop `e`:
  `masslessSecondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag` (`ℱ₀_G = x_e ℱ₀_{G-e}`),
  `secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_add_of_isDiag`
  (`ℱ_G = x_e (ℱ_{G-e} + m_e² x_e 𝒰_{G-e})`), and
  `secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag_of_mass_eq_zero`.
- `FirstSymanzikPolynomial.lean`: `G.firstSymanzikPolynomial : MvPolynomial E ℝ`, the sum over
  spanning trees of `∏ e ∈ Tᶜ, X e` (eq. 27). Proved: homogeneous of degree the loop number,
  `degreeOf e ≤ 1` for each edge, nonnegative at nonnegative Feynman parameters
  (`eval_firstSymanzikPolynomial_nonneg`), positive at positive Feynman parameters for a connected graph,
  nonzero iff connected (`firstSymanzikPolynomial_ne_zero_iff`,
  `firstSymanzikPolynomial_eq_zero_of_not_isConnected`), coefficients are `0` or `1`
  (`coeff_firstSymanzikPolynomial_eq_one_iff`, `coeff_firstSymanzikPolynomial_eq_zero_or_one`),
  evaluating at `1` counts spanning trees (`eval_one_firstSymanzikPolynomial`), equal to `1` for
  connected tree-level graphs (`IsConnected.firstSymanzikPolynomial_eq_one_of_loopNumber_eq_zero`),
  and equal to the sum of `X e` for one-loop graphs
  (`firstSymanzikPolynomial_eq_sum_X_of_loopNumber_eq_one`,
  `firstSymanzikPolynomial_eq_sum_X_of_forall_isSpanningTree_compl`).

- `IsSpanningTree.lean`: `IsSpanningTree.of_connected_of_ncard_add_one`, factored out of
  `IsSpanningTree.contractEdge` and reused for cycles.
- `Cycle.lean`: `cycle n` on `Fin n` for positive `n`, connectivity after one cut,
  loop number one, classification of spanning trees and two-forests by complement size,
  and `firstSymanzikPolynomial_cycle` (sum of all parameters).
- `Kinematics/TwoForestMomentumSquared.lean`: bubble cut momentum.
- `Kinematics/MasslessSecondSymanzikPolynomial.lean` and `Kinematics/SecondSymanzikPolynomial.lean`: pair expansion for the massless and full second polynomials
  of a cycle, including explicit bubble formulas with independent masses.

- `IsTerminalForm.lean`: terminal cases of deletion-contraction (section 6), unique tree,
  bridge criterion, single cuts and self-loop product for `𝒰`. In `Kinematics/`, the Euclidean
  criterion on tree cuts and formulas for `ℱ₀` and `ℱ` in terminal form and at tree level.

- `IsSpanningTwoForest.lean` and `ContractEdge.lean`: full-vertex component and edge count criterion,
  component counts and spanning 2-forest correspondence under contraction.
- `Kinematics/ContractEdge.lean`: sum external momenta over quotient fibers, preserve total
  momentum and cut momentum squared, derive deletion-contraction for `ℱ₀` (eq. 65) and
  `ℱ` (extra term `m_e² x_e 𝒰_G`) for all non-self-loop edges.

- `Kite.lean`: `kite`, the two-loop two-point graph of Fig. 4 (vertices `0..3` round a square,
  edge `i < 4` joins `i, i+1`, edge `4` the diagonal `1–3`; the paper's `xᵢ` is our `X (i-1)`).
  `isSpanningTree_kite_iff` (three edges, not a triangle), `isConnected_kite`, `loopNumber_kite`,
  `firstSymanzikPolynomial_kite` (eq. 32), `isSpanningTwoForest_kite_iff` (two edges), and
  `reachable_toSimpleGraph_kite_zero_two_iff`.
- `Kinematics/TwoForestMomentumSquared.lean`: `twoForestMomentumSquared_eq_ite_reachable`
  (momentum entering at only two vertices `a`, `b`: `s_F = 0` if `F` joins them, else
  `-⟪p_a, p_b⟫`).
- `Kinematics/MasslessSecondSymanzikPolynomial.lean` and `Kinematics/SecondSymanzikPolynomial.lean`:
  `ℱ₀` and `ℱ` of the kite with momentum at vertices `0` and `2`
  (`masslessSecondSymanzikPolynomial_of_kite`, `..._of_kite_of_sum_eq_zero`,
  `secondSymanzikPolynomial_of_kite`, `secondSymanzikPolynomial_of_kite_of_mass_eq_zero`, eq. 32).

- `KirchhoffPolynomial.lean`: spanning tree polynomial, degrees, unit evaluation, reciprocal
  relation to `𝒰` for nonzero parameters in both directions and the kite cubic.
- `Laplacian.lean`: weighted Laplacian, symmetry, zero row and column sums, ring maps,
  transfer from a Kirchhoff minor to `𝒰`, and the kite matrix and last principal cofactor.

- `Banana.lean` and the Kirchhoff, Laplacian and kinematics modules: parallel propagators,
  tree and forest classification for nonempty families, both Symanzik polynomials, sunrise
  specialization with independent masses and both principal cofactors.

- `IncidenceMatrix.lean`: signed incidence, Laplacian factorization, kernel on selected edges,
  and reduced minor normalization via reduction modulo primes. The final lemma computes each
  weighted Cauchy–Binet summand for an embedding of the non-root vertices into the edges.

## Next steps

1. Supply the Cauchy–Binet expansion over edge subsets (one embedding per subset of the
   right size), then sum the weighted minors to prove the general matrix-tree theorem (eq. 37): deleting any one vertex row and column
   yields `kirchhoffPolynomial`. Feed it to `eval_firstSymanzikPolynomial_of_det_laplacian_submatrix`.
2. Then `𝒰 = det M` (eq. 9), which needs a choice of loop momenta.
3. Further example if useful: the two-loop double box.

## Notes

- The files sit under Physlib's existing folder `QFT/PerturbationTheory/FeynmanDiagrams/`, which
  is still empty of definitions in Physlib. `FeynmanGraph` is only the graph underlying a diagram.
- Mathlib's multigraph `Graph α β` (`Mathlib/Combinatorics/Graph/`) has no connectivity, trees
  or cycles yet, so it was not used. Spanning trees go through `SimpleGraph.IsTree` instead, which
  gives `IsTree.ncard_edgeSet_add_one` and `Connected.exists_isTree_le` for free.
- `G.toSimpleGraph T` forgets self-loops and parallel edges, so it sees connectedness but not
  the closed loops they form. `IsSpanningTree` excludes them by its first two fields. State
  positivity of `𝒰` only for a connected graph: `𝒰 = 0` for a disconnected one.
- `∑ T : Finset E with G.IsSpanningTree T` fails to elaborate (it reads `T` as a `Set E`). Write
  `∑ T ∈ {T : Finset E | G.IsSpanningTree T}`.
- The definition of `firstSymanzikPolynomial` uses `open Classical in`. Start proofs about it
  with `classical`.
- Equations (27)–(31) are all on page 10 of the arXiv PDF. The equation numbers here are those
  of the PDF and of ar5iv; the newer arXiv HTML view numbers them differently (eq. 32 is its 40).
- For small concrete graphs, `decide` settles spanning trees and 2-forests quickly: give a
  `DecidableRel (G.toSimpleGraph T).Adj` instance for `T : Finset E` and import
  `Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite` *privately* (plain `import`). A public
  import adds its `DecidableRel Reachable` instance downstream, which clashes with the classical
  instance inside `twoForestMomentumSquared` and breaks `Kinematics/DeleteEdge.lean`.
