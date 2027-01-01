# Singularity theorems of general relativity: scratchpad

## Reading of the direction

The goal is the Penrose singularity theorem (Steinbauer, Theorem 3.9): null energy condition, a
non-compact Cauchy surface and a closed future trapped surface give future null geodesic
incompleteness. Physlib has no general relativity outside PhyslibAlpha, which may not be imported,
and Mathlib's metrics and Levi-Civita connection are Riemannian only. So the Lorentzian geometry is
built here, on Mathlib's manifolds and tangent bundle.

Main source: Steinbauer, arXiv:2206.05939. The PDF is readable with the web tool. For the
linear algebra of a Lorentzian scalar product: O'Neill, Semi-Riemannian Geometry, Chapter 5.

## Conventions

- Signature `(-, +, ..., +)`, as in Steinbauer. Physlib's `minkowskiProduct` is `(+, -, ..., -)`.
- Namespace `GeneralRelativity`. Files in `PhyslibFrontier/Relativity/General/`.
- The manifold is not bundled. `SpacetimeManifold I M` is a `variable_alias` for a smooth manifold
  (`IsManifold I ∞ M`). Hausdorff, second countable and connected are not in the alias, because an
  instance which a lemma does not use gives a build warning. Add them as instances where needed.
- `LorentzianMetric I n M` has the regularity `n` of the metric as a parameter (`n = ∞` for the
  classical theorems, `n = 1` for the low regularity ones).
- The signature is a field about one observer: some `u` with `g.inner x u u < 0`, and the scalar
  product positive on the nonzero vectors orthogonal to `u`. This is easy to check in examples.
  That it holds for every timelike vector is a lemma.
- Curves are functions `γ : ℝ → M` with a set `s` of parameters. A single curve is `C^1`. The
  futures use finite chains of such curves (`Relation.ReflTransGen`), so piecewise `C^1` curves as
  in O'Neill, not the locally Lipschitz curves of Steinbauer. Transitivity is then immediate.
  The causal future allows the empty chain (`ReflTransGen`), the chronological one does not
  (`TransGen`), so `p ∈ I⁺(p)` means that there is a closed chain of timelike curves.
- Causal character follows Steinbauer: timelike `< 0`, null `= 0` and nonzero, causal is timelike
  or null, spacelike `> 0` or zero.

## Done

- `Relativity/General/SpacetimeManifold.lean`: the variable alias.
- `Relativity/General/LorentzianMetric/Basic.lean`: `LorentzianMetric`, symmetry and bilinearity
  lemmas (`inner_comm`, `inner_smul_left`, `inner_add_add_self`, ...), nondegeneracy
  (`forall_inner_eq_zero_iff`), and `contMDiff_inner` (the scalar product of two `C^n` vector
  fields is `C^n`).
- `Relativity/General/LorentzianMetric/IsTimelike.lean`: `IsTimelike`; the vectors orthogonal to a
  timelike vector have positive scalar product with themselves; the reverse Cauchy-Schwarz
  inequality with its equality case; two timelike vectors are never orthogonal.
- `Relativity/General/LorentzianMetric/IsNull.lean`: `IsNull`; a timelike vector is never
  orthogonal to a null vector; a vector orthogonal to a null vector `v` which is not a multiple of
  `v` has positive scalar product with itself (`IsNull.inner_self_pos_of_inner_eq_zero`, the fact
  behind the Euclidean cross-section of a beam of light rays, needed for null focusing); two null
  vectors are orthogonal exactly when proportional (`IsNull.inner_eq_zero_iff`).
- `Relativity/General/LorentzianMetric/IsCausal.lean`: `IsCausal`, with
  `isCausal_iff_ne_zero_and_inner_self_nonpos`; a timelike vector is never orthogonal to a causal
  vector; two orthogonal causal vectors are null and proportional; the reverse Cauchy-Schwarz
  inequality for a causal vector.
- `Relativity/General/LorentzianMetric/IsSpacelike.lean`: `IsSpacelike` (zero is spacelike);
  spacelike is the same as not causal; every vector is timelike, null or spacelike; the vectors
  orthogonal to a timelike vector are spacelike.
- `Relativity/General/LorentzianMetric/TimeCone.lean`: `timeCone v`, the timelike `w` with
  `g.inner x v w < 0`. Every timelike vector is in `timeCone v` or `timeCone (-v)`, and these are
  disjoint; two vectors of a time cone have negative scalar product
  (`inner_neg_of_mem_timeCone_of_mem_timeCone`, O'Neill, Chapter 5, Lemma 29); every vector of a
  time cone has that cone as its time cone (`IsTimelike.timeCone_eq_of_mem_timeCone`); a time cone
  contains sums and positive multiples, and is convex and open. `continuous_inner_self` was added
  to `Basic.lean` for the openness.
- `Relativity/General/LorentzianMetric/CausalCone.lean`: `causalCone v`, the causal `w` with
  `g.inner x v w < 0`. Every causal vector is in `causalCone v` or `causalCone (-v)` for a
  timelike `v`, and these are disjoint; every vector of a time cone has the same causal cone
  (`IsTimelike.causalCone_eq_of_mem_timeCone`); two vectors of a causal cone have
  `g.inner x v w ≤ 0`, and `< 0` unless proportional; a causal vector with negative scalar product
  with a vector of a causal cone is in that cone (`mem_causalCone_of_inner_neg`); a causal cone
  contains sums and positive multiples and is convex; time cone plus causal cone is in the time
  cone; the closure of a time cone is its causal cone with the zero vector
  (`IsTimelike.closure_timeCone`).
- `Relativity/General/LorentzianMetric/TimeOrientation/Basic.lean`: `TimeOrientation g`, a continuous
  timelike vector field (coerced to a function; Steinbauer takes it smooth, continuous is more
  general). `IsFutureDirected v` is `v ∈ g.causalCone (T x)`, `IsPastDirected v` is
  `IsFutureDirected (-v)`. The reverse time orientation `-T`. Every causal vector is future- or
  past-directed, never both; sums, positive multiples, convexity; scalar products of
  future-directed vectors (`IsFutureDirected.inner_nonpos`, `inner_neg_of_isTimelike`,
  `inner_neg`); `isFutureDirected_iff_inner_neg` (the future seen by any future-directed
  observer); on a connected spacetime (`PreconnectedSpace M`) every time orientation has the same
  future as `T` or as `-T` (`isFutureDirected_iff_or_isFutureDirected_iff_neg`).
  `continuous_inner` (scalar product of continuous vector fields) was added to
  `LorentzianMetric/Basic.lean`. Extensionality and `-(-T) = T` (`InvolutiveNeg`).
- `Mathematics/ForMathlib/Geometry/Manifold/VelocityWithin.lean`: `Manifold.velocityWithin I γ s t`,
  the velocity of a curve in any manifold, studied on the set `s` of parameters. It is not in
  `Relativity/General/` because it uses no Lorentzian metric. The chain rule for a change of parameter
  (`velocityWithin_comp`), a curve run backwards (`velocityWithin_comp_neg`), a part of a curve
  (`velocityWithin_mono`).
- `Relativity/General/LorentzianMetric/TimeOrientation/FutureDirectedCurve/Basic.lean`:
  `T.IsFutureDirectedCurveOn γ s`, a `C^1` curve on `s` with future-directed velocity (so causal);
  parts of curves (`mono`), an increasing change of parameter (`comp`), a curve run backwards is
  future-directed for `-T` (`comp_neg`).
- `Relativity/General/LorentzianMetric/TimeOrientation/CausalFuture/Basic.lean`: `T.causalFuture p`
  (`J⁺`) and `T.causalPast p` (`J⁻`, defined as the causal future for `-T`);
  transitivity; later events of a future-directed curve are in the causal future of earlier ones;
  `mem_causalPast_iff`.
- `.../TimeOrientation/FutureDirectedTimelikeCurve/Basic.lean`: `T.IsFutureDirectedTimelikeCurveOn γ s`
  (`mono`, `comp`, `comp_neg`); `exists_isFutureDirectedTimelikeCurveOn_of_convex` (straight lines
  in a chart are timelike curves); `eventually_exists_isFutureDirectedTimelikeCurveOn` (the end of
  a timelike curve can be bent to reach every nearby event).
- `.../TimeOrientation/ChronologicalFuture/Basic.lean`: `T.chronologicalFuture p` (`I⁺`) and
  `T.chronologicalPast p` (`I⁻`); `I⁺ ⊆ J⁺`; transitivity; `I⁺` and `I⁻` are open.
- For these, in `TimeOrientation/Basic.lean`: the future-directed timelike vectors are open in the
  tangent bundle, also in chart coordinates. In `LorentzianMetric/Basic.lean`:
  `continuous_inner_along`. In `VelocityWithin.lean`: `velocityWithin_map` (velocity of `f ∘ γ`)
  and `hasDerivWithinAt_extChartAt_comp`.

- `TimeOrientation/ChronologicalFuture/IsAchronal.lean`: subsets, reversal, singletons, uniqueness of a timelike
  crossing, closure and achronal boundaries of sets containing their chronological future.
- `TimeOrientation/ChronologicalFuture/ChronologicalFutureOfSet/FutureHorismos/Basic.lean`: `futureHorismos A`, achronality criterion. Achronality of the horismos, signal segments on it and idempotence for
  achronal sets use explicit push-up hypotheses.
- `TimeOrientation/ChronologicalFuture/ChronologicalFutureOfSet/FutureHorismos/IsFutureTrappedSet.lean`: closed achronal sets with compact horismos
  (nonemptiness separate). Compactness follows directly from closed inclusion in the horismos.
  The horismos is itself future trapped under timelike-last push-up in Hausdorff spacetimes.

- Added `causalFutureOfSet`, `chronologicalFutureOfSet` and membership lemmas. The two
  push-up hypotheses `HasCausalTimelikePushUp` and `HasTimelikeCausalPushUp` and both set
  futures have separate modules. `CausalFutureOfSet` sits under `TimeOrientation/CausalFuture`.
  `IsAchronal.nonempty_futureHorismos` needs only nonemptiness.

- `LorentzianMetric/ProperTime.lean`: proper time of causal tangent displacements, normalization,
  reverse Cauchy-Schwarz and triangle inequalities with equality on a ray, including finite
  broken paths. Added finite sums and positive proportionality to `CausalCone.lean`.

- `ChronologicalFuture/Basic.lean`: every event lies in the closure of its chronological
  future and past for boundaryless models. `CausalFuture/CausalDiamond/`: causal diamonds,
  global hyperbolicity, closed causal relation and closed compact-source futures and horismos
  (Hausdorff, boundaryless). With causal-timelike push-up the compact-source horismos is the
  chronological frontier. Compact containment suffices for trapping compact achronal sets.

- `ChronologicalFuture/Basic.lean`: finite covers. `CausalDiamond/CausalDiamondOfSets.lean`: causal convex hulls.
  `CausalDiamond/IsGloballyHyperbolic.lean`: compact diamonds for compact
  endpoint sets, compact diamond neighbourhoods and the finite receiver criterion for trapping.

- `causalDiamondOfSets_idempotent` simplifies the causal convex hull of a diamond.

- Boundaryless models: `HasCausalTimelikePushUp` characterizes timelike-last push-up by interiors or closures. It also gives achronality and unique timelike meetings with the boundary of a causal future under push-up. `FutureHorismos/Basic` identifies the future horismos with the part of the causal future's boundary that causal signals from the source can reach. For compact sources under push-up, `IsGloballyHyperbolic` identifies the horismos with the entire boundary, proves a unique timelike encounter on entry and gives a trapping criterion for achronal sources.

- `General/RaychaudhuriInequality` proves scalar comparison, strict closed-interval duration bound and divergence if regular up to the bound. `General/OpticalRiccatiOn` derives the inequality from symmetric optical evolution and nonnegative tidal trace, forcing the Jacobi determinant to vanish if the equation holds wherever the Jacobi matrix is invertible through the focusing bound.

- Documented the expansion derivative and the shear-free vacuum comparison time in both bounds.

- `General/JacobiMatrixOn` derives optical evolution and determinant loss from the screen
  Jacobi equation, including Wronskian conservation and surface and point initial data.

- `LorentzianMetric/NullScreen` constructs the pointwise quotient, positive metric and dimension.
  `ScreenTidalOperator` descends any self-adjoint operator killing the ray and proves
  symmetry of its covariant screen components. Curvature and parallel frames remain.

- `LorentzianMetric/OrthogonalSpace` contains the orthogonality and hyperplane results.
  `NullScreen/Basic`, `NullScreen/ScreenInner` and `NullScreen/ScreenTidalOperator` separate
  the quotient, metric and tidal operator respectively.

- `TimeOrientation/TimelikeSplitting`: given timelike product coordinates, projection embeds
  the compact-source horismos as an open subset under global hyperbolicity and timelike-last
  push-up. A connected noncompact observer space rules out nonempty future trapped sets.

- `FutureHorismos/JacobiCover`: compactness from Jacobi focusing for a family
  with a compact space of initial directions covering the horismos off the source
  without interior focal points. Under splitting,
  some parameter through the comparison bound must be missing. Still need to construct
  the cover from maximal normal geodesics and prove the no-interior-focus property.

- Documented the negative expansion required for a future focusing time and the zero case.

- `ChronologicalFuture`, `IsGloballyHyperbolic`, `TimelikeSplitting` and `JacobiCover`: global hyperbolicity excludes timelike loops. A nonempty compact source meets its horismos in a nonempty achronal part generating the same causal future. With causal-timelike push-up this preserves the horismos and covers, removing source achronality from the splitting obstruction.

- Inlined the horismos equality by congruence and clarified the shear-free vacuum comparison and missing affine parameter value.

- `NullScreen/ScreenTidalOperator` transfers the spacetime tidal trace to the quotient.
  `NullScreen/ScreenFrame` gives orthonormal components, frame change and Jacobi focusing
  from nonnegative spacetime trace. Constructing parallel frames and curvature remains.
  The focusing docstring gives the bound in terms of screen dimension and initial expansion.

- Clarified the null screen dimension and the columnwise tidal action on separation matrices.

- Clarified why the order of tidal action and frame change gives the same result.

- `jacobiMatrixOn_tidalMatrix` supplies the Jacobi system used in `exists_det_eq_zero`.

- Flat spacetime. `LorentzianMetric/Minkowski.lean`: `LorentzianMetric.minkowski d n` on
  `SpaceTime d`, scalar product `-⟪v, w⟫ₘ`; `IsTimelike`, `IsNull`, `IsSpacelike`, `IsCausal`
  in terms of Physlib's `causalCharacter` (Physlib's zero vector is light-like, here spacelike);
  the time cone and causal cone of `basis (Sum.inl 0)` are `interiorFutureLightCone 0` and the
  nonzero `causallyFollows 0`. `TimeOrientation/Minkowski.lean`: `TimeOrientation.minkowski d n`
  (constant field `basis (Sum.inl 0)`), future- and past-directed vectors in terms of Physlib's
  `isFutureDirected`, `isPastDirected`, `causallyFollows`, `interiorFutureLightCone`.
- Flat spacetime causality. `TimeOrientation/FutureDirectedCurve/Minkowski.lean` and
  `.../FutureDirectedTimelikeCurve/Minkowski.lean`: straight lines are curves, and curves stay in
  the light cone. `.../CausalFuture/Minkowski.lean`: `J⁺(p)` and `J⁻(p)` are given by Physlib's
  `causallyFollows` and `causallyPrecedes`. `.../ChronologicalFuture/Minkowski.lean`: `I⁺(p)` is
  `interiorFutureLightCone p` and `I⁻(p)` is `interiorPastLightCone p`. Flat spacetime satisfies
  both push-up hypotheses (at the end of `ChronologicalFuture/HasCausalTimelikePushUp.lean` and
  `HasTimelikeCausalPushUp.lean`).

## Next steps

1. Flat spacetime is globally hyperbolic and has no trapped sets (one change, about 300 lines).
   - Add `Relativity/Causality/CausalDiamond.lean`: Physlib's `Lorentz.Vector.causalDiamond p q` is
     closed (`causallyFollows_iff_norm_spatialPart_le`, `spatialCLM`, `temporalCLM`) and compact (in
     `closedBall p (√2 * (q - p).timeComponent)` by
     `norm_le_sqrt_two_mul_timeComponent_of_causallyFollows`).
   - `.../CausalFuture/CausalDiamond/Minkowski.lean`: `(minkowski d n).causalDiamond p q` is
     Physlib's (`mem_causalDiamond_iff`), so `IsGloballyHyperbolic` holds (antisymmetry is
     `causallyFollows_antisymm`).
   - `.../ChronologicalFutureOfSet/FutureHorismos/Minkowski.lean`:
     `futureHorismos {p} = futureLightConeBoundary p` (norm characterizations and
     `le_antisymm_iff`). `TimelikeSplitting` with `S = EuclideanSpace ℝ (Fin d)`, event
     `(x, t) ↦ ofTemporalComponent t + ofSpatialComponent x`, inverse
     `(spatialCLM d p, temporalCLM d p)`, worldlines by
     `minkowski_isFutureDirectedTimelikeCurveOn_add_smul`. For `d + 1` spatial dimensions
     `TimelikeSplitting.not_isFutureTrappedSet` then applies (`NormedSpace.noncompactSpace`).
2. Prove the push-up principle (`p ≪ q ≤ r` or `p ≤ q ≪ r` gives `p ≪ r`).
   This is much harder than
   openness: a causal curve has to be deformed to a timelike one (O'Neill, Chapter 10,
   Proposition 46), or one works in normal neighbourhoods, which need geodesics (step 3).
3. The Levi-Civita connection of a Lorentzian metric. Mathlib's construction
   (`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean`) uses the Koszul
   formula and needs only nondegeneracy, but is stated for `RiemannianBundle`, so it has to be
   redone. Then geodesics and geodesic completeness (Section 2.3).
4. Transport the screen and construct Jacobi fields along null geodesics. Obtain `JacobiMatrixOn` in a parallel frame and interpret its determinant loss as focusing (Section 3.2).
5. Develop
   trapped surfaces (Section 3.3) and the Cauchy surface characterization of global hyperbolicity (Section 3.4), then
   derive a timelike splitting from Cauchy data and prove the Penrose theorem (Section 3.5).

Small things left out, to add when needed: `IsTimeOrientable` (a time orientation exists); the
time cone is the interior of the causal cone; the causal cone of a null vector (the definition
allows it, the lemmas take a timelike vector).

## Notes

- `TangentSpace I x` is a type synonym of the model space `E`. Give `z : TangentSpace I x`
  explicitly in `set` and `have`, otherwise the event `x` cannot be inferred.
- For linearity of `g.inner x` in the first vector use `inner_smul_left` or
  `ContinuousLinearMap.map_add₂`, `map_sub₂`, `map_smul₂`; in the second vector `map_add`,
  `map_sub` and `inner_smul_right` work.
- The files import in the order `Basic`, `IsTimelike`, `IsNull`, `IsCausal`, `IsSpacelike`,
  `TimeCone`, `CausalCone`, `TimeOrientation/Basic`, `TimeOrientation/FutureDirectedCurve`,
  `TimeOrientation/CausalFuture/Basic`, `TimeOrientation/FutureDirectedTimelikeCurve`,
  `TimeOrientation/ChronologicalFuture/Basic`. A lemma about two of these
  goes in the later file.
- For a closure, `ContinuousWithinAt.mem_closure` along the path `c ↦ c • v + w` with `c` in
  `Set.Ioi 0` avoids sequences, see `IsTimelike.closure_timeCone`.
- To build a section of the tangent bundle from another (as for `-T`), turn `Continuous` into
  `ContMDiff I I.tangent 0` with `contMDiff_zero_iff`, use Mathlib's `ContMDiff.neg_section`
  (`Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean`), and give the type of the
  section explicitly, otherwise the model of the tangent bundle cannot be inferred.
- A velocity on the single point `{a}` is zero, because the derivative at an isolated point is
  zero. So the lemmas on parts of curves ask for `UniqueDiffOn`, and an interval needs `a < b`.
- `rw` with `ContinuousLinearMap.comp_apply` or `map_smul` fails on an `mfderivWithin` of a curve,
  because `TangentSpace 𝓘(ℝ) t` is not unfolded to `ℝ`. Give the equality as a term instead, as in
  `velocityWithin_comp`.
- To show a property of velocities is stable, work in `TangentBundle I M`: the velocity of
  `(extChartAt I x).symm ∘ y` is given by `tangentMapWithin`, which is continuous.
- For the velocity of a curve given in a chart use `velocityWithin_map`, and for stability of a
  property of velocities `eventually_isTimelike_and_isFutureDirected_extChartAt_symm`.
- `TangentSpace I x` has a topology but no norm instance, so `ContinuousLinearMap.continuous₂` and
  `Continuous.clm_apply` do not apply to `g.inner x` directly. Prove the continuity for a bilinear
  map on `E` and apply it to `g.inner x`, as in `continuous_inner_self`.
- `TangentSpace 𝓘(ℝ, SpaceTime d) x` is not reducibly `SpaceTime d`, so `rw`/`simp` with
  lemmas stated for `SpaceTime d` vectors fail on goals like `(minkowski d n).IsTimelike v`. State
  the Minkowski lemmas for `v : SpaceTime d` with `(x := x)` and prove them as terms (`Iff.trans`,
  `neg_lt_zero`); use them with `.mp`/`.mpr`. The definition `minkowski` needs
  `set_option backward.isDefEq.respectTransparency false`, as Mathlib's
  `riemannianMetricVectorSpace`.
