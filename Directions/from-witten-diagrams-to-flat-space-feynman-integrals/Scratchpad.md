# Witten diagrams and flat-space Feynman integrals: scratchpad

Reference: Heckelbacher, Sachs, Skvortsov, Vanhove, arXiv:2201.09626
(`heckelbacher_sachs_skvortsov_vanhove_2022`). The contact diagram is section 4.1.1.

## Done

The `Δ = 1` four-point contact diagram is half the massless box integral, both have a
Feynman parameter representation, and both are a function of the two conformal cross-ratios
divided by two squared distances. The AdS files live in `QFT/EuclideanAdS/` (namespace
`EuclideanAdS`), named after the key definition of its `Basic.lean`, the bulk and boundary of
Euclidean AdS₄. Put further AdS objects (propagators, diagrams) there.

- `QFT/EuclideanAdS/Basic.lean`: the bulk is `X 3 > 0` in `Space 4`, the boundary is `Space 3`
  (`boundaryPoint`, with `boundaryPoint_injective`, `mem_range_boundaryPoint_iff` and
  `volume_range_boundaryPoint`).
- `QFT/EuclideanAdS/BoundaryReflection.lean`: `boundaryReflection` and the method of images
  for integrals.
- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean`: `bulkToBoundaryPropagator Δ`.
- `QFT/EuclideanAdS/ContactDiagram.lean`: `contactDiagramIntegrand Δ` and `contactDiagram Δ`
  (no coupling factor `-λ`), equal to half the box for `Δ = 1`, and
  `contactDiagram_one_eq_integral_feynmanParameterOctant`, its Feynman parameter representation
  for distinct boundary positions.
- `QFT/PerturbationTheory/ScalarPropagator/MasslessBoxIntegral.lean`: `masslessBoxIntegral`, with
  `masslessBoxIntegrand_eq_prod_inv` and invariance under isometries fixing the external points
  (use these rather than unfolding the integrand).
- `QFT/PerturbationTheory/ScalarPropagator/FeynmanParameterOctant.lean`:
  `feynmanParameterOctant`, the set `(0, ∞)³` in `ℝ × ℝ × ℝ` of the weights of the last three
  of four propagators, the first weight being one. `∏ 1/Dᵢ = 6 ∫ (D₀ + a₁D₁ + a₂D₂ + a₃D₃)⁻⁴`
  as a Bochner integral and as a lower Lebesgue integral (the second is the one to use under
  Tonelli), from the one-parameter `lintegral_Ioi_scalarPropagator_add_mul_pow`, which sits
  with `scalarPropagator` in `ScalarPropagator/Basic.lean` because its statement has no octant.
  Use `scalarPropagator_nonneg` (same file) for signs, not `rw [scalarPropagator_eq_inv]`.
- `QFT/PerturbationTheory/ScalarPropagator/PowerIntegral.lean`:
  `lintegral_scalarPropagator_norm_sub_sq_add_pow_four`, the `d = 4`, `n = 4` master integral on
  `Space 4` centred at any point.
- `QFT/PerturbationTheory/ScalarPropagator/MasslessBoxSecondSymanzikPolynomial.lean`:
  `masslessBoxSecondSymanzikPolynomial p a` (`Q` below, the weight of `p 0` is one and `a` holds
  the weights of `p 1`, `p 2`, `p 3`), its measurability (`fun_prop`) and positivity, completing
  the square, and `masslessBoxIntegral_eq_integral_feynmanParameterOctant`:
  `masslessBoxIntegral p = π² ∫ (Q²)⁻¹` for injective `p`.
- `SpaceAndTime/Space/ConformalCrossRatio.lean`: `Space.conformalCrossRatio x₁ x₂ x₃ x₄ =
  ‖x₁ - x₂‖² ‖x₃ - x₄‖² / (‖x₁ - x₃‖² ‖x₂ - x₄‖²)` for four points of any `Space d`, with its
  permutation lemmas and invariance under isometries, dilations and inversions. In the code's
  numbering `u` is the cross-ratio of `p 0, p 1, p 2, p 3` and `v` that of `p 0, p 3, p 2, p 1`.
- `ScalarPropagator/MasslessBoxFunction.lean`: `masslessBoxFunction u v`, the integral of
  `(t₁ + t₂ + t₁t₂ + t₁t₃ + v t₃ + u t₂t₃)⁻²` over `feynmanParameterOctant` (no `π²`), and
  `masslessBoxIntegral_eq_masslessBoxFunction_div`: for injective `p`, `masslessBoxIntegral p =
  π² masslessBoxFunction u v / (‖p 0 - p 2‖² ‖p 1 - p 3‖²)`. It uses
  `integral_feynmanParameterOctant_comp_mul` (`FeynmanParameterOctant.lean`, a Bochner integral
  with no integrability hypothesis) and `masslessBoxSecondSymanzikPolynomial_div_mul`.
- `contactDiagram_one_eq_masslessBoxFunction_div` in `ContactDiagram.lean`, the same for the
  contact diagram with a factor `π² / 2`, through `isometry_boundaryPoint` and
  `norm_boundaryPoint_sub_boundaryPoint` (`EuclideanAdS/Basic.lean`).
- Convergence and positivity for distinct points. `ScalarPropagator/Basic.lean` has
  `integrableOn_scalarPropagator_norm_sub_sq_ball`, the pole of the massless propagator is
  integrable on a ball in any normed space of dimension above two. `MasslessBoxIntegral.lean`
  has the bounds `masslessBoxIntegrand_le_of_mem_ball` (near an external point) and
  `masslessBoxIntegrand_le_of_forall_le_norm_sub` (away from all four), then
  `integrable_masslessBoxIntegrand` and `masslessBoxIntegral_pos` for injective `p`. From them:
  `integrableOn_masslessBoxSecondSymanzikPolynomial_sq_inv`, `masslessBoxFunction_pos` (at the
  cross-ratios of four distinct points of `Space 4` only), and in `ContactDiagram.lean`
  `integrableOn_contactDiagramIntegrand_one` and `contactDiagram_one_pos`.
- Symmetries of the box function, for all positive arguments, by a change of Feynman
  parameters (no external points needed). `masslessBoxFunction_inv_div`: `F u⁻¹ (v / u) =
  u * F u v` for `0 < u` (exchange `p 1` and `p 2`, substitution `(t₂, t₁, t₃ / u)`).
  `masslessBoxFunction_div_inv`: `F (u / v) v⁻¹ = v * F u v` for `0 < v` (exchange `p 2` and
  `p 3`, substitution `(v t₁, t₃, t₂)`). `masslessBoxFunction_comm`: `F u v = F v u` for
  positive `u`, `v`, from the other two. They use `integral_feynmanParameterOctant_comp_swap_left`
  and `..._comp_swap_right` (`FeynmanParameterOctant.lean`), which exchange two Feynman
  parameters in a Bochner integral with no integrability hypothesis.

- The box function at all positive cross-ratios (`MasslessBoxFunction.lean`, sections D and
  E). Its integrand now has a name, `masslessBoxFunctionIntegrand u v t`, with
  `masslessBoxFunctionIntegrand_eq`, `_nonneg`, `_pos` and measurability (`fun_prop`);
  `masslessBoxFunction_eq` now states the integral of this integrand. The bound
  `masslessBoxFunctionIntegrand_le_mul` compares the integrand at `(u, v)` with `1 / c²` times
  the integrand at `(u₀, v₀)` when `c u₀ ≤ u`, `c v₀ ≤ v`, `0 < c ≤ 1`. From it and
  `masslessBoxFunction_pos` at the four basis vectors of `Space 4`:
  `integrableOn_masslessBoxFunctionIntegrand`, `masslessBoxFunction_pos_of_pos`,
  `masslessBoxFunction_le_of_le` (the function does not increase with `u` and `v`) and
  `continuousOn_masslessBoxFunction` (on `Ioi 0 ×ˢ Ioi 0`, dominated convergence), all for
  positive `u`, `v`. `masslessBoxFunction_eq_integral_Ioi_prod_Ioi`: for `0 ≤ u`, `0 ≤ v`,
  `F u v = ∫ ((1 + s.1 + s.2)(s.1 + v s.2 + u s.1 s.2))⁻¹` over `s ∈ (0, ∞)²`, from
  `lintegral_Ioi_masslessBoxFunctionIntegrand` (the integral over the first parameter).
  `FeynmanParameterOctant.lean` has `isOpen_feynmanParameterOctant` and
  `volume_feynmanParameterOctant_pos`.

What worked: a Bochner integral that is not zero is integrable (`integral_undef`), which turns
a positivity result into a convergence result. Keep everything in `∫⁻` with `ENNReal.ofReal` until the last line, so no
integrability is needed; `lintegral_lintegral_swap` wants `Measurable (Function.uncurry F)`,
which `fun_prop` proves once `measurable_scalarPropagator` is tagged. In docstrings call `X` the
integration point, as `masslessBoxIntegrand` does. Writing the combined
denominator as `D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3` makes the three one-parameter
integrals match syntactically.

## Still to do

Next steps for the box integral and the contact diagram:

- `masslessBoxIntegral (p ∘ σ) = masslessBoxIntegral p` and `contactDiagram Δ (y ∘ σ) =
  contactDiagram Δ y` for a permutation `σ` of the external points (`Equiv.prod_comp` on the
  integrands). Not needed for the symmetries of `masslessBoxFunction`, which are proved
  directly.
- Carry on from the two-parameter form of `masslessBoxFunction`: the integral over `s.1` of
  `1 / ((1 + s.1 + s.2)(s.1 + v s.2 + u s.1 s.2))` is a logarithm divided by
  `(1 + s.2)(1 + u s.2) - v s.2`, which can vanish, so treat that point with care. This is
  the route to the closed form (paper appendix B.1).
- Which pairs `(u, v)` are the cross-ratios of four distinct points (the paper writes them
  through a complex variable `ζ`, section 3.1.3, with the points in another order than ours).
  No longer needed for convergence, only to compare with the paper's closed form.
- `norm_sub_boundaryPoint_sq` (`‖X - boundaryPoint y‖ ^ 2 = X 3 ^ 2 +
  ‖(Space.slice 3 X).2 - y‖ ^ 2`) is still not stated. It was not needed for convergence.

Later steps:

- The AdS₄ Klein–Gordon equation for `bulkToBoundaryPropagator 1` with `m² L² = -2`. The
  equation is already proved for `scalarBulkToBoundaryPropagator` in any dimension
  (`laplaceBeltrami_scalarBulkToBoundaryPropagator_sub_mul_eq_zero`), and
  `bulkToBoundaryPropagator_eq_scalarBulkToBoundaryPropagator` relates the two, so this is the
  case `Δ = 1`, `d = 3` stated for `bulkToBoundaryPropagator`.
- The `Δ = 1` bulk-to-bulk propagator as a massless propagator and its image (paper section 2).
- Exchange and one-loop diagrams as integrals over `ℝ⁴` (paper sections 3 and 4).
- The closed form of `masslessBoxFunction` through the Bloch–Wigner dilogarithm (paper eq. 4.7).
- Relate `masslessBoxSecondSymanzikPolynomial` to the graph polynomial
  `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial` of the one-loop cycle with four
  edges, in dual coordinates.
