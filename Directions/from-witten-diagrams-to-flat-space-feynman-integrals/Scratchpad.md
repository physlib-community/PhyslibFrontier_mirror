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

What worked: keep everything in `∫⁻` with `ENNReal.ofReal` until the last line, so no
integrability is needed; `lintegral_lintegral_swap` wants `Measurable (Function.uncurry F)`,
which `fun_prop` proves once `measurable_scalarPropagator` is tagged. In docstrings call `X` the
integration point, as `masslessBoxIntegrand` does. Writing the combined
denominator as `D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3` makes the three one-parameter
integrals match syntactically.

## Still to do

Next step A (about 150 lines; it was proved once, and left out to keep the first change small),
the convergence for distinct external points:

- Put `integrableOn_scalarPropagator_norm_sub_sq_ball` (`IntegrableOn (fun X => scalarPropagator
  (‖X - c‖ ^ 2)) (ball c δ)`) in `ScalarPropagator/Basic.lean`: it is
  `integrableOn_ball_of_norm_le_rpow` with `α = 2` on `Space 4`, moved to `c` by
  `measurePreserving_sub_right`.
- Near the points `j` the box integrand is at most `(δ ^ 6)⁻¹ * scalarPropagator (‖X - p j‖ ^ 2)`
  for `2δ` at most the separation. Away from them it is at most `C ^ 8 * (1 + ‖X‖) ^ (-8)`, with
  `C = 1 + (1 + ∑ ‖p i‖) / δ`, integrable by `integrable_one_add_norm`. Inline the choice of `δ`
  from `Finset.exists_min_image` on `offDiag`.
- Then `integrable_masslessBoxIntegrand`, and the corollary
  `IntegrableOn (contactDiagramIntegrand 1 y) upperHalfSpace` from
  `contactDiagramIntegrand_one_eq_masslessBoxIntegrand`, using `boundaryPoint_injective` and
  `norm_sub_boundaryPoint_sq` (`‖X - boundaryPoint y‖ ^ 2 = X 3 ^ 2 +
  ‖(Space.slice 3 X).2 - y‖ ^ 2`, also needed for the Klein–Gordon step).
- With it, `0 < masslessBoxIntegral p`, hence `0 < masslessBoxFunction u v` at the cross-ratios
  of four distinct points (only `masslessBoxFunction_nonneg` is proved so far).

Next step B (symmetries of the box function; not started):

- `masslessBoxIntegral (p ∘ σ) = masslessBoxIntegral p` for a permutation `σ` of the external
  points (`Equiv.prod_comp` on the integrand). With
  `masslessBoxIntegral_eq_masslessBoxFunction_div` this gives, at the cross-ratios of four
  distinct points, `masslessBoxFunction u v = masslessBoxFunction v u` (exchange `p 1` and
  `p 3`) and `masslessBoxFunction u v = masslessBoxFunction (1/u) (v/u) / u` (exchange `p 1`
  and `p 2`).
- Which pairs `(u, v)` are cross-ratios of four points. The paper writes its cross-ratios
  through a complex variable `ζ` (section 3.1.3), with the points in another order than ours.

Later steps:

- The AdS₄ Klein–Gordon equation for `bulkToBoundaryPropagator 1` with `m² L² = -2`.
- The `Δ = 1` bulk-to-bulk propagator as a massless propagator and its image (paper section 2).
- Exchange and one-loop diagrams as integrals over `ℝ⁴` (paper sections 3 and 4).
- The closed form of `masslessBoxFunction` through the Bloch–Wigner dilogarithm (paper eq. 4.7).
- Relate `masslessBoxSecondSymanzikPolynomial` to the graph polynomial
  `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial` of the one-loop cycle with four
  edges, in dual coordinates.
