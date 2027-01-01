# Witten diagrams and flat-space Feynman integrals: scratchpad

Reference: Heckelbacher, Sachs, Skvortsov, Vanhove, arXiv:2201.09626
(`heckelbacher_sachs_skvortsov_vanhove_2022`). The contact diagram is section 4.1.1.

## Done

The `Δ = 1` four-point contact diagram is half the massless box integral. The files live in
`QFT/EuclideanAdS/` (namespace `EuclideanAdS`), named after the key definition of its `Basic.lean`,
the bulk and boundary of Euclidean AdS₄. Put further AdS objects (propagators, diagrams) there.

- `QFT/EuclideanAdS/Basic.lean`: the bulk is `X 3 > 0` in `Space 4`, the boundary is `Space 3`
  (`boundaryPoint`, with `mem_range_boundaryPoint_iff` and `volume_range_boundaryPoint`).
- `QFT/EuclideanAdS/BoundaryReflection.lean`: `boundaryReflection` and the method of images
  for integrals.
- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean`: `bulkToBoundaryPropagator Δ`.
- `QFT/EuclideanAdS/ContactDiagram.lean`: `contactDiagramIntegrand Δ` and `contactDiagram Δ`
  (no coupling factor `-λ`), equal to half the box for `Δ = 1`.
- `QFT/PerturbationTheory/ScalarPropagator/MasslessBoxIntegral.lean`: `masslessBoxIntegral`, with
  `masslessBoxIntegrand_eq_prod_inv` and invariance under isometries fixing the external points
  (use these rather than unfolding the integrand).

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
  `contactDiagramIntegrand_one_eq_masslessBoxIntegrand`, using `boundaryPoint_injective` (from
  `Space.slice`) and `norm_sub_boundaryPoint_sq` (`‖X - boundaryPoint y‖ ^ 2 = X 3 ^ 2 +
  ‖(Space.slice 3 X).2 - y‖ ^ 2`, also needed for the Klein–Gordon step).

Next step B (about 450 lines; it was proved once on this plan, but left out for size):

1. Feynman parameters with the last weight fixed to one, on `(0, ∞)³`:
   `∏ 1/Dᵢ = 6 ∫ (∑ aᵢDᵢ)⁻⁴`, by three one-variable integrals
   `∫₀^∞ (a x + b)^{-(n+2)} = 1/((n+1) a b^{n+1})` with `lintegral` (inline this calculus fact).
   Name the file after the region of integration.
2. Complete the square: `∑ aᵢ‖X - pᵢ‖² = A‖X - c‖² + Q/A`, then the `d = 4`, `n = 4` master
   integral (`integral_scalarPropagator_pow_eq_dimensionalMasterIntegral`) gives
   `masslessBoxIntegral p = π² ∫ Q⁻²`, with `Q` the second Symanzik polynomial (name it
   `masslessBoxSecondSymanzikPolynomial`, give it its own file and a `fun_prop` measurability
   lemma). State propagator lemmas with `scalarPropagator`.
3. Cross-ratios `u = x₁₂²x₃₄²/(x₁₃²x₂₄²)`, `v = x₁₄²x₂₃²/(x₁₃²x₂₄²)` (own file, document them
   in the code's numbering from `p 0`). Rescale the three parameters by `x₂₄²/x₁₂²`,
   `x₁₄²/x₁₂²`, `x₁₄²/x₁₃²` to get `box = Φ(u, v)/(x₁₃²x₂₄²)`, where
   `Φ = π² ∫ (t₁t₂ + t₁t₃ + t₁ + t₂ + v t₂t₃ + u t₃)⁻²` (own file).
4. State both results for `contactDiagram 1`.

Later steps:

- The AdS₄ Klein–Gordon equation for `bulkToBoundaryPropagator 1` with `m² L² = -2`.
- The `Δ = 1` bulk-to-bulk propagator as a massless propagator and its image (paper section 2).
- Exchange and one-loop diagrams as integrals over `ℝ⁴` (paper sections 3 and 4).
- The closed form of `Φ` through the Bloch–Wigner dilogarithm (paper eq. 4.7).
