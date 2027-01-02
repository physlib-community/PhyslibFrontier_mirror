# Witten diagrams: notes

## Done

All files are in `QFT/EuclideanAdS/`, beside the AdS₄ files of another direction.

- A bulk point is a pair `p = (z, x) : ℝ × Space d` everywhere, and the Laplacian on the boundary
  is Physlib's `Space.laplacian`.
- `Basic.lean` (shared with the AdS₄ files): `EuclideanAdS d` (the radius).
- `LaplaceBeltrami.lean`: `laplaceBeltrami` on fields of `p` and its expanded form.
- `Inversion.lean`: the bulk inversion `(z, x) / (z² + ‖x‖²)` and that it is
  `EuclideanGeometry.inversion 0 1` on the boundary. It is an involution of all of `ℝ × Space d`
  (`inversion_inversion`, with `inversion 0 = 0`), inverts `z² + ‖x‖²`, keeps `0 < z`
  (`inversion_fst_pos_iff`), is measurable (`measurableEmbedding_inversion`), and at `z > 0` has
  derivative `hasFDerivAt_inversion` with Jacobian determinant `det_fderiv_inversion`.
- `ScalarBulkToBoundaryPropagator.lean`: the unnormalised propagator
  `EuclideanAdS.scalarBulkToBoundaryPropagator`, its Klein–Gordon equation for
  `massSq * radius² = Δ(Δ − d)`, and covariance under boundary translations, rotations, dilations
  and inversion. `scalarBulkToBoundaryPropagator_zero_inversion`: the propagator from the origin
  at `inversion p` is `z ^ Δ`, the propagator from the boundary point at infinity.
- `VolumeMeasure.lean`: `EuclideanAdS.volumeMeasure`, the measure `(radius/z)^(d+1) dz dx` on
  `z > 0` as a `withDensity` of the restricted Lebesgue measure. Integrals against it as weighted
  integrals over the half space, `0 < z` almost everywhere, and `MeasurePreserving` for boundary
  translations, rotations, dilations and the inversion
  (`measurePreserving_volumeMeasure_inversion`, `integral_comp_inversion_volumeMeasure`).
- `ThreePointWittenDiagram.lean`: `EuclideanAdS.threePointWittenDiagram A Δ y`, the integral of
  three propagators against `A.volumeMeasure` with `Δ y : Fin 3 → _`, without the coupling. It is
  nonnegative, symmetric under permuting the three operators, depends only on the separations,
  is invariant under boundary rotations and has weight `-∑ i, Δ i` under dilations. Under the
  inversion of the boundary points in the sphere of centre `c` and radius `R`, none of them at
  `c`, it picks up `∏ i, ((dist (y i) c / R) ^ 2) ^ Δ i` (`threePointWittenDiagram_inversion`).
- `ThreePointWittenDiagramAtInfinity.lean`: `EuclideanAdS.threePointWittenDiagramAtInfinity A Δ y₀
  y₁`, the integral of `K_(Δ 0)(y₀) K_(Δ 1)(y₁) z ^ Δ 2` against `A.volumeMeasure`: the diagram
  with its third operator at infinity. It is symmetric under exchanging the two finite operators,
  translation and rotation invariant, and has weight `Δ 2 − Δ 0 − Δ 1` under dilations. So for
  `y₀ ≠ y₁` and any unit vector `u` it is `dist y₀ y₁ ^ (Δ 2 − Δ 0 − Δ 1)` times its value at
  `(u, 0)` (`threePointWittenDiagramAtInfinity_eq_dist_rpow_mul`).
- The conformal three-point form, equations (20), (21) and (24) of Freedman et al., in
  `ThreePointWittenDiagram.lean` (which now imports the file above). For `y 2 = 0` the diagram is
  `(‖y 0‖²) ^ (-Δ 0) (‖y 1‖²) ^ (-Δ 1)` times the diagram at infinity at the inverted points
  (`threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_inversion`, using the new
  `scalarBulkToBoundaryPropagator_apply_inversion`). For three distinct points and a unit vector
  `u`, `threePointWittenDiagram_eq_div_dist_rpow` gives the diagram as
  `threePointWittenDiagramAtInfinity Δ u 0` divided by the three powers of the separations.
- Schwinger parametrisation of the diagram at infinity, the first step towards the coefficient.
  `ScalarBulkToBoundarySchwingerKernel.lean`: the kernel
  `z ^ Δ s ^ (Δ − 1) exp (−s (z² + ‖x − y‖²))`, whose integral over `s > 0` is `Γ(Δ)` times the
  propagator (`integral_scalarBulkToBoundarySchwingerKernel`, for `Δ > 0`, `z > 0`).
  `ThreePointSchwingerIntegrand.lean`: `EuclideanAdS.threePointSchwingerIntegrand Δ s t`, which is
  `s ^ (Δ 0 − 1) t ^ (Δ 1 − 1) (s + t) ^ (−(Δ 0 + Δ 1 + Δ 2)/2) exp (−s t/(s + t))`. For
  `0 < Δ 0`, `0 < Δ 1`, `d < Δ 0 + Δ 1 + Δ 2` and `‖u‖ = 1`, with
  `C = radius ^ (d + 1) π ^ (d/2) / 2 * Γ((Δ 0 + Δ 1 + Δ 2 − d)/2)`:
  - `integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi` (in the kernel's file, with
    real `Δ₀ Δ₁ Δ₂`): at a bulk point with `z > 0`, the integral over `s, t > 0` of the two
    kernels (from any `y₀`, `y₁`) times `z ^ Δ₂` is `Γ(Δ₀) Γ(Δ₁)` times the two propagators
    times `z ^ Δ₂`, the diagram's integrand.
  - `integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure`: the bulk integral of the two
    kernels times `z ^ Δ 2`, at fixed `s, t > 0`, is `C * threePointSchwingerIntegrand Δ s t`.
  - Both integrals are positive (the same names with `_pos`). The positivity of the constants
    and of the integrands is used only there; later proofs take nonnegativity and integrability
    (`Integrable.of_integral_ne_zero`) from these two lemmas.
  - `lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand`:
    the lower integral over anti-de Sitter space of `ofReal (Γ(Δ 0) Γ(Δ 1) * integrand)` of the
    diagram equals the lower integral over `Ioi 0 ×ˢ Ioi 0` of
    `ofReal (C * threePointSchwingerIntegrand Δ q.1 q.2)`. The constants are inside `ofReal`.
  - `threePointWittenDiagramAtInfinity_eq_integral_threePointSchwingerIntegrand`: the same for
    the real integrals, `Γ(Δ 0) Γ(Δ 1) * threePointWittenDiagramAtInfinity Δ u 0 = C * ∫ ...`,
    true also when both diverge.
- Supporting API: `SFinite A.volumeMeasure`, `measurable_scalarBulkToBoundaryPropagator`,
  `threePointWittenDiagramAtInfinity_eq` (use it to rewrite the diagram as its integral), and in
  `Mathematics/ForMathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean` the integral
  of a product of two Gaussians with different centres.

## Notes

- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean` (another direction) defines
  `EuclideanAdS.bulkToBoundaryPropagator` for AdS₄ on `Space 4`. The general-dimension one is named
  `scalarBulkToBoundaryPropagator` to avoid the clash. Relating the two at `d = 3`, radius 1
  (through `Space.slice`) is a possible small step.
- `measurePreserving_volumeMeasure_of_smul_map_volume` is the tool for invariance of the volume
  measure under a map that rescales Lebesgue measure by a constant. The inversion, whose Jacobian
  is not constant, goes through `lintegral_image_eq_lintegral_abs_det_fderiv_mul` instead. That
  lemma needs `IsAddHaarMeasure`, found only after `rw [Measure.volume_eq_prod]`.
- `ℝ × Space d` has the sup norm, not an inner product, so Mathlib's
  `EuclideanGeometry.hasFDerivAt_inversion` does not apply to the bulk inversion. Its derivative
  is written as `q⁻¹ • (id − (2/q) • φ.smulRight p)` and its determinant comes from
  `LinearMap.transvection.det`.
- `EuclideanGeometry.inversion` on `Space d` uses the torsor over `EuclideanSpace ℝ (Fin d)`;
  `ext j` and `simp only` with `Space.vadd_apply`, `Space.vsub_apply` turn it into coordinates.
- The dilation covariance of the propagator needs `0 ≤ z`, and the inversion covariance `0 < z`,
  so proofs about the diagram use `ae_volumeMeasure_pos` with `integral_congr_ae`.
- All diagram lemmas so far hold whether or not the integral converges (Lean's integral is zero
  when it diverges). This includes the conformal form.
- `Submodule.reflection_sub` gives a linear isometry taking one vector to another of the same
  norm; this is how the dependence on the unit vector `u` is removed, with no case on `d`.
- Products of real powers of distances: rewrite every power with `Real.rpow_def_of_pos`, push
  `Real.log` through, join the exponentials with `Real.exp_add` and finish with `ring`.
- Integrals of nonnegative integrands: work with lower Lebesgue integrals of `ENNReal.ofReal`,
  where Tonelli (`lintegral_lintegral_swap`) needs only measurability (`fun_prop`, after
  `simp only [Function.uncurry_def]`). To turn a real integral with a known positive value into
  a lower integral, use `ofReal_integral_eq_lintegral_ofReal` with integrability from
  `Integrable.of_integral_ne_zero`. `setIntegral_prod_mul` and `integral_comp_mul_left_Ioi` hold
  with no integrability hypothesis; give `setIntegral_prod_mul` its two functions explicitly.
- Real powers of a negative base can be negative, so nonnegativity of the Schwinger kernel and
  integrand needs `0 ≤ s`; restrict to `Ioi 0` before splitting `ENNReal.ofReal` of a product.

## Plan for the coefficient (Schwinger parameters)

Write `a = Δ 0`, `b = Δ 1`, `e = Δ 2`. The first step, the reduction of the diagram at infinity
to the integral of `threePointSchwingerIntegrand` over `s, t > 0`, is done (see Done). Left:

1. Evaluate `∫⁻ q in Ioi 0 ×ˢ Ioi 0, ofReal (threePointSchwingerIntegrand Δ q.1 q.2)` as
   `ofReal (Γ((a+b−e)/2) Γ((a+e−b)/2) Γ((b+e−a)/2) / Γ(e))`, for `e < a + b`, `b < a + e`,
   `a < b + e`. A route with only linear substitutions and Gamma integrals: iterate the integral
   (`Measure.volume_eq_prod`, `← Measure.prod_restrict`, `lintegral_prod`); for fixed `s`
   substitute `t = s r` (a lower-integral version of `integral_comp_mul_left_Ioi` is needed, from
   `Real.map_volume_mul_left`); exchange `s` and `r`; the `s` integral is
   `Γ(g) ((1 + r)/r) ^ g` with `g = (a+b−e)/2`; what is left is the Beta integral
   `∫ r ^ (q − 1) (1 + r) ^ (−e)` over `r > 0` with `q = (b+e−a)/2`. Prove it by writing
   `Γ(e) (1 + r) ^ (−e)` as `∫ v ^ (e − 1) exp (−v (1 + r))` and exchanging `r` and `v`. The
   Beta integral is general mathematics and could go in `Mathematics/ForMathlib`.
2. Conclude from `lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand`
   (pull the constants out with `ENNReal.ofReal_mul` and `lintegral_const_mul'`):
   integrability of the integrand of the diagram at infinity
   (`lintegral_ofReal_ne_top_iff_integrable`), and its value
   `radius ^ (d+1) π ^ (d/2) / 2 * Γ((a+b−e)/2) Γ((a+e−b)/2) Γ((b+e−a)/2) Γ((a+b+e−d)/2) /
   (Γ(a) Γ(b) Γ(e))`, which is equation (23) of Freedman et al. with their
   `a = Δ 0 + Δ 1 + Δ 2 − d − 1`, `b = Δ 0`, `c = Δ 1`. A definition for this coefficient could
   come with this step. Then `threePointWittenDiagram_eq_div_dist_rpow` gives the full
   three-point function, equation (25) up to the normalisation of the propagators.
3. Convergence of the three-point diagram itself at three distinct points. Integrability is not
   yet carried between the diagram and the diagram at infinity: the lemmas relating them are
   about the values only, and `MeasurePreserving.integrable_comp` with the same maps would
   carry it.
4. Optional: the diagram at infinity as the limit of `‖y 2‖ ^ (2 Δ 2)` times the diagram as
   `y 2` goes to infinity (needs convergence, dominated convergence).
