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
  when it diverges).

## Next

1. The conformal three-point form in the boundary separations, equation (20) of Freedman et al.
   Plan: a new definition (own file) for the diagram with the third operator at infinity,
   `∫ K_Δ₀(a) K_Δ₁(b) z ^ Δ₂` against `volumeMeasure`. It is translation and rotation invariant
   and has weight `Δ₂ − Δ₀ − Δ₁` under dilations (same proofs as for the diagram), so it equals
   `‖a − b‖ ^ (Δ₂ − Δ₀ − Δ₁)` times its value at a unit separation (two unit vectors are related
   by a reflection, Mathlib's `reflection_sub`). Then for `y 2 = 0` the diagram is
   `‖y 0‖ ^ (-2Δ₀) ‖y 1‖ ^ (-2Δ₁)` times this at the inverted points, by
   `integral_comp_inversion_volumeMeasure`, `scalarBulkToBoundaryPropagator_inversion` and
   `scalarBulkToBoundaryPropagator_zero_inversion` (equation (21)). Finish with
   `threePointWittenDiagram_sub_apply` and `EuclideanGeometry.dist_inversion_inversion`.
2. Convergence of the three-point integral (the condition on `Δ₁, Δ₂, Δ₃`), using
   `integral_volumeMeasure` to reduce to an integral over `z > 0`.
3. The coefficient in Gamma functions, equation (25) of Freedman et al. (Feynman or Schwinger
   parameters; see `QFT/PerturbationTheory/SchwingerKernel.lean`).
