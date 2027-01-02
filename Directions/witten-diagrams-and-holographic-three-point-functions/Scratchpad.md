# Witten diagrams: notes

## Done

All files are in `QFT/EuclideanAdS/`, beside the AdS₄ files of another direction.

- A bulk point is a pair `p = (z, x) : ℝ × Space d` everywhere, and the Laplacian on the boundary
  is Physlib's `Space.laplacian`.
- `Basic.lean` (shared with the AdS₄ files): `EuclideanAdS d` (the radius).
- `LaplaceBeltrami.lean`: `laplaceBeltrami` on fields of `p` and its expanded form.
- `Inversion.lean`: the bulk inversion `(z, x) / (z² + ‖x‖²)` and that it is
  `EuclideanGeometry.inversion 0 1` on the boundary.
- `ScalarBulkToBoundaryPropagator.lean`: the unnormalised propagator
  `EuclideanAdS.scalarBulkToBoundaryPropagator`, its Klein–Gordon equation for
  `massSq * radius² = Δ(Δ − d)`, and covariance under boundary translations, rotations, dilations
  and inversion.
- `VolumeMeasure.lean`: `EuclideanAdS.volumeMeasure`, the measure `(radius/z)^(d+1) dz dx` on
  `z > 0` as a `withDensity` of the restricted Lebesgue measure. Integrals against it as weighted
  integrals over the half space, `0 < z` almost everywhere, and `MeasurePreserving` for boundary
  translations, rotations and dilations.
- `ThreePointWittenDiagram.lean`: `EuclideanAdS.threePointWittenDiagram A Δ y`, the integral of
  three propagators against `A.volumeMeasure` with `Δ y : Fin 3 → _`, without the coupling. It is
  nonnegative, symmetric under permuting the three operators, depends only on the separations,
  is invariant under boundary rotations and has weight `-∑ i, Δ i` under dilations.

## Notes

- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean` (another direction) defines
  `EuclideanAdS.bulkToBoundaryPropagator` for AdS₄ on `Space 4`. The general-dimension one is named
  `scalarBulkToBoundaryPropagator` to avoid the clash. Relating the two at `d = 3`, radius 1
  (through `Space.slice`) is a possible small step.
- `measurePreserving_volumeMeasure_of_smul_map_volume` is the tool for invariance of the volume measure under
  a map that rescales Lebesgue measure by a constant. The inversion has a Jacobian that is not
  constant, so it needs `MeasureTheory.Measure.map_withDensity_abs_det_fderiv_eq_addHaar` (or
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul`) instead.
- The dilation covariance of the propagator needs `0 ≤ z`, so proofs about the diagram use
  `ae_volumeMeasure_pos` with `integral_congr_ae`.
- All diagram lemmas so far hold whether or not the integral converges (Lean's integral is zero
  when it diverges).

## Next

1. `EuclideanAdS.inversion` is an involution (case split on `z² + ‖x‖² = 0`) and maps `z > 0` to
   itself; the volume measure is invariant under it. Then covariance of the diagram under
   inversion, and the conformal three-point form in the boundary separations
   (equation (20) of Freedman et al.).
2. Convergence of the three-point integral (the condition on `Δ₁, Δ₂, Δ₃`), using
   `integral_volumeMeasure` to reduce to an integral over `z > 0`.
3. The coefficient in Gamma functions, equation (25) of Freedman et al. (Feynman or Schwinger
   parameters; see `QFT/PerturbationTheory/SchwingerKernel.lean`).
