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

## Notes

- `QFT/EuclideanAdS/BulkToBoundaryPropagator.lean` (another direction) defines
  `EuclideanAdS.bulkToBoundaryPropagator` for AdS₄ on `Space 4`. The general-dimension one is named
  `scalarBulkToBoundaryPropagator` to avoid the clash. Relating the two at `d = 3`, radius 1
  (through `Space.slice`) is a possible small step.

## Next

1. `QFT/EuclideanAdS/ThreePointWittenDiagram.lean`: the volume element
   `(radius/z)^(d+1)`, the integral of three propagators over `Ioi 0 ×ˢ univ` in
   `ℝ × Space d`, and its translation, rotation and dilation covariance.
   Translations and rotations: `MeasurePreserving.integral_comp` with `Prod.map id _`.
   Dilations: `Measure.setIntegral_comp_smul_of_pos` (`IsAddHaarMeasure` needs
   `Measure.volume_eq_prod` first).
2. `EuclideanAdS.inversion` is an involution (case split on `z² + ‖x‖² = 0`), and the volume measure
   is invariant under it, then
   covariance of the diagram and the conformal three-point form in the boundary separations.
3. Convergence of the three-point integral (the condition on `Δ₁, Δ₂, Δ₃`).
4. The coefficient in Gamma functions (Feynman or Schwinger parameters; see
   `QFT/PerturbationTheory/SchwingerKernel.lean`).
