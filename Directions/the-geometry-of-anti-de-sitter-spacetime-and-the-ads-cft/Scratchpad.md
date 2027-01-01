Work is in `PhyslibFrontier/Relativity/General/PoincareAdS/`. Reference: McGreevy, arXiv:0909.0518
(ar5iv anchor `#S2`: metric (2.1), Einstein equation (2.3); `#S4.SS1`: (4.38) `Δ(Δ − d) = m²L²`,
(4.39) `Δ±`, and the Breitenlohner–Freedman bound in "Comments on Δ", item 2).

Design: coordinates are `Option ι → ℝ` (`none` is `z`, `some μ` a boundary coordinate, `d = card ι`),
with `PoincareAdS ι` holding `radius` and a `±1` `signature`. Everything is built from the general
`partialDerivative a f p = fderiv ℝ f p (Pi.single a 1)` (in `Mathematics/Calculus/`), and from the
general `GeneralRelativity.christoffel g` and `GeneralRelativity.ricciTensor g` for any
`g : CoordinateMetric ι` (components, inverse components, domain, and the inverse property; in
`Relativity/General/`), so `Γ` and `R_ab` are computed from the general formulas, not assumed.
`PoincareAdS.christoffel` and `PoincareAdS.ricciTensor` are these specialised to
`A.coordinateMetric` (built from `A.metric`, `A.inverseMetric`, domain `z > 0`). Key trick:
`Γ^c_ab = -(1/z) * christoffelCoefficient c a b` with a constant coefficient, so curvature reduces
to finite sums over `Option ι`. Files are named after their key definition and lemmas sit next to
the definition they are about (reviewers check this). Reviewers also reject general calculus or
general geometry inside the `PoincareAdS` namespace: put it in a general file.

Done:
- `Mathematics/Calculus/PartialDerivative.lean`: `partialDerivative` (+ `_const`, `_congr`,
  `_of_hasDerivAt`, `_of_eventuallyEq` for a function of one coordinate).
- `Relativity/General/CoordinateMetric/Basic.lean`: structure `CoordinateMetric`.
- `Relativity/General/CoordinateMetric/Christoffel.lean`, `RicciTensor.lean`: the general `christoffel`,
  `ricciTensor` of a `CoordinateMetric`, and `christoffel_of_diagonal` for a diagonal inverse.
- `PoincareAdS/CoordinateMetric.lean`: `PoincareAdS.coordinateMetric`.
- `PoincareAdS/Basic.lean`: structure `PoincareAdS`, `flatMetricSign`.
- `PoincareAdS/Metric.lean`: `metric` (API `metric_self`, `metric_of_ne`),
  `partialDerivative_metric`.
- `PoincareAdS/InverseMetric.lean`: `inverseMetric` (API `inverseMetric_self`, ...),
  `sum_inverseMetric_mul_metric`.
- `PoincareAdS/Christoffel.lean`: `christoffel`, closed form `christoffel_eq`,
  `partialDerivative_christoffel`, and simp lemmas for every case of `christoffelCoefficient`
  (use these rather than unfolding it; `christoffel_eq` is proved by splitting on the indices).
- `PoincareAdS/RicciTensor.lean`: `ricciTensor`, `ricciCoefficient`, `ricciTensor_eq`
  (`R_ab = -(d/L²) g_ab` for every point with `z > 0`).

Next steps, in order:
1. `ScalarCurvature.lean`: `scalarCurvature p = ∑ a b, g^ab R_ab`, equal to `-d(d+1)/L²`. Proof idea:
   `R_ab = k g_ba`, so `∑_b g^ab R_ab = k ∑_b g^ab g_ba = k` by `sum_inverseMetric_mul_metric`,
   then sum over `Option ι` (card `d + 1`). Needs `metric_comm` (symmetry of `metric`).
2. `EinsteinEquation.lean`: `einsteinTensor = ricciTensor - 1/2 * scalarCurvature * metric`
   (equals `d(d-1)/(2L²) * metric`), `cosmologicalConstant = -d(d-1)/(2L²)`, the vacuum equation
   `G_ab + Λ g_ab = 0`, uniqueness of `Λ` (test at `a = b = none`, where `g ≠ 0`), `Λ < 0` for
   `d ≥ 2`. Also `PoincareAdS.ofMinkowski n L` with `signature μ = η μ μ` on `Fin 1 ⊕ Fin n`
   (`d = n + 1`, so `R = -(n+1)(n+2)/L²`).
3. Scalar field: the Laplace–Beltrami operator `□φ = (1/√|g|) ∂_a(√|g| g^ab ∂_b φ)` with
   `√|g| = (L/z)^(d+1)`, so `□φ = (z²/L²)(φ_zz - (d-1)/z φ_z + η^μν φ_μν)`; then `□ z^Δ = Δ(Δ-d)/L² z^Δ`,
   so `(□ - m²) z^Δ = 0 ↔ Δ(Δ-d) = m²L²`. Put it in `Relativity/General/PoincareAdS/` (for example
   `ScalarField.lean`) or under `QuantumFieldTheory/`.
4. `Δ± = d/2 ± √(d²/4 + m²L²)` are the two roots of `Δ(Δ-d) = m²L²`, and they are real iff
   `m²L² ≥ -d²/4` (Breitenlohner–Freedman bound), equal at the bound. Then write `finished` to `Status`.
