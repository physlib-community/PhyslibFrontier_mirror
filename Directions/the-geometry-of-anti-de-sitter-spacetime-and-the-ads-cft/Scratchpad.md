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

- `CoordinateMetric/Basic.lean` now has the field `components_comm` (the metric is symmetric on
  its domain); `PoincareAdS.metric_comm` provides it. `mem_coordinateMetric_domain` turns
  `p ∈ A.coordinateMetric.domain` into `0 < p none`, and `ricciTensor_coordinateMetric_eq` restates
  `ricciTensor_eq` for the general `GeneralRelativity.ricciTensor A.coordinateMetric`.
- `CoordinateMetric/ScalarCurvature.lean`, `EinsteinTensor.lean`, `VacuumEinsteinEquation.lean`: the
  general `scalarCurvature g p = ∑ a b, g^ab R_ab`, `einsteinTensor g = R_ab - ½ R g_ab` and the
  proposition `VacuumEinsteinEquation g Λ` (`G_ab + Λ g_ab = 0` on the domain). For an Einstein
  space (`R_ab = k g_ab`): `R = k n`, `G_ab = (1 - n/2) k g_ab`, and the vacuum equation holds with
  `Λ = (n/2 - 1) k`. `VacuumEinsteinEquation.unique`: `Λ` is unique.
- `PoincareAdS/ScalarCurvature.lean`: `scalarCurvature_eq` (`R = -d(d+1)/L²`).
- `PoincareAdS/EinsteinTensor.lean`: `einsteinTensor_eq` (`G_ab = d(d-1)/(2L²) g_ab`).
- `PoincareAdS/CosmologicalConstant.lean`: `cosmologicalConstant = -d(d-1)/(2L²)`,
  `vacuumEinsteinEquation_coordinateMetric` (and `_iff`: only this `Λ`),
  `einsteinTensor_add_cosmologicalConstant_mul_metric_eq_zero`.
- Conventions to keep: a file overview must open with the physics of its key quantity (what it measures,
  where it enters the Einstein equation), never with how the definition is wired in Lean. A lemma
  stating `... = 0` is named `..._eq_zero`.

Next steps, in order:
1. Scalar field: the Laplace–Beltrami operator `□φ = (1/√|g|) ∂_a(√|g| g^ab ∂_b φ)` with
   `√|g| = (L/z)^(d+1)`, so `□φ = (z²/L²)(φ_zz - (d-1)/z φ_z + η^μν φ_μν)`; then `□ z^Δ = Δ(Δ-d)/L² z^Δ`,
   so `(□ - m²) z^Δ = 0 ↔ Δ(Δ-d) = m²L²`. Put it in `Relativity/General/PoincareAdS/` (for example
   `ScalarField.lean`) or under `QuantumFieldTheory/`. As for the curvature, a general operator for
   any `CoordinateMetric` should go in a general file, with the anti-de Sitter value beside it.
2. `Δ± = d/2 ± √(d²/4 + m²L²)` are the two roots of `Δ(Δ-d) = m²L²`, and they are real iff
   `m²L² ≥ -d²/4` (Breitenlohner–Freedman bound), equal at the bound. Then write `finished` to `Status`.

Optional, not needed for the direction:
- The sign of `Λ` in `PoincareAdS/CosmologicalConstant.lean`: `cosmologicalConstant < 0 ↔ 2 ≤ card ι`
  and `cosmologicalConstant ≤ 0` (left out to keep the change near 500 lines; proof: `neg_lt_zero`,
  `div_pos_iff_of_pos_right`, then `nlinarith` for `d ≥ 2` and `simp` for `d = 0, 1`).
- `PoincareAdS.ofMinkowski n L` with `signature μ = η μ μ` on `Fin 1 ⊕ Fin n` (`d = n + 1`), the
  Lorentzian case of the general signature already covered.
