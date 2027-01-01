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

- Scalar field. `CoordinateMetric/LaplaceBeltrami.lean`: the general wave operator in the covariant
  form `laplaceBeltrami g φ p = ∑ a b, g^ab (∂_a ∂_b φ - Γ^c_ab ∂_c φ)`, which needs only
  `christoffel` (no determinant, so not the `√|g|` form), with `laplaceBeltrami_const` and
  `laplaceBeltrami_of_diagonal`. `CoordinateMetric/KleinGordonEquation.lean`: the proposition
  `KleinGordonEquation g massSq φ` (`□φ - massSq φ = 0` on the domain; the parameter is the squared
  mass because it may be negative), `kleinGordonEquation_iff_laplaceBeltrami_eq` and
  `KleinGordonEquation.unique` (the squared mass of a field that is nonzero somewhere is unique).
- `PoincareAdS/LaplaceBeltrami.lean`: `laplaceBeltrami`, its closed form `laplaceBeltrami_eq`
  (`□φ = (z²/L²)(∑ a, η_aa ∂_a ∂_a φ - (d-1)/z ∂_z φ)` for any `φ`, no smoothness needed), and
  `laplaceBeltrami_of_hasDerivAt` for a field `fun q => f (q none)` of `z` alone.
- `PoincareAdS/ScalarMassSquared.lean`: `scalarMassSquared Δ = Δ(Δ-d)/L²` (with
  `scalarMassSquared_mul_radius_sq`, `eq_scalarMassSquared_iff`, and `scalarMassSquared_sub`: `Δ`
  and `d - Δ` give the same mass) and `laplaceBeltrami_rpow` (`□ z^Δ = Δ(Δ-d)/L² z^Δ`, the field is
  `fun q => q none ^ Δ` with real `Δ`).
- `PoincareAdS/KleinGordonEquation.lean` (imports `ScalarMassSquared.lean`; results whose statement
  is about `KleinGordonEquation A.coordinateMetric` go here, not in `ScalarMassSquared.lean`):
  `kleinGordonEquation_coordinateMetric_rpow`, and the mass–dimension relation
  `kleinGordonEquation_coordinateMetric_rpow_iff`: `(□ - massSq) z^Δ = 0 ↔ Δ(Δ-d) = massSq L²`.

Next steps, in order:
1. `Δ± = d/2 ± √(d²/4 + m²L²)` as functions of the squared mass (for example
   `PoincareAdS/ScalingDimension.lean`): they are the two roots of `Δ(Δ-d) = m²L²`, that is
   `A.scalarMassSquared Δ = massSq ↔ Δ = Δ+ ∨ Δ = Δ-` when `massSq L² ≥ -d²/4`; a real root exists
   iff `massSq L² ≥ -d²/4` (Breitenlohner–Freedman bound; `Δ(Δ-d) = (Δ - d/2)² - d²/4`); `Δ+ + Δ- = d`
   (see `scalarMassSquared_sub`); they are equal exactly at the bound. A statement that `z^Δ±`
   solves the Klein–Gordon equation belongs in `PoincareAdS/KleinGordonEquation.lean` or a file
   importing it.
2. Before writing `finished` to `Status`, decide whether the direction's "near-boundary" relation
   also needs a field that depends on the boundary coordinates. From `laplaceBeltrami_eq`, for
   `φ = z^Δ h(x)`: `□φ - m²φ = z^Δ ((Δ(Δ-d)/L² - m²) h + (z²/L²) η^μν ∂_μ ∂_ν h)`, so the relation is
   the leading order as `z → 0` (McGreevy (4.36)–(4.38), where the `k² z²` term is dropped). So far
   only the exact solution `z^Δ` (no boundary dependence) is done.

Optional, not needed for the direction:
- The sign of `Λ` in `PoincareAdS/CosmologicalConstant.lean`: `cosmologicalConstant < 0 ↔ 2 ≤ card ι`
  and `cosmologicalConstant ≤ 0` (left out to keep the change near 500 lines; proof: `neg_lt_zero`,
  `div_pos_iff_of_pos_right`, then `nlinarith` for `d ≥ 2` and `simp` for `d = 0, 1`).
- `PoincareAdS.ofMinkowski n L` with `signature μ = η μ μ` on `Fin 1 ⊕ Fin n` (`d = n + 1`), the
  Lorentzian case of the general signature already covered.
