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
- `PoincareAdS/KleinGordonEquation.lean` (results whose statement is about
  `KleinGordonEquation A.coordinateMetric` go here, not in `ScalarMassSquared.lean`):
  `kleinGordonEquation_coordinateMetric_rpow`, and the mass–dimension relation
  `kleinGordonEquation_coordinateMetric_rpow_iff`: `(□ - massSq) z^Δ = 0 ↔ Δ(Δ-d) = massSq L²`.

- Scaling dimensions and the Breitenlohner–Freedman bound, one key definition per file, each
  importing the previous one (all need only `[Fintype ι]`, no `DecidableEq`):
  - `PoincareAdS/BreitenlohnerFreedmanBound.lean`: `breitenlohnerFreedmanBound = -d²/(4L²)` with
    `breitenlohnerFreedmanBound_le_iff` (`bound ≤ massSq ↔ -d²/4 ≤ massSq L²`), the completed square
    `scalarMassSquared_sub_breitenlohnerFreedmanBound` (`m²(Δ) - bound = (Δ - d/2)²/L²`),
    `breitenlohnerFreedmanBound_le_scalarMassSquared`, equality iff `Δ = d/2`, and
    `exists_scalarMassSquared_eq_iff`: a real `Δ` with squared mass `massSq` exists iff
    `bound ≤ massSq`. This is how "`Δ±` are real exactly when `m²L² ≥ -d²/4`" is stated, because
    `Real.sqrt` of a negative number is `0` in Lean, so `Δ±` themselves are always real numbers.
  - `PoincareAdS/ScalingDimensionPlus.lean`: `scalingDimensionPlus massSq = d/2 + √(d²/4 + massSq L²)`
    (value `d/2` below the bound), `≥ d/2`, `scalarMassSquared_scalingDimensionPlus` (needs the
    bound), its inverse `scalingDimensionPlus_scalarMassSquared` for `Δ ≥ d/2`, values at `0` (`d`)
    and at the bound (`d/2`).
  - `PoincareAdS/ScalingDimensionMinus.lean`: `scalingDimensionMinus`, the same API, `Δ+ + Δ- = d`,
    `scalarMassSquared_eq_iff_of_breitenlohnerFreedmanBound_le` (`Δ±` are the only roots) and
    `scalingDimensionPlus_eq_scalingDimensionMinus_iff` (equal exactly at the bound).
  - `PoincareAdS/KleinGordonEquation.lean` (now imports `ScalingDimensionMinus.lean`): `z^Δ±` solve
    the Klein–Gordon equation, they are the only solutions of the form `z^Δ`, and such a solution
    exists iff `bound ≤ massSq` (`exists_kleinGordonEquation_coordinateMetric_rpow_iff`).

- The near-boundary scaling relation, for a field that depends on all the coordinates (the last
  piece of the direction). A field near the boundary is written `z^Δ ψ`, with `ψ` any field that is
  twice continuously differentiable at a boundary point `p` (`p none = 0`, `ContDiffAt ℝ 2 ψ p`).
  This covers the separated field `z^Δ h(x)` and a plane wave in the boundary coordinates.
  - `Mathematics/Calculus/PartialDerivative.lean`: `partialDerivative_add`, `partialDerivative_mul`,
    `partialDerivative_partialDerivative_mul` (second derivatives of a product) and
    `ContDiffAt.partialDerivative` (one order of smoothness less).
  - `CoordinateMetric/LaplaceBeltrami.lean`: `laplaceBeltrami_congr` (depends only on the field near
    the point) and the Leibniz rule `laplaceBeltrami_mul`:
    `□(φψ) = (□φ)ψ + φ□ψ + ∑ a b, g^ab (∂_a φ ∂_b ψ + ∂_b φ ∂_a ψ)` (the inverse metric is not
    assumed symmetric, so both cross terms are kept).
  - `PoincareAdS/LaplaceBeltrami.lean`: `laplaceBeltrami_congr` and `laplaceBeltrami_mul` with the
    cross term `2 (z²/L²) ∑ a, η_aa ∂_a φ ∂_a ψ`.
  - `PoincareAdS/ScalarMassSquared.lean`: `laplaceBeltrami_rpow_mul`, for `z > 0`:
    `□(z^Δ ψ) = z^Δ (m²(Δ) ψ + (2Δ - d + 1) z/L² ∂_z ψ + z²/L² ∑ a, η_aa ∂_a ∂_a ψ)`, and
    `tendsto_laplaceBeltrami_rpow_mul_sub_div`
    (`(□ - massSq)(z^Δ ψ) / z^Δ → (m²(Δ) - massSq) ψ(p)` along `𝓝[domain] p`). The limit lemma
    sits here and not in `KleinGordonEquation.lean` because its statement does not mention
    `KleinGordonEquation` (reviewers check this).
  - `PoincareAdS/CoordinateMetric.lean`: `isOpen_coordinateMetric_domain` and
    `mem_closure_coordinateMetric_domain` (a point with `z = 0` is a limit of points with `z > 0`,
    so limits towards the boundary are unique).
  - `PoincareAdS/KleinGordonEquation.lean`, section C: for a solution `φ` of the Klein–Gordon
    equation that equals `z^Δ ψ` near `p` inside the domain, with `ψ p ≠ 0`: `scalarMassSquared_eq_of_kleinGordonEquation_coordinateMetric`,
    `mul_sub_card_eq_of_kleinGordonEquation_coordinateMetric` (`Δ(Δ - d) = massSq L²`),
    `breitenlohnerFreedmanBound_le_of_kleinGordonEquation_coordinateMetric` and
    `eq_scalingDimensionPlus_or_eq_scalingDimensionMinus_of_kleinGordonEquation_coordinateMetric`.

Status: finished. The direction was checked sentence by sentence against the library:
- metric `ds² = (L²/z²)(dz² + η_μν dx^μ dx^ν)`: `PoincareAdS`, `PoincareAdS.metric`;
- `R_μν = -(d/L²) g_μν`: `ricciTensor_eq`; `R = -d(d+1)/L²`: `scalarCurvature_eq`;
- vacuum Einstein equations with `Λ = -d(d-1)/(2L²)`: `cosmologicalConstant`,
  `vacuumEinsteinEquation_coordinateMetric` (and `_iff`);
- near-boundary relation `Δ(Δ - d) = m²L²` for a solution of `(□ - m²)φ = 0`:
  `mul_sub_card_eq_of_kleinGordonEquation_coordinateMetric`, and for the exact solution `z^Δ`
  `kleinGordonEquation_coordinateMetric_rpow_iff`;
- `Δ± = d/2 ± √(d²/4 + m²L²)`, real exactly when `m²L² ≥ -d²/4`: `scalingDimensionPlus`,
  `scalingDimensionMinus`, `exists_scalarMassSquared_eq_iff`, `breitenlohnerFreedmanBound_le_iff`,
  `scalarMassSquared_eq_iff_of_breitenlohnerFreedmanBound_le`.
Nothing is left to do for the direction.

Not part of the direction (its text does not ask for them; noted only for work that builds on
these files):
- The library has no `breitenlohnerFreedmanBound_nonpos`, no `scalingDimensionPlus_pos`, no
  `scalingDimensionMinus_le_scalingDimensionPlus`, and no lemma on when the dual operator is
  relevant (`d < Δ+ ↔ 0 < massSq`; McGreevy, comments on `Δ`, item 2).
- It has no lemma on the sign of `cosmologicalConstant` (`< 0 ↔ 2 ≤ card ι`).
- It has no `PoincareAdS.ofMinkowski`; the Lorentzian case is an instance of the general `±1`
  `signature`.
- The near-boundary lemmas assume `ψ` is twice continuously differentiable at the boundary point.
  A solution with both falloffs `z^Δ- (a + …) + z^Δ+ (b + …)` is of this form with `Δ = Δ-` only
  when `ψ = a + b z^(Δ+ - Δ-) + …` is twice continuously differentiable at `z = 0`, for example
  when `b = 0`.
