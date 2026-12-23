# Evidence: the Higgs vacuum expectation value

The Lean shows that the constant Higgs field with value `(0, √(v² / 2))`, where
`v² / 2 = μ² / (2 λ)`, is a minimizer of the classical Higgs potential. The vacuum expectation
value is `v = √(μ² / λ)`, where `μ²` is the squared mass parameter and `λ` is the quartic
coupling. The field with squared norm `v² / 2` is the input to the mass terms of the electroweak
gauge bosons. The mass generation itself is not yet shown.

## Setup

The potential is Physlib's `StandardModel.HiggsField.Potential`, with parameters `μ² = P.μ2` and
`λ = P.𝓵`. On a Higgs field `φ` at a spacetime point `x` it is
`V(φ, x) = -μ² |φ(x)|² + λ |φ(x)|⁴`, where `|φ(x)|²` is the squared norm of the Higgs doublet.

## What the Lean shows

- `StandardModel.HiggsField.Potential.vacuumExpectationValue` : the vacuum expectation value
  `v = √(μ² / λ)` of a potential.
- `StandardModel.HiggsField.Potential.vacuumExpectationValue_sq` : for `μ² ≥ 0` and `λ > 0`,
  `v² = μ² / λ`.
- `StandardModel.HiggsField.Potential.vacuumExpectationValue_sq_div_two` : for `μ² ≥ 0` and
  `λ > 0`, `v² / 2 = μ² / (2 λ)`.
- `StandardModel.HiggsField.Potential.isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` : for `μ² ≥ 0` and
  `λ > 0`, the constant Higgs field with value `(0, √(v² / 2))` is a minimizer of `V(φ, x)` over
  all Higgs fields and spacetime points.

The lemmas assume `μ² ≥ 0` and `λ > 0`. They give the field with `|Φ|² = μ² / (2 λ)` as a
minimizer. The definition uses `Real.sqrt`, so `v ≥ 0`; only `v²` enters the results.
`vacuumExpectationValue_sq` gives `v = 0` when `μ² = 0`, and `v > 0` when `μ² > 0`; at `μ² = 0`
the field `Φ = 0` is a minimizer.

## Dimensional correctness

With the reduced Planck constant `Constants.ℏ` and the speed of light `c` kept, the vacuum
expectation value has dimension `√(Constants.ℏ * c) / L`, the quartic coupling has dimension
`(Constants.ℏ * c)⁻¹`, and the squared mass parameter has dimension `L⁻²`. These dimensions are
`StandardModel.HiggsField.dimension` in
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/Dimension.lean`,
`StandardModel.HiggsField.Potential.quarticCouplingDimension` in
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/QuarticCouplingDimension.lean`
and `StandardModel.HiggsField.Potential.squaredMassParameterDimension` in
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/SquaredMassParameterDimension.lean`.
The dimension `√(Constants.ℏ * c)` is
`Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension` in
`PhyslibFrontier/Units/SqrtReducedPlanckConstantSpeedOfLightDimension.lean`.

The dimensionful relation is
`StandardModel.HiggsField.Potential.VacuumExpectationValueSqFormula` (`v² = μ² / λ`) in
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/VacuumExpectationValueSqFormula.lean`.
The Lean proves
`StandardModel.HiggsField.Potential.vacuumExpectationValueSqFormula_isDimensionallyCorrect` and
links it to the lemma above with
`StandardModel.HiggsField.Potential.vacuumExpectationValueSqFormula_vacuumExpectationValue`.

## What is not shown yet

The gauge-field term of the covariant derivative of the Higgs doublet, the resulting `W` and `Z`
mass terms, and their place in the Lagrangian density are not formalised in this change.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Chapter 20, Section 20.1 (the Higgs potential and its minimum) [ref: peskin_schroeder_qft].
