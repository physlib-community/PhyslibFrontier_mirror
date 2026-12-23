# Scratchpad: Higgs symmetry breaking and weak vector boson masses

## Done

- `PhyslibFrontier/Units/Basic.lean`: `LTMCTUnitChoices.coe_dimScale_ne_zero`.
- `PhyslibFrontier/Units/SqrtReducedPlanckConstantSpeedOfLightDimension.lean`:
  `Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension`, the dimension
  `√(Constants.ℏ * c)`. Checked that Physlib does not yet give `Constants.ℏ` or
  `Constants.ℏ * c` a dimension in its units library.
- `PhyslibFrontier/Units/WithDim/DimensionallyCorrectProp.lean`: the tactic
  `dimensionally_correct_prop`, which proves `IsDimensionallyCorrect` for a proposition on
  `WithDim` quantities from its API lemma.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Dimension.lean`:
  `StandardModel.HiggsField.dimension`, the dimension `√(Constants.ℏ * c) / L` of the Higgs
  doublet and the vacuum expectation value.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/QuarticCouplingDimension.lean`:
  `StandardModel.HiggsField.Potential.quarticCouplingDimension`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/SquaredMassParameterDimension.lean`:
  `StandardModel.HiggsField.Potential.squaredMassParameterDimension`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/VacuumExpectationValueSqFormula.lean`:
  `Potential.VacuumExpectationValueSqFormula`, its `_iff` lemma and its
  `IsDimensionallyCorrect` proof.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/VacuumExpectationValue.lean`:
  `Potential.vacuumExpectationValue`, `vacuumExpectationValue_sq`,
  `vacuumExpectationValue_sq_div_two`, `isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` and the bridging
  lemma `vacuumExpectationValueSqFormula_vacuumExpectationValue`.

## Next steps

- Add the electroweak couplings structure (`g`, `g'`) and the gauge-field values (`W¹, W², W³,
  B`) in the step that uses them: the covariant-derivative and mass-term step. Give the
  gauge-field values the Lorentz index and spacetime dependence they need, and link them to
  `GaugeAlgebra`, `PauliBasis` and `U1LieAlgebra`.
- Define the electroweak Lie algebra `su(2) ⊕ u(1)` and the gauge-field matrix
  `(g (W¹ σ¹ + W² σ² + W³ σ³) + g' B) / (2 cs * Constants.ℏ)` on the Higgs doublet, and link
  it to Physlib's `HiggsVec.repGaugeGroupI` and its `6Y` hypercharge convention.
- Define the gauge-field term of the covariant derivative of the Higgs doublet and prove its
  squared norm on the vacuum, giving the `W` and `Z` mass terms with coefficients `g² v² / 4`
  and `(g² + g'²) v² / 4`.
- Add the `W⁺`, `Z` and photon fields, the `Z` and photon mixing, and the mass eigenstate
  decomposition.
- State the challenge in Lean and prove it once the library has the needed results. Include
  the Lorentz index and the spacetime Lagrangian density.
