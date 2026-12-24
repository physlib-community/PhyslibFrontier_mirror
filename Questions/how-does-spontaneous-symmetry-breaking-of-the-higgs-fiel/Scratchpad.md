# Scratchpad: Higgs symmetry breaking and weak vector boson masses

## Done

- `PhyslibFrontier/Units/SqrtReducedPlanckConstantSpeedOfLightDimension.lean`:
  `Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension`, the dimension
  `√(Constants.ℏ * c)`. Checked that Physlib does not yet give `Constants.ℏ` or
  `Constants.ℏ * c` a dimension in its units library.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Dimension.lean`:
  `StandardModel.HiggsField.dimension`, the dimension `√(Constants.ℏ * c) / L` of the Higgs
  doublet and the vacuum expectation value.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/QuarticCouplingDimension.lean`:
  `StandardModel.HiggsField.Potential.quarticCouplingDimension`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/SquaredMassParameterDimension.lean`:
  `StandardModel.HiggsField.Potential.squaredMassParameterDimension`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/VacuumExpectationValueSqFormula.lean`:
  `Potential.VacuumExpectationValueSqFormula`, its `_iff` lemma and its
  `IsDimensionallyCorrect` proof. The proof is direct, as in Physlib's `Units/Examples.lean`:
  `simp only` with the `_iff` lemma, then `WithDim.scaleUnit_val_eq_scaleUnit_val_of_dim_eq`,
  which checks that the dimensions of the two sides agree. Prove later dimensional-correctness
  lemmas the same way. The tactic `dimensionally_correct_prop` and its helper
  `LTMCTUnitChoices.coe_dimScale_ne_zero` were removed in a clean-up; do not add them back.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Potential/VacuumExpectationValue.lean`:
  `Potential.vacuumExpectationValue`, `vacuumExpectationValue_sq`,
  `vacuumExpectationValue_sq_div_two`, `isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` and the bridging
  lemma `vacuumExpectationValueSqFormula_vacuumExpectationValue`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Basic.lean`:
  `HiggsVec.ofReal_apply_zero` and `HiggsVec.ofReal_apply_one`, the components `0` and `√r` of
  the vacuum `HiggsVec.ofReal r`. Both are `simp` lemmas. Use them in place of unfolding
  Physlib's `HiggsVec.ofReal`.
- `PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/ElectricCharge.lean`:
  `GaugeAlgebra.electricCharge`, the generator `Q = T₃ + Y = (0, σ3 / 2, 1)`, and its parts.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/GaugeAlgebraRepresentation.lean`:
  `HiggsVec.gaugeAlgebraRepresentation`, the action `T_a = W + y / 2` of a generator
  `a = (X, W, y)` of `GaugeAlgebra` on the Higgs doublet (hypercharge `1/2`). Proved: it is
  hermitian (`inner_gaugeAlgebraRepresentation`), obeys the commutation relations
  (`gaugeAlgebraRepresentation_lie`), the electric charge acts as `diag(1, 0)`, the generators
  annihilating the vacuum `(0, √r)` with `r > 0` are exactly `(X, 0, 0) + y Q`
  (`gaugeAlgebraRepresentation_ofReal_eq_zero_iff`), and for the generator
  `(X, ∑ i, (w i / 2) • pauliBasis i, y)` the image of the vacuum `(0, √(v² / 2))` has squared
  norm `v² / 8 * (w 0 ^ 2 + w 1 ^ 2 + (w 2 - y) ^ 2)`
  (`norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two`).

## Notes

- The generator-level lemmas have no couplings. The mass term follows by putting
  `w 0 = g W^1_μ`, `w 1 = g W^2_μ`, `w 2 = g W^3_μ` and `y = g' B_μ`. The couplings and gauge
  fields were left for the next step, where they come with the Lorentz index.
- Lean labels the Pauli basis from `0`: `pauliBasis 0, pauliBasis 1, pauliBasis 2` are
  `σ1, σ2, σ3`. In documentation, write the field labels `W^1, W^2, W^3` and the Lean indices
  `w 0, w 1, w 2` with this mapping stated, never one index `i` for both.
- The Minkowski metric is diagonal. So on the constant vacuum the kinetic term is
  `∑ μ, η μ μ * ‖T_{A_μ} Φ₀‖²`, and the squared-norm lemma above is enough; no bilinear version
  is needed.
- `gaugeAlgebraRepresentation` and `GaugeAlgebra.electricCharge` are the generator form of what
  Physlib has at group level: the action `HiggsVec.repGaugeGroupI` and the subgroup
  `GaugeGroupI.electromagnetismU1`. That the two forms agree is NOT yet proved. The module
  documentation of both new files says so. The proof is the first next step below. It needs the
  exponential map on `GaugeAlgebra`. Physlib's `Matrix.specialUnitaryGroup.exp` uses
  skew-hermitian matrices, so it needs a factor `i` from `SULieAlgebra`. In Physlib the `U(1)`
  factor acts on the Higgs doublet by its third power (`6Y = 3`), so the hypercharge part `y`
  here corresponds to the phase `exp(i y / 6)` there.
- This task cannot edit `docs/references.bib`. The new files cite only keys already there
  (`peskin_schroeder_qft`, `baez_guts_notes`).
- The dimension files above keep `Constants.ℏ` and `c`. With the Higgs doublet and the gauge
  fields of dimension `√(Constants.ℏ * c) / L`, a coupling `g` of dimension
  `(Constants.ℏ * c)^(-1/2)` makes `g W_μ` an inverse length, with no extra constants in the
  covariant derivative. Then `g v / 2` is an inverse length, the inverse reduced Compton
  wavelength of the `W` boson. This is not yet in Lean.

## Next steps

- Prove that the generator form agrees with Physlib's group form (handbook Basic.md §3). First
  define the exponential map `GaugeAlgebra → GaugeGroupI`, say `GaugeAlgebra.exp`, sending
  `a = (X, W, y)` to `(exp(i X), exp(i W), exp(i y / 6))`. Build the `SU(n)` parts from
  `Matrix.specialUnitaryGroup.exp` applied to `i X` and `i W`. Then prove two statements:
  1. For every generator `a`, `HiggsVec.repGaugeGroupI (GaugeAlgebra.exp a)` is the matrix
     exponential `exp(i T_a)` of `Complex.I • gaugeAlgebraRepresentation a`. On the group side
     the hypercharge part `y` gives the phase `exp(i y / 6)`, and `repGaugeGroupI` cubes it to
     `exp(i y / 2)` (Physlib's `6Y` convention, `6Y = 3` for the Higgs doublet).
  2. `electricCharge` generates `electromagnetismU1`: for every real `θ`,
     `GaugeAlgebra.exp (θ • electricCharge) = GaugeGroupI.electromagnetismU1 (exp(i θ / 6))`.
     Here `exp(i θ σ3 / 2) = diagSU2 (exp(i θ / 6) ^ 3)`.
  When both are proved, replace the "not yet proved" sentences in the module documentation of
  `GaugeAlgebraRepresentation.lean` and `ElectricCharge.lean` by the names of these lemmas.
- Add the electroweak couplings structure (`g`, `g'`) and the gauge-field values (`W¹, W², W³,
  B`) with their Lorentz index and spacetime dependence. Map them to the generator
  `(0, ∑ i, (w i / 2) • pauliBasis i, g' B_μ)` of `GaugeAlgebra`, with `w 0 = g W^1_μ`,
  `w 1 = g W^2_μ` and `w 2 = g W^3_μ`.
- Define the covariant derivative `D_μ Φ = ∂_μ Φ - i T_{A_μ} Φ` of a Higgs field and its kinetic
  term. Prove that on the constant vacuum the kinetic term is
  `v² / 8 * (g² (W¹)² + g² (W²)² + (g W³ - g' B)²)` contracted over the Lorentz index, using
  `norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two`.
- Add the `W^±`, `Z` and photon fields, the `Z` and photon mixing, and the mass eigenstate
  decomposition with `m_W = g v / 2` and `m_Z = √(g² + g'²) v / 2`.
- State the challenge in Lean and prove it once the library has the needed results. Include
  the Lorentz index and the spacetime Lagrangian density.
