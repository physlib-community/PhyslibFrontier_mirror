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
  Physlib's `HiggsVec.ofReal`. This file holds only the namespace `HiggsVec`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/ToHiggsVec.lean`:
  `HiggsField.toHiggsVec_apply`, `toHiggsVec_const` and `toHiggsVec_add`, for Physlib's
  `HiggsField.toHiggsVec`, the Higgs field as a function on spacetime. They are in their own
  file because a file holds one namespace, and these are in `HiggsField`.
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
- `PhyslibFrontier/Mathematics/Groups/SpecialUnitary/LieAlgebra/Exponential.lean`:
  `SULieAlgebra.exp`, the map `T ↦ exp(i T)` from `su(n)` to `SU(n)`, built from Physlib's
  `Matrix.specialUnitaryGroup.exp`. With `coe_exp`, `exp_zero`, `exp_add_smul` and `exp_neg`.
- `PhyslibFrontier/Mathematics/Groups/U1LieAlgebra/Exponential.lean`: `U1LieAlgebra.exp`, the
  phase `exp(i y)` in `unitary ℂ`, with `coe_exp`, `exp_zero` and `exp_add`. For this the file
  `U1LieAlgebra.lean` became the folder `U1LieAlgebra/`, with the algebra, `toReal` and `basis`
  moved unchanged to `U1LieAlgebra/Basic.lean`.
- `PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/Exponential.lean`: `GaugeAlgebra.exp`,
  the map `(X, W, y) ↦ (exp(i X), exp(i W), exp(i y / 6))` to Physlib's `GaugeGroupI`, with its
  three parts, `exp_zero` and `exp_add_smul`.
- `ElectricCharge.lean`, section B: `GaugeAlgebra.exp_smul_electricCharge`,
  `exp (θ • electricCharge) = electromagnetismU1 (exp(i θ / 6))`.
- `GaugeAlgebraRepresentation.lean`, section D: `HiggsVec.repGaugeGroupI_exp_apply`, the group
  element `GaugeAlgebra.exp a` acts on the Higgs doublet by `exp(i T_a)`; its matrix form
  `repGaugeGroupI_exp_eq_toEuclideanLin`;
  `repGaugeGroupI_exp_apply_of_gaugeAlgebraRepresentation_eq_zero`, a generator with
  `T_a φ = 0` gives a group element that fixes `φ`; and
  `repGaugeGroupI_exp_smul_electricCharge_ofReal`, `exp (θ • electricCharge)` fixes the vacuum.
  The "not yet proved" sentences in the module documentation of both files now name these
  lemmas.
- `PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/GaugeField.lean`:
  `StandardModel.GaugeField`, a `def` for `SpaceTime → Fin 1 ⊕ Fin 3 → GaugeAlgebra`. The
  generator `A_μ(x)` is `A x μ`. The gauge couplings are absorbed into it. It has a `FunLike`
  instance, `ext`, the real vector space structure, and `zero_apply`, `add_apply`, `smul_apply`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/CovariantDerivative.lean`:
  `HiggsField.covariantDerivative A μ Φ`, that is `D_μ Φ = ∂_μ Φ - i T_{A_μ} Φ`, as a function
  `SpaceTime → HiggsVec`. Proved: `covariantDerivative_zero_gaugeField` (no gauge field),
  `covariantDerivative_add_gaugeField`, `covariantDerivative_add` (sum of Higgs fields), and on
  a constant Higgs field `covariantDerivative_const`, `norm_covariantDerivative_const` and
  `covariantDerivative_const_eq_zero_iff`.
- `PhyslibFrontier/Particles/StandardModel/HiggsBoson/KineticTerm.lean`:
  `HiggsField.kineticTerm A Φ`, that is `∑ μ, η μ μ * ‖D_μ Φ‖²`. Proved:
  `kineticTerm_eq_time_sub_space`, `kineticTerm_const` (on a constant Higgs field it is
  `∑ μ, η μ μ * ‖T_{A_μ} φ‖²`) and `kineticTerm_const_ofReal_sq_div_two` (on the vacuum it is
  `v² / 8 * ∑ μ, η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2)`, for a gauge field whose
  value at the point has weak isospin part `∑ i, (w μ i / 2) • pauliBasis i` and hypercharge
  part `y μ`).

## Notes

- `GaugeField` is a `def`, not a `structure`, following the handbook page on types: every
  function of that type is a gauge field. Its `FunLike` instance is needed. A `CoeFun` instance
  with the identity coercion gave terms `A x μ` that Lean reported as not type-correct at
  reducible transparency, and `rw` then failed.
- In documentation and in Lean, `B_μ` is the hypercharge gauge boson. Name a second gauge field
  `A'`, never `B`.
- `HiggsField` coerces to a dependent function. Use `Φ.toHiggsVec` under `∂_ μ`, with the
  lemmas `HiggsField.toHiggsVec_apply`, `toHiggsVec_const` and `toHiggsVec_add` in
  `HiggsBoson/ToHiggsVec.lean`. Write `SpaceTime.deriv_const` and `SpaceTime.deriv_add` in full: the
  short names clash with Mathlib's `deriv_const` and `deriv_add`.
- The covariant derivative and the kinetic term take the gauge field with the couplings
  absorbed. The couplings `g` and `g'` enter in the next step, through the gauge field built
  from the gauge bosons.
- The generator-level lemmas have no couplings. The mass term follows by putting
  `w 0 = g W^1_μ`, `w 1 = g W^2_μ`, `w 2 = g W^3_μ` and `y = g' B_μ`. The Lorentz index and
  the spacetime dependence are now in `GaugeField`. The couplings are still to add.
- Lean labels the Pauli basis from `0`: `pauliBasis 0, pauliBasis 1, pauliBasis 2` are
  `σ1, σ2, σ3`. In documentation, write the field labels `W^1, W^2, W^3` and the Lean indices
  `w 0, w 1, w 2` with this mapping stated, never one index `i` for both.
- The Minkowski metric is diagonal. So `kineticTerm` is defined as the single sum
  `∑ μ, η μ μ * ‖D_μ Φ‖²`, and the squared-norm lemma above is enough; no bilinear version is
  needed.
- `gaugeAlgebraRepresentation` and `GaugeAlgebra.electricCharge` are the generator form of what
  Physlib has at group level: the action `HiggsVec.repGaugeGroupI` and the subgroup
  `GaugeGroupI.electromagnetismU1`. That the two forms agree is now proved
  (`repGaugeGroupI_exp_apply`, `exp_smul_electricCharge`). In Physlib the `U(1)` factor acts on
  the Higgs doublet by its third power (`6Y = 3`), so the hypercharge part `y` here corresponds
  to the phase `exp(i y / 6)` there. `GaugeAlgebra.exp` has this factor `1 / 6` built in. When
  the coupling `g'` is added, keep the generator `(0, W, g' B_μ)` in `GaugeAlgebra` and reach
  the group only through `GaugeAlgebra.exp`. Physlib's `repGaugeGroupI` has a TODO on fixing the
  normalization of `g'` against `6Y`; this route should need no further factor.
- Not done, and not needed for the masses: `GaugeAlgebra.exp ((X, 0, 0) + θ • electricCharge)`
  is `UnbrokenGaugeGroupI.incl (SULieAlgebra.exp X, exp(i θ / 6))`, which would link
  `gaugeAlgebraRepresentation_ofReal_eq_zero_iff` to Physlib's `HiggsVec.stabilizer_ofReal`.
- Lean tips from the exponential proofs. On `SULieAlgebra n ℂ`, `rw [neg_smul]` and `simp` failed
  to rewrite `(-1 : ℝ) • x`; give the lemma its arguments, as in `neg_one_smul ℝ x`. To move a
  matrix exponential to linear maps, use `NormedSpace.map_exp` with `Matrix.toEuclideanCLM`
  under `open scoped Matrix.Norms.Operator`; continuity is
  `LinearMap.continuous_of_finiteDimensional`. The exponential of a constant diagonal matrix is
  `Matrix.exp_diagonal` with `Pi.coe_exp`, and `Complex.exp_eq_exp_ℂ` turns it into
  `Complex.exp`.
- This task cannot edit `docs/references.bib`. The files for this question cite only keys
  already there: `peskin_schroeder_qft`, `baez_guts_notes` and `djouadi2008_anatomy`
  (arXiv:hep-ph/0503172, open access; Section 1.1.1 has the gauge fields and Section 1.1.2 the
  covariant derivative of the Higgs doublet, `|D_μ Φ|²` on the vacuum and the `W` and `Z`
  masses).
- The dimension files above keep `Constants.ℏ` and `c`. With the Higgs doublet and the gauge
  fields of dimension `√(Constants.ℏ * c) / L`, a coupling `g` of dimension
  `(Constants.ℏ * c)^(-1/2)` makes `g W_μ` an inverse length, with no extra constants in the
  covariant derivative. Then `g v / 2` is an inverse length, the inverse reduced Compton
  wavelength of the `W` boson. This is not yet in Lean.

## Next steps

- Add the electroweak couplings structure (`g`, `g'`) and the gauge bosons `W¹, W², W³, B` in
  their usual normalization, as functions of the spacetime point and Lorentz index. Build from
  them the `GaugeField` with value `(0, ∑ i, (w μ i / 2) • pauliBasis i, g' B_μ)`, where
  `w μ 0 = g W^1_μ`, `w μ 1 = g W^2_μ` and `w μ 2 = g W^3_μ`. For this gauge field the hypothesis
  `hA` of `kineticTerm_const_ofReal_sq_div_two` holds by `rfl`.
- Add the `W^±`, `Z` and photon fields, the `Z` and photon mixing, and the mass eigenstate
  decomposition of the kinetic term on the vacuum, with `m_W = g v / 2` and
  `m_Z = √(g² + g'²) v / 2`.
- State the challenge in Lean, as the value of `HiggsField.kineticTerm` on the constant vacuum
  in terms of `m_W`, `m_Z` and the mass eigenstates, and prove it.
- Optional: define the weak isospin and hypercharge components of a generator of `GaugeAlgebra`
  (twice `pauliBasis.repr`, and `U1LieAlgebra.toReal`). With them
  `kineticTerm_const_ofReal_sq_div_two` can be stated for every gauge field, without `hA`.
- Optional, not needed for the masses: gauge transformations of `GaugeField` and the covariance
  of `HiggsField.covariantDerivative` under them.
