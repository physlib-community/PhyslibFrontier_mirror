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

- `PhyslibFrontier/Particles/StandardModel/ElectroweakCouplings/Basic.lean`:
  `StandardModel.ElectroweakCouplings`, a structure with the real fields `weakIsospinCoupling`
  (the coupling `g`) and `hyperchargeCoupling` (the coupling `g'`). No sign is assumed, so
  `g' = 0` (weak isospin only) is allowed.
- `PhyslibFrontier/Particles/StandardModel/ElectroweakGaugeBosons/Basic.lean`:
  `StandardModel.ElectroweakGaugeBosons`, a structure with the fields
  `weakIsospinBoson : Fin 3 → SpaceTime → Fin 1 ⊕ Fin 3 → ℝ` and
  `hyperchargeBoson : SpaceTime → Fin 1 ⊕ Fin 3 → ℝ`, in the usual normalization. The fields
  `W^1, W^2, W^3` are `G.weakIsospinBoson 0, G.weakIsospinBoson 1, G.weakIsospinBoson 2`, and
  `B` is `G.hyperchargeBoson`.
- `PhyslibFrontier/Particles/StandardModel/ElectroweakGaugeBosons/ToGaugeField.lean`:
  `ElectroweakGaugeBosons.toGaugeField G c`, the `GaugeField` with value
  `(0, ∑ i, (c.weakIsospinCoupling * G.weakIsospinBoson i x μ / 2) • pauliBasis i,
  c.hyperchargeCoupling * G.hyperchargeBoson x μ)`. With `toGaugeField_apply`
  (by `rfl`), its three parts, and `val_toGaugeField_apply_snd_fst`, the weak isospin part as
  the matrix `g / 2 * !![W^3, W^1 - i W^2; W^1 + i W^2, -W^3]`.
- `GaugeAlgebraRepresentation.lean`, section A:
  `HiggsVec.gaugeAlgebraRepresentation_sum_pauliBasis_apply`, the action of a generator on any
  Higgs doublet written with the Pauli matrices.
- `CovariantDerivative.lean`, section C: `HiggsField.covariantDerivative_toGaugeField`, the
  covariant derivative with `g` and `g'` written out, and
  `covariantDerivative_toGaugeField_const_ofReal`, its value on the vacuum `(0, √r)`. The first
  entry is `g (W^1_μ - i W^2_μ) / 2 * √r` and the second is `(g' B_μ - g W^3_μ) / 2 * √r`, both
  times `-i`.
- `KineticTerm.lean`, section C: `HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two`,
  the kinetic term on the vacuum is
  `v² / 8 * ∑ μ, η μ μ * (g² W^1_μ² + g² W^2_μ² + (g W^3_μ - g' B_μ)²)`. And
  `kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero`, for
  `g' = 0` it is
  `(g v / 2)² / 2 * ∑ μ, η μ μ * (W^1_μ² + W^2_μ² + W^3_μ²)`.
- `ElectroweakGaugeBosons/ChargedWBoson.lean`: `ElectroweakGaugeBosons.chargedWBoson G`, the
  complex field `W^+_μ = (W^1_μ - i W^2_μ) / √2`. With `chargedWBoson_apply`,
  `chargedWBoson_re`, `chargedWBoson_im` and `norm_chargedWBoson_sq`
  (`‖W^+_μ‖² = ((W^1_μ)² + (W^2_μ)²) / 2`). The field `W^-_μ` is its complex conjugate and has
  no definition of its own.
- `ElectroweakGaugeBosons/ZBoson.lean`: `ElectroweakGaugeBosons.zBoson G c`, the real field
  `Z_μ = (g W^3_μ - g' B_μ) / √(g² + g'²)`. With `zBoson_apply`,
  `weakIsospinCoupling_sq_add_hyperchargeCoupling_sq_mul_zBoson_sq`
  (`(g² + g'²) Z_μ² = (g W^3_μ - g' B_μ)²`, with no hypothesis on `g` and `g'`).
- `ElectroweakCouplings/WBosonMass.lean`: `ElectroweakCouplings.wBosonMass c v`, that is
  `g v / 2`, with `wBosonMass_sq`, `wBosonMass_eq_zero_iff` and `wBosonMass_nonneg`. For this
  the file `ElectroweakCouplings.lean` became the folder `ElectroweakCouplings/`, with the
  structure moved unchanged to `ElectroweakCouplings/Basic.lean`.
- `ElectroweakCouplings/ZBosonMass.lean`: `ElectroweakCouplings.zBosonMass c v`, that is
  `√(g² + g'²) v / 2`, with `zBosonMass_sq`, `zBosonMass_nonneg` and
  `wBosonMass_sq_le_zBosonMass_sq`.
- `KineticTerm.lean`, section D:
  `HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson`, the
  kinetic term on the vacuum is
  `m_W² * ∑ μ, η μ μ * ‖W^+_μ‖² + m_Z² / 2 * ∑ μ, η μ μ * Z_μ²`, for all real `g`, `g'`, `v`.

- `Potential/VacuumExpectationValue.lean`: `Potential.vacuumExpectationValue_pos` (`v > 0` for
  `μ² > 0` and `λ > 0`) and `Potential.isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two`
  (for `μ² ≥ 0` and `λ > 0`, the minimizers of the potential are exactly the fields with
  `|Φ|² = v² / 2`).
- `ElectroweakCouplings/WBosonMass.lean`, section B, and `ZBosonMass.lean`, section C:
  `wBosonMass_vacuumExpectationValue_sq` (`m_W² = g² μ² / (4 λ)`) and
  `zBosonMass_vacuumExpectationValue_sq` (`m_Z² = (g² + g'²) μ² / (4 λ)`), for `μ² ≥ 0` and
  `λ > 0`. For these, `WBosonMass.lean` now imports `Potential/VacuumExpectationValue.lean`.
- `KineticTerm.lean`: the right-hand side of
  `kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero` is now
  written with `c.wBosonMass v ^ 2 / 2`, in place of `(c.weakIsospinCoupling * v / 2) ^ 2 / 2`.
- `Evidence/Challenge.lean` and `Evidence/Solution.lean`: the question stated in Lean and
  proved. At first eight lemmas in the namespace `ElectroweakSymmetryBreaking`, all at
  `v = P.vacuumExpectationValue`. Four are the symmetry breaking, for `μ² > 0` and `λ > 0`:
  `v > 0`, the minimizers of the potential, the vacuum `const (ofReal (v ^ 2 / 2))` as a
  minimizer, and the generators that annihilate it. Two are the mass term:
  the kinetic term on the vacuum with `G.chargedWBoson`, `G.zBoson c`, `c.wBosonMass v` and
  `c.zBosonMass v`, and the case `g' = 0`. Two are `m_W²` and `m_Z²` from `μ²` and `λ`. Each
  proof in `Solution.lean` is one library result.

- `ElectroweakGaugeBosons/Photon.lean`: `ElectroweakGaugeBosons.photon G c`, the real field
  `A_μ = (g' W^3_μ + g B_μ) / √(g² + g'²)`, from Peskin and Schroeder, Section 20.2. With
  `photon_apply`, and for `g² + g'² ≠ 0` the lemmas `weakIsospinBoson_two_eq_zBoson_add_photon`
  (`W^3_μ = (g Z_μ + g' A_μ) / √(g² + g'²)`), `hyperchargeBoson_eq_photon_sub_zBoson`
  (`B_μ = (g A_μ - g' Z_μ) / √(g² + g'²)`) and `zBoson_sq_add_photon_sq`
  (`Z_μ² + A_μ² = (W^3_μ)² + B_μ²`).
- `ElectroweakGaugeBosons/ZBoson.lean`: `zBoson_eq_zero_iff`, for `g² + g'² ≠ 0`, `Z_μ = 0`
  exactly when `g W^3_μ = g' B_μ`.
- `CovariantDerivative.lean`, section D:
  `HiggsField.covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff`. For `g ≠ 0` and
  `r > 0`, the covariant derivative of the vacuum `(0, √r)` vanishes at `x` for the index `μ`
  exactly when `G.chargedWBoson x μ = 0` and `G.zBoson c x μ = 0`. For this the file now imports
  `ChargedWBoson.lean` and `ZBoson.lean`.
- `Evidence/Challenge.lean` and `Evidence/Solution.lean` now have ten lemmas. The two new ones
  are `zBoson_sq_add_photon_sq` and `covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff`
  at `r = v² / 2`, for `μ² > 0`, `λ > 0` and `g ≠ 0`. The first eight are unchanged. `Basic.md`
  says why the two were added.

## Notes

- The hypothesis that `g` and `g'` are not both zero is written
  `c.weakIsospinCoupling ^ 2 + c.hyperchargeCoupling ^ 2 ≠ 0`. From `hc : g ≠ 0` it is
  `by positivity`. The square root is then nonzero by `(Real.sqrt_ne_zero (by positivity)).mpr`,
  and `field_simp` followed by `rw [Real.sq_sqrt (by positivity)]` and `ring` closes the
  identities.
- A vector `!₂[a, b]` of `HiggsVec` is zero exactly when `a = 0` and `b = 0`: rewrite with
  `WithLp.toLp_eq_zero` and twice `Matrix.cons_eq_zero_iff`.
- The photon is `A_μ` in documentation. A general gauge field is also written `A`, with
  generator `A_μ(x)`; where both appear, say which is meant.

- The lemmas of the challenge are in their own namespace because several have the name of a
  library lemma. In `Solution.lean` the library lemmas are written with their namespace, such
  as `Potential.vacuumExpectationValue_pos`. The two mass term lemmas take the potential `P`
  with no hypothesis, because they hold for every `v`; a hypothesis `0 < P.μ2` there would be
  unused and Lean warns about it.
- `Challenge.lean` and `Solution.lean` are kept identical apart from the title, one sentence of
  the header and the proofs. Change them together.

- The masses take the vacuum expectation value `v` as a real argument, with no sign assumed
  for `v` or `g`. Only their squares enter the mass term. The lemmas on `m_W²` and `m_Z²` need
  no hypothesis; use them, not `Real.sqrt` lemmas, in later proofs.
- Mathlib here has `Real.sqrt` in `Mathlib.Analysis.Real.Sqrt`. A file that imports only
  `ElectroweakCouplings/Basic.lean` has no `ring`; import `Mathlib.Tactic.Ring`.
- For `G.toGaugeField c` the hypothesis `hA` of `kineticTerm_const_ofReal_sq_div_two` is
  `G.toGaugeField_apply c x`. Rewrite with `G.toGaugeField_apply` and then use the lemmas on
  generators of the form `(X, ∑ i, (w i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm y)`.
  After that the real casts are of products, such as
  `((c.weakIsospinCoupling * G.weakIsospinBoson 0 x μ : ℝ) : ℂ)`; `push_cast` splits them.
- Review feedback on names and documentation. Structure fields and lemma names spell the
  quantity out in lowerCamelCase, never a single letter: `weakIsospinCoupling` and
  `hyperchargeCoupling`, not `g` and `g'`; `weakIsospinBoson` and `hyperchargeBoson`, not `W`
  and `B`. Name the mass eigenstates and the masses the same way, for example `chargedWBoson`,
  `zBoson`, `photon`, `wBosonMass` and `zBosonMass`, not `Wplus`, `Z`, `mW` and `mZ`. A lemma's
  docstring is one physics sentence in words. It does not repeat the formula of the statement,
  also not for the `rfl` lemmas such as `toGaugeField_apply`. Where it names a term, it uses
  the Lean name of the statement (`c.weakIsospinCoupling`, `G.weakIsospinBoson i`), not `g`,
  `W^1_μ`, `B_μ`; the physics symbols go in the module and section documentation, with the
  mapping stated. Say what every variable in it is (`μ`, `v`, `r`), and do not write `i` for
  the imaginary unit where `i` is also an index.
- `ElectroweakGaugeBosons` has no vector space structure yet. Nothing so far needs it.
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
  absorbed. The couplings `g` and `g'` enter through `ElectroweakGaugeBosons.toGaugeField`.
- The generator-level lemmas have no couplings. `toGaugeField` puts `w 0 = g W^1_μ`,
  `w 1 = g W^2_μ`, `w 2 = g W^3_μ` and `y = g' B_μ`.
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
  to the phase `exp(i y / 6)` there. `GaugeAlgebra.exp` has this factor `1 / 6` built in. The
  generator `(0, W, g' B_μ)` of `toGaugeField` is in `GaugeAlgebra`; reach the group only
  through `GaugeAlgebra.exp`. Physlib's `repGaugeGroupI` has a TODO on fixing the normalization
  of `g'` against `6Y`; this route should need no further factor.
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

- The question is finished: the photon change wrote `finished` to `Status`. `Solution.lean`
  proves `Challenge.lean`, and the challenge states everything the question asks: the symmetry
  breaking, the mass term in the Lagrangian density, `m_W` and `m_Z` from `g`, `g'`, `μ²` and
  `λ`, the normalization of `Z_μ`, and the massless photon. No further work on the question is
  needed. The items below are not asked by the question. They are kept as ideas for the library.
- Optional: the weak mixing angle `θ_W`, in `ElectroweakCouplings/WeakMixingAngle.lean`, with
  `cos θ_W = g / √(g² + g'²)`, `sin θ_W = g' / √(g² + g'²)` and `m_W = m_Z cos θ_W`. With it,
  the lemmas of `Photon.lean` can be restated as the rotation by `θ_W`.
- Optional: the electromagnetic coupling `e = g g' / √(g² + g'²)`. For gauge bosons with
  `W^1_μ = W^2_μ = 0` and `Z_μ = 0`, the generator `G.toGaugeField c x μ` is
  `e A_μ • GaugeAlgebra.electricCharge`. This links the photon to
  `gaugeAlgebraRepresentation_ofReal_eq_zero_iff`.
- Optional: the covariant derivative of the vacuum written with the masses, for `v ≥ 0`. Its
  entries are `m_W W^+_μ` and `-m_Z Z_μ / √2`, both times `-i`.
- Optional: define the weak isospin and hypercharge components of a generator of `GaugeAlgebra`
  (twice `pauliBasis.repr`, and `U1LieAlgebra.toReal`). With them
  `kineticTerm_const_ofReal_sq_div_two` can be stated for every gauge field, without `hA`.
- Optional, not needed for the masses: gauge transformations of `GaugeField` and the covariance
  of `HiggsField.covariantDerivative` under them.
