# Evidence: the Higgs vacuum and the mass term of the gauge fields

The Lean shows three things. First, the constant Higgs field with value `(0, √(v² / 2))`, where
`v² / 2 = μ² / (2 λ)`, is a minimizer of the classical Higgs potential. The vacuum expectation
value is `v = √(μ² / λ)`, where `μ²` is the squared mass parameter and `λ` is the quartic
coupling. Second, a generator of the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` sends this vacuum to
a doublet of squared norm `v² / 8 · (w₁² + w₂² + (w₃ - y)²)`, where `w₁, w₂, w₃` are the weak
isospin components of the generator and `y` is its hypercharge component. For `v ≠ 0`, that is
`μ² > 0`, the generators that annihilate the vacuum are exactly the sums of a color generator
and a multiple of the electric charge. The Lean also shows that this action of the generators
is the generator form of Physlib's action of the gauge group `SU(3) × SU(2) × U(1)` on the Higgs
doublet. Third, the kinetic term `(D_μ Φ)† (D^μ Φ)` of the Lagrangian density, evaluated on this
vacuum, is `v² / 8 · η^{μμ} (w₁_μ² + w₂_μ² + (w₃_μ - y_μ)²)`, summed over `μ`. Here
`w₁_μ, w₂_μ, w₃_μ` and `y_μ` are the components of the gauge field, with the gauge couplings
absorbed into them. The gauge couplings as separate parameters, the fields `W^±`, `Z` and the
photon, and the masses of the `W` and `Z` bosons are not yet shown.

## Setup

The potential is Physlib's `StandardModel.HiggsField.Potential`, with parameters `μ² = P.μ2` and
`λ = P.𝓵`. On a Higgs field `φ` at a spacetime point `x` it is
`V(φ, x) = -μ² |φ(x)|² + λ |φ(x)|⁴`, where `|φ(x)|²` is the squared norm of the Higgs doublet.

The gauge algebra is `StandardModel.GaugeAlgebra`, in the hermitian presentation. A generator is
a triple `a = (X, W, y)`. Here `X` is a traceless hermitian `3 × 3` matrix, `W` is a traceless
hermitian `2 × 2` matrix and `y` is a real number. The Higgs doublet is Physlib's
`StandardModel.HiggsVec`, and the vacuum with squared norm `r` is `HiggsVec.ofReal r = (0, √r)`.
Its two components are given by `StandardModel.HiggsVec.ofReal_apply_zero` and `ofReal_apply_one`
in `PhyslibFrontier/Particles/StandardModel/HiggsBoson/Basic.lean`.

## What the Lean shows: the vacuum expectation value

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

## What the Lean shows: the gauge generators acting on the vacuum

The declarations are in
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/GaugeAlgebraRepresentation.lean` and
`PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/ElectricCharge.lean`.

- `StandardModel.HiggsVec.gaugeAlgebraRepresentation` : the generator `a = (X, W, y)` acts on a
  Higgs doublet `Φ` by `T_a Φ = W Φ + (y / 2) Φ`. The factor `1/2` is the hypercharge of the
  Higgs doublet, in the normalization where the electric charge is `Q = T₃ + Y`. The color
  part `X` does not act.
- `StandardModel.HiggsVec.inner_gaugeAlgebraRepresentation` : `T_a` is hermitian,
  `⟨T_a Φ, Ψ⟩ = ⟨Φ, T_a Ψ⟩`.
- `StandardModel.HiggsVec.gaugeAlgebraRepresentation_lie` : the action obeys the commutation
  relations, `T_{[a, b]} = i (T_a T_b - T_b T_a)`, where `[a, b]` is the bracket of the
  hermitian presentation.
- `StandardModel.GaugeAlgebra.electricCharge` : the electric charge generator `Q = T₃ + Y`,
  that is `(0, σ₃ / 2, 1)`.
- `StandardModel.HiggsVec.gaugeAlgebraRepresentation_electricCharge_apply` :
  `T_Q (Φ₁, Φ₂) = (Φ₁, 0)`. So the upper component has electric charge `1` and the lower
  component is neutral.
- `StandardModel.HiggsVec.gaugeAlgebraRepresentation_ofReal_eq_zero_iff` : for `r > 0`,
  `T_a (0, √r) = 0` exactly when `a = (X, 0, 0) + y Q`.
- `StandardModel.HiggsVec.gaugeAlgebraRepresentation_sum_pauliBasis_ofReal` : for real numbers
  `w₁, w₂, w₃, y, r`, the generator `a = (X, (w₁ σ₁ + w₂ σ₂ + w₃ σ₃) / 2, y)` gives
  `T_a (0, √r) = ((w₁ - i w₂) √r / 2, (y - w₃) √r / 2)`.
- `StandardModel.HiggsVec.norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two` :
  for real numbers `w₁, w₂, w₃, y, v` and the same generator `a`,
  `|T_a (0, √(v² / 2))|² = v² / 8 · (w₁² + w₂² + (w₃ - y)²)`. The lemma
  `norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal` is the same statement for a vacuum
  `(0, √r)` with `r ≥ 0`, with `r / 4` in place of `v² / 8`.

Lean labels from `0`. The components `w₁, w₂, w₃` here are `w 0, w 1, w 2` in the Lean, and the
Pauli matrices `σ₁, σ₂, σ₃` are `pauliBasis 0, pauliBasis 1, pauliBasis 2`.

## What the Lean shows: the generators and the gauge group

Physlib has the gauge group `StandardModel.GaugeGroupI`, that is `SU(3) × SU(2) × U(1)`. Its
action on the Higgs doublet is `StandardModel.HiggsVec.repGaugeGroupI`. A group element
`(h, U, u)` acts by `Φ ↦ u³ U Φ`. The electromagnetic subgroup is
`StandardModel.GaugeGroupI.electromagnetismU1`, with elements `(1, diag(u³, ū³), u)`. The
declarations below link the generators above to these.

- `SULieAlgebra.exp` in
  `PhyslibFrontier/Mathematics/Groups/SpecialUnitary/LieAlgebra/Exponential.lean` : a traceless
  hermitian matrix `T` gives the element `exp(i T)` of `SU(n)`.
- `U1LieAlgebra.exp` in `PhyslibFrontier/Mathematics/Groups/U1LieAlgebra/Exponential.lean` : a
  real number `y` gives the phase `exp(i y)`.
- `StandardModel.GaugeAlgebra.exp` in
  `PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/Exponential.lean` : the generator
  `a = (X, W, y)` gives the group element `(exp(i X), exp(i W), exp(i y / 6))`. The factor `1/6`
  is there because the phase `u` of Physlib's `U(1)` factor acts on a field of hypercharge `Y` by
  `u^(6Y)`.
- `StandardModel.GaugeAlgebra.exp_add_smul` : for real `s` and `t`,
  `exp((s + t) a) = exp(s a) exp(t a)`.
- `StandardModel.HiggsVec.repGaugeGroupI_exp_apply` : for every generator `a` and Higgs doublet
  `Φ`, the group element `exp(a)` acts by `Φ ↦ exp(i T_a) Φ`. Here `exp(i T_a)` is the
  exponential of the linear map `i T_a` on the Higgs doublet. The lemma
  `repGaugeGroupI_exp_eq_toEuclideanLin` is the same statement with the matrix exponential
  `exp(i (W + y / 2))`.
- `StandardModel.HiggsVec.repGaugeGroupI_exp_apply_of_gaugeAlgebraRepresentation_eq_zero` : if
  `T_a Φ = 0` for a generator `a` and a Higgs doublet `Φ`, then the group element `exp(a)` leaves
  `Φ` unchanged.
- `StandardModel.GaugeAlgebra.exp_smul_electricCharge` : for every real `θ`, the group element
  `exp(θ Q)` is the element of `electromagnetismU1` with phase `u = exp(i θ / 6)`.
- `StandardModel.HiggsVec.repGaugeGroupI_exp_smul_electricCharge_ofReal` : for all real `θ` and
  `r`, the group element `exp(θ Q)` leaves the vacuum `(0, √r)` unchanged.

Apart from the hypothesis `T_a Φ = 0` stated above, these lemmas have no assumptions beyond the
types of their variables. They show that the
hypercharge `1/2` in `T_a = W + y / 2` is the one Physlib uses for the Higgs doublet, where the
`U(1)` phase acts by its third power.

## What the Lean shows: the kinetic term on the vacuum

The declarations are in `PhyslibFrontier/Particles/StandardModel/GaugeAlgebra/GaugeField.lean`,
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/CovariantDerivative.lean` and
`PhyslibFrontier/Particles/StandardModel/HiggsBoson/KineticTerm.lean`. Spacetime is Physlib's
`SpaceTime`, with Lorentz index `μ` in `Fin 1 ⊕ Fin 3`. The Minkowski metric `η` is Physlib's
`minkowskiMatrix`, with signature `(+, -, -, -)`. A Higgs field is Physlib's
`StandardModel.HiggsField`, and `HiggsField.const φ` is the constant Higgs field with value `φ`.

- `StandardModel.GaugeField` : a gauge field `A` gives a generator `A_μ(x)` of the gauge algebra
  for each spacetime point `x` and Lorentz index `μ`. The gauge couplings are absorbed into
  `A`. No smoothness is assumed.
- `StandardModel.HiggsField.covariantDerivative` : the covariant derivative of a Higgs field
  `Φ` is `D_μ Φ(x) = ∂_μ Φ(x) - i T_{A_μ(x)} Φ(x)`. Here `T_a` is the action
  `gaugeAlgebraRepresentation` above.
- `StandardModel.HiggsField.covariantDerivative_zero_gaugeField` : for `A = 0`,
  `D_μ Φ = ∂_μ Φ`.
- `StandardModel.HiggsField.covariantDerivative_add` : `D_μ (Φ + Ψ) = D_μ Φ + D_μ Ψ`.
- `StandardModel.HiggsField.covariantDerivative_const` : for a constant Higgs field with value
  `φ`, `D_μ Φ(x) = -i T_{A_μ(x)} φ`.
- `StandardModel.HiggsField.covariantDerivative_const_eq_zero_iff` : for a constant Higgs field
  with value `φ`, `D_μ Φ(x) = 0` exactly when `T_{A_μ(x)} φ = 0`.
- `StandardModel.HiggsField.kineticTerm` : the kinetic term is
  `∑_μ η^{μμ} |D_μ Φ(x)|²`. This is `(D_μ Φ)† (D^μ Φ)`, because `η` is diagonal.
- `StandardModel.HiggsField.kineticTerm_eq_time_sub_space` : the kinetic term is
  `|D_0 Φ|² - ∑_i |D_i Φ|²`, with `i` over the three space directions.
- `StandardModel.HiggsField.kineticTerm_const` : for a constant Higgs field with value `φ`, the
  kinetic term at `x` is `∑_μ η^{μμ} |T_{A_μ(x)} φ|²`.
- `StandardModel.HiggsField.kineticTerm_const_ofReal_sq_div_two` : let `v` be a real number and
  `x` a spacetime point. Assume that for every `μ` the generator `A_μ(x)` is
  `(X_μ, (w₁_μ σ₁ + w₂_μ σ₂ + w₃_μ σ₃) / 2, y_μ)`, with `X_μ` a color generator and
  `w₁_μ, w₂_μ, w₃_μ, y_μ` real numbers. Then the kinetic term of the constant Higgs field with
  value `(0, √(v² / 2))` at `x` is
  `v² / 8 · ∑_μ η^{μμ} (w₁_μ² + w₂_μ² + (w₃_μ - y_μ)²)`.

Every generator of the gauge algebra has the form assumed in the last lemma, because the Pauli
matrices are a basis of the weak isospin part. The Lean does not yet state the lemma without
this assumption. In the Lean, `w₁_μ, w₂_μ, w₃_μ` are `w μ 0, w μ 1, w μ 2`.

## Why this bears on the question

With the `SU(2)` coupling `g` and the `U(1)` coupling `g'` written out, the covariant derivative
of the Higgs doublet is
`D_μ Φ = ∂_μ Φ - i g (W¹_μ σ₁ + W²_μ σ₂ + W³_μ σ₃) / 2 Φ - i g' B_μ (1/2) Φ`. This is
`∂_μ Φ - i T_{A_μ} Φ` for the gauge field `A` with `w₁_μ = g W¹_μ`, `w₂_μ = g W²_μ`,
`w₃_μ = g W³_μ` and `y_μ = g' B_μ`. On the constant vacuum `Φ₀ = (0, √(v² / 2))`, which is the
textbook `(0, v / √2)` for `v ≥ 0`, the derivative term vanishes. With this substitution the
lemma `kineticTerm_const_ofReal_sq_div_two` reads
`v² / 8 · (g² W¹_μ W^{1μ} + g² W²_μ W^{2μ} + (g W³_μ - g' B_μ)(g W^{3μ} - g' B^μ))`. This is the
mass term of Peskin and Schroeder, Section 20.2, and of Djouadi, Section 1.1.2. The fields
`W¹, W²` get the coefficient `g² v² / 8` and the combination `g W³ - g' B` gets `v² / 8`. The
lemmas `covariantDerivative_const_eq_zero_iff` and `gaugeAlgebraRepresentation_ofReal_eq_zero_iff`
together give the massless directions. For `v ≠ 0`, `D_μ Φ₀(x) = 0` exactly when `A_μ(x)` is the
sum of a color generator and a multiple of the electric charge `Q`.

This substitution for `w₁_μ, w₂_μ, w₃_μ` and `y_μ` is made here by hand. The Lean statements
have no couplings `g` and `g'` as separate parameters, and no dimensions. The squared masses
`m_W² = g² v² / 4` and `m_Z² = (g² + g'²) v² / 4` are read off from the coefficients by hand.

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

The gauge couplings `g` and `g'` as separate parameters and the gauge bosons
`W¹_μ, W²_μ, W³_μ` and `B_μ` in their usual normalization are not formalised. The mass
eigenstates `W^±`, `Z` and the photon, and the masses `m_W = g v / 2` and
`m_Z = √(g² + g'²) v / 2`, are not formalised. That the covariant derivative transforms
covariantly under gauge transformations is not shown. The question itself is not yet stated in
Lean.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Chapter 20, Section 20.1 (the Higgs potential and its minimum, and the gauge boson mass matrix
  from the generators acting on the vacuum) and Section 20.2 (the gauge transformation of the
  Higgs doublet, the transformation that leaves the vacuum unchanged, the covariant derivative
  of the Higgs doublet and the `W` and `Z` mass terms) [ref: peskin_schroeder_qft].
- J. C. Baez and J. Huerta, *The Algebra of Grand Unified Theories*, Section 2.3.3 (the
  electromagnetic `U(1)` inside the electroweak group),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS3 [ref: baez_guts_notes].
- A. Djouadi, *The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model*, Section 1.1.2 (the covariant derivative of the Higgs doublet, the term `|D_μ Φ|²` on
  the vacuum and the `W` and `Z` masses),
  https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2 [ref: djouadi2008_anatomy].
