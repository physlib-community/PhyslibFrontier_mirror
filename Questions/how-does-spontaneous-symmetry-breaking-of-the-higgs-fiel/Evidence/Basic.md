# Evidence: the Higgs vacuum and the gauge generators acting on it

The Lean shows two things. First, the constant Higgs field with value `(0, √(v² / 2))`, where
`v² / 2 = μ² / (2 λ)`, is a minimizer of the classical Higgs potential. The vacuum expectation
value is `v = √(μ² / λ)`, where `μ²` is the squared mass parameter and `λ` is the quartic
coupling. Second, a generator of the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` sends this vacuum to
a doublet of squared norm `v² / 8 · (w₁² + w₂² + (w₃ - y)²)`, where `w₁, w₂, w₃` are the weak
isospin components of the generator and `y` is its hypercharge component. For `v ≠ 0`, that is
`μ² > 0`, the generators that annihilate the vacuum are exactly the sums of a color generator
and a multiple of the electric charge. The Lean also shows that this action of the generators
is the generator form of Physlib's action of the gauge group `SU(3) × SU(2) × U(1)` on the Higgs
doublet. The gauge fields, the covariant derivative and the masses of the `W` and `Z` bosons are
not yet shown.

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

## Why this bears on the question

In natural units the covariant derivative of the Higgs doublet is
`D_μ Φ = ∂_μ Φ - i g (W¹_μ σ₁ + W²_μ σ₂ + W³_μ σ₃) / 2 Φ - i g' B_μ (1/2) Φ`, with `SU(2)`
coupling `g` and `U(1)` coupling `g'`. This is `∂_μ Φ - i T_a Φ` for the generator `a` with
`w₁ = g W¹_μ`, `w₂ = g W²_μ`, `w₃ = g W³_μ` and `y = g' B_μ`. On the constant vacuum
`Φ₀ = (0, √(v² / 2))`, which is the textbook `(0, v / √2)` for `v ≥ 0`, the derivative term
vanishes. So the kinetic term `|D_μ Φ₀|²` is the Lorentz contraction of the squared norms
`|T_a Φ₀|²`, one for each value of the index `μ`. With this substitution the last lemma reads
`v² / 8 · (g² (W¹)² + g² (W²)² + (g W³ - g' B)²)`, which is the mass term of Peskin and
Schroeder, Section 20.2. The fields `W¹, W²` get the coefficient `g² v² / 8`, the combination
`g W³ - g' B` gets `v² / 8`, and the generators `y Q` of the photon give zero.

This substitution for `w₁, w₂, w₃` and `y` is made here by hand. The Lean statements are about
real numbers, with no couplings, Lorentz index, spacetime dependence or dimensions.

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

The gauge couplings `g` and `g'`, the gauge fields `W¹_μ, W²_μ, W³_μ` and `B_μ` with their
Lorentz index and spacetime dependence, the covariant derivative of the Higgs field and the
kinetic term of the Lagrangian density are not formalised. The mass eigenstates `W^±`, `Z` and the photon, and the
masses `m_W = g v / 2` and `m_Z = √(g² + g'²) v / 2`, are not formalised. The question itself is
not yet stated in Lean.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Chapter 20, Section 20.1 (the Higgs potential and its minimum, and the gauge boson mass matrix
  from the generators acting on the vacuum) and Section 20.2 (the gauge transformation of the
  Higgs doublet, the transformation that leaves the vacuum unchanged, the covariant derivative
  of the Higgs doublet and the `W` and `Z` mass terms) [ref: peskin_schroeder_qft].
- J. C. Baez and J. Huerta, *The Algebra of Grand Unified Theories*, Section 2.3.3 (the
  electromagnetic `U(1)` inside the electroweak group),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS3 [ref: baez_guts_notes].
