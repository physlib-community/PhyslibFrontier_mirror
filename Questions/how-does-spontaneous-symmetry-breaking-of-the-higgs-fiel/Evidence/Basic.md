# Evidence: the Higgs vacuum and the mass term of the gauge fields

The Lean shows six things. First, the constant Higgs field with value `(0, √(v² / 2))`, where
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
absorbed into them. Fourth, for the gauge bosons `W¹_μ, W²_μ, W³_μ` and `B_μ` in their usual
normalization, with the `SU(2)` coupling `g` and the `U(1)` coupling `g'`, this kinetic term is
`v² / 8 · η^{μμ} (g² (W¹_μ)² + g² (W²_μ)² + (g W³_μ - g' B_μ)²)`. For `g' = 0` it is
`(g v / 2)² / 2 · η^{μμ} ((W¹_μ)² + (W²_μ)² + (W³_μ)²)`, the mass term of three real vector
fields of mass `g v / 2`. Fifth, for all `g` and `g'` this kinetic term is
`m_W² η^{μμ} |W⁺_μ|² + (m_Z² / 2) η^{μμ} (Z_μ)²`, summed over `μ`. Here
`W⁺_μ = (W¹_μ - i W²_μ) / √2` is the charged `W` boson and
`Z_μ = (g W³_μ - g' B_μ) / √(g² + g'²)` is the `Z` boson. The masses are `m_W = g v / 2` and
`m_Z = √(g² + g'²) v / 2`. For `μ² > 0` and `λ > 0` their squares are `m_W² = g² μ² / (4 λ)` and
`m_Z² = (g² + g'²) μ² / (4 λ)`. Sixth, the photon `A_μ = (g' W³_μ + g B_μ) / √(g² + g'²)` and
the `Z` boson are a rotation of `W³_μ` and `B_μ`, with `(Z_μ)² + (A_μ)² = (W³_μ)² + (B_μ)²`.
For `g ≠ 0` and `v > 0`, the covariant derivative `D_μ Φ₀` of the vacuum vanishes exactly when
`W⁺_μ = 0` and `Z_μ = 0`, that is when the only gauge boson is the photon.

The question is stated in Lean in `Evidence/Challenge.lean`, as ten lemmas, and each is proved
in `Evidence/Solution.lean` from the library.

## The question in Lean

The lemmas of `Evidence/Challenge.lean` are in the namespace `ElectroweakSymmetryBreaking`. In
all of them `v = √(μ² / λ)` is the vacuum expectation value of the potential, and the vacuum is
the constant Higgs field `Φ₀ = (0, √(v² / 2))`. The notation is that of the sections below.

Spontaneous symmetry breaking, for `μ² > 0` and `λ > 0`:

- `vacuumExpectationValue_pos` : `v > 0`.
- `isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two` : a Higgs field `Φ` and a spacetime
  point `x` minimize `V(Φ, x)` exactly when `|Φ(x)|² = v² / 2`. Since `v > 0`, the field `Φ = 0`
  is not a minimum.
- `isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` : the vacuum `Φ₀` is a minimum.
- `gaugeAlgebraRepresentation_ofReal_vacuumExpectationValue_sq_div_two_eq_zero_iff` : for a
  generator `a = (X, W, y)` of the gauge algebra, `T_a (0, √(v² / 2)) = 0` exactly when
  `a = (X, 0, 0) + y Q`, with `Q` the electric charge.

The mass term, for every potential, all real `g`, `g'` and all gauge bosons:

- `kineticTerm_toGaugeField_const_ofReal_eq_chargedWBoson_add_zBoson` : at every spacetime
  point, `(D_μ Φ₀)† (D^μ Φ₀) = m_W² ∑_μ η^{μμ} |W⁺_μ|² + (m_Z² / 2) ∑_μ η^{μμ} (Z_μ)²`, with
  `m_W = g v / 2` and `m_Z = √(g² + g'²) v / 2`.
- `kineticTerm_toGaugeField_const_ofReal_of_hyperchargeCoupling_eq_zero` : assume `g' = 0`.
  Then `(D_μ Φ₀)† (D^μ Φ₀) = (m_W² / 2) ∑_μ η^{μμ} ((W¹_μ)² + (W²_μ)² + (W³_μ)²)`.

The masses, for `μ² > 0`, `λ > 0` and all real `g`, `g'`:

- `wBosonMass_vacuumExpectationValue_sq` : `m_W² = g² μ² / (4 λ)`.
- `zBosonMass_vacuumExpectationValue_sq` : `m_Z² = (g² + g'²) μ² / (4 λ)`.

The photon:

- `zBoson_sq_add_photon_sq` : assume `g² + g'² ≠ 0`. Then at every spacetime point and for every
  Lorentz index `μ`, `(Z_μ)² + (A_μ)² = (W³_μ)² + (B_μ)²`, with the photon
  `A_μ = (g' W³_μ + g B_μ) / √(g² + g'²)`.
- `covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff` : assume `μ² > 0`, `λ > 0` and
  `g ≠ 0`. Then at every spacetime point and for every Lorentz index `μ`, `D_μ Φ₀ = 0` exactly
  when `W⁺_μ = 0` and `Z_μ = 0`.

`Evidence/Solution.lean` proves each of these with one result of the library. Those results are
listed in the sections below, and most of them hold under weaker assumptions.

The question asks how spontaneous symmetry breaking gives the weak vector bosons a mass, in
terms of the Lagrangian density. The challenge reads this as the textbook derivation. The first
four lemmas are the symmetry breaking. The potential is minimized away from `Φ = 0`, and the
chosen vacuum is annihilated only by the color generators and the electric charge. The fifth
lemma is the mass term of the `W` and `Z` bosons, with the `SU(2)` coupling `g`, the `U(1)`
coupling `g'` and the vacuum expectation value `v`. The sixth is the case of the `SU(2)`
coupling alone. The next two give the masses from the parameters of the potential. A mass is
read off from the mass term in the Lagrangian density, `m² W⁺_μ W^{-μ}` for a complex vector
field and `(m² / 2) Z_μ Z^μ` for a real one. The Lean does not derive these two forms.

The two lemmas on the photon were added to the challenge after the first eight, to state the
question more fully. The eight are unchanged. The mass `m_Z` is read off from
`(m_Z² / 2) Z_μ Z^μ` only if `Z_μ` is normalized as `W³_μ` and `B_μ` are. The lemma
`zBoson_sq_add_photon_sq` states this. It shows that `Z_μ` and the photon `A_μ` are an
orthogonal rotation of `W³_μ` and `B_μ`. The question asks how the weak vector bosons get a
mass. In the derivation only they do, and the photon stays massless. The lemma
`covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff` states this. The vacuum has
`D_μ Φ₀ = 0`, so no mass term, exactly for the gauge bosons with `W⁺_μ = 0` and `Z_μ = 0`.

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
- `StandardModel.HiggsField.Potential.vacuumExpectationValue_pos` : for `μ² > 0` and `λ > 0`,
  `v > 0`.
- `StandardModel.HiggsField.Potential.isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two` :
  for `μ² ≥ 0` and `λ > 0`, a Higgs field `φ` and a spacetime point `x` minimize `V(φ, x)` over
  all Higgs fields and spacetime points exactly when `|φ(x)|² = v² / 2`.
- `StandardModel.HiggsField.Potential.isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` : for `μ² ≥ 0` and
  `λ > 0`, the constant Higgs field with value `(0, √(v² / 2))` is a minimizer of `V(φ, x)` over
  all Higgs fields and spacetime points.

Apart from `vacuumExpectationValue_pos`, the lemmas assume `μ² ≥ 0` and `λ > 0`. They give the
fields with `|Φ|² = μ² / (2 λ)` as the minimizers. The definition uses `Real.sqrt`, so `v ≥ 0`;
only `v²` enters the results. `vacuumExpectationValue_sq` gives `v = 0` when `μ² = 0`. At
`μ² = 0` the field `Φ = 0` is a minimizer.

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

## What the Lean shows: the couplings and the electroweak gauge bosons

The declarations are in
`PhyslibFrontier/Particles/StandardModel/ElectroweakCouplings/Basic.lean`, in the folder `PhyslibFrontier/Particles/StandardModel/ElectroweakGaugeBosons/`, and in the files
`GaugeAlgebraRepresentation.lean`, `CovariantDerivative.lean` and `KineticTerm.lean` named
above.

- `StandardModel.ElectroweakCouplings` : the `SU(2)` coupling `g`, its field
  `weakIsospinCoupling`, and the `U(1)` coupling `g'`, its field `hyperchargeCoupling`. They are
  real numbers. No sign is assumed, and `g' = 0` is allowed.
- `StandardModel.ElectroweakGaugeBosons` : the gauge bosons `W¹_μ, W²_μ, W³_μ`, its field
  `weakIsospinBoson`, and `B_μ`, its field `hyperchargeBoson`. Each gives a real number for
  each spacetime point and Lorentz index. No smoothness is assumed.
- `StandardModel.ElectroweakGaugeBosons.toGaugeField` : the gauge field `A` of these bosons
  with these couplings. The generator `A_μ(x)` is
  `(0, g (W¹_μ σ₁ + W²_μ σ₂ + W³_μ σ₃) / 2, g' B_μ)`, at the point `x`. It has no gluon part.
- `StandardModel.ElectroweakGaugeBosons.val_toGaugeField_apply_snd_fst` : the weak isospin part
  of `A_μ(x)` is `g / 2` times the matrix with rows `(W³_μ, W¹_μ - i W²_μ)` and
  `(W¹_μ + i W²_μ, -W³_μ)`.
- `StandardModel.HiggsVec.gaugeAlgebraRepresentation_sum_pauliBasis_apply` : for real numbers
  `w₁, w₂, w₃, y`, the generator `a = (X, (w₁ σ₁ + w₂ σ₂ + w₃ σ₃) / 2, y)` acts on every Higgs
  doublet `Φ` by `T_a Φ = (w₁ σ₁ + w₂ σ₂ + w₃ σ₃) / 2 Φ + (y / 2) Φ`.
- `StandardModel.HiggsField.covariantDerivative_toGaugeField` : for every Higgs field `Φ`, the
  covariant derivative in the gauge field `A` above is
  `D_μ Φ = ∂_μ Φ - i g (W¹_μ σ₁ + W²_μ σ₂ + W³_μ σ₃) / 2 Φ - i g' (B_μ / 2) Φ`.
- `StandardModel.HiggsField.covariantDerivative_toGaugeField_const_ofReal` : for every real
  `r`, the covariant derivative of the constant Higgs field with value `(0, √r)` is
  `D_μ Φ = -i (g (W¹_μ - i W²_μ) / 2 · √r, (g' B_μ - g W³_μ) / 2 · √r)`.
- `StandardModel.HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two` : for every real
  `v`, the kinetic term of the constant Higgs field with value `(0, √(v² / 2))` at `x` is
  `v² / 8 · ∑_μ η^{μμ} (g² (W¹_μ)² + g² (W²_μ)² + (g W³_μ - g' B_μ)²)`.
- `StandardModel.HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero` :
  assume `g' = 0`. Then this kinetic term is
  `(m_W² / 2) · ∑_μ η^{μμ} ((W¹_μ)² + (W²_μ)² + (W³_μ)²)`, with `m_W = g v / 2` the mass
  `wBosonMass` of the next section.

These lemmas hold for all real `g`, `g'` and all gauge bosons. In the Lean, `g` and `g'` are
`c.weakIsospinCoupling` and `c.hyperchargeCoupling`. The bosons `W¹_μ, W²_μ, W³_μ` at `x` are
`G.weakIsospinBoson 0 x μ`, `G.weakIsospinBoson 1 x μ` and `G.weakIsospinBoson 2 x μ`, and
`B_μ` is `G.hyperchargeBoson x μ`.

## What the Lean shows: the W and Z bosons and their masses

The fields are in `ChargedWBoson.lean` and `ZBoson.lean` in the folder
`PhyslibFrontier/Particles/StandardModel/ElectroweakGaugeBosons/`. The masses are in
`WBosonMass.lean` and `ZBosonMass.lean` in the folder
`PhyslibFrontier/Particles/StandardModel/ElectroweakCouplings/`. The last lemma is in
`KineticTerm.lean`. In all of them `v` is any real number, except in the two lemmas on the
masses at the minimum of the potential.

- `StandardModel.ElectroweakGaugeBosons.chargedWBoson` : the charged `W` boson
  `W⁺_μ = (W¹_μ - i W²_μ) / √2`, a complex number for each spacetime point and Lorentz index.
  Its complex conjugate is `W⁻_μ`.
- `StandardModel.ElectroweakGaugeBosons.chargedWBoson_re` and `chargedWBoson_im` :
  `Re W⁺_μ = W¹_μ / √2` and `Im W⁺_μ = -W²_μ / √2`.
- `StandardModel.ElectroweakGaugeBosons.norm_chargedWBoson_sq` :
  `|W⁺_μ|² = ((W¹_μ)² + (W²_μ)²) / 2`. This is `W⁺_μ W⁻_μ`.
- `StandardModel.ElectroweakGaugeBosons.zBoson` : the `Z` boson
  `Z_μ = (g W³_μ - g' B_μ) / √(g² + g'²)`, a real number for each spacetime point and Lorentz
  index. For `g = g' = 0` Lean's division by zero gives `Z_μ = 0`.
- `StandardModel.ElectroweakGaugeBosons.weakIsospinCoupling_sq_add_hyperchargeCoupling_sq_mul_zBoson_sq` :
  for all real `g` and `g'`, `(g² + g'²) (Z_μ)² = (g W³_μ - g' B_μ)²`.
- `StandardModel.ElectroweakCouplings.wBosonMass` : the mass `m_W = g v / 2`.
- `StandardModel.ElectroweakCouplings.wBosonMass_sq` : `m_W² = g² v² / 4`.
- `StandardModel.ElectroweakCouplings.wBosonMass_eq_zero_iff` : `m_W = 0` exactly when `g = 0`
  or `v = 0`.
- `StandardModel.ElectroweakCouplings.wBosonMass_nonneg` : for `g ≥ 0` and `v ≥ 0`, `m_W ≥ 0`.
- `StandardModel.ElectroweakCouplings.zBosonMass` : the mass `m_Z = √(g² + g'²) v / 2`.
- `StandardModel.ElectroweakCouplings.zBosonMass_sq` : `m_Z² = (g² + g'²) v² / 4`.
- `StandardModel.ElectroweakCouplings.zBosonMass_nonneg` : for `v ≥ 0`, `m_Z ≥ 0`.
- `StandardModel.ElectroweakCouplings.wBosonMass_sq_le_zBosonMass_sq` : `m_W² ≤ m_Z²`.
- `StandardModel.ElectroweakCouplings.wBosonMass_vacuumExpectationValue_sq` : for a potential
  with `μ² ≥ 0` and `λ > 0`, and `v = √(μ² / λ)` its vacuum expectation value,
  `m_W² = g² μ² / (4 λ)`.
- `StandardModel.ElectroweakCouplings.zBosonMass_vacuumExpectationValue_sq` : under the same
  assumptions, `m_Z² = (g² + g'²) μ² / (4 λ)`.
- `StandardModel.HiggsField.kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson` :
  for all real `g`, `g'`, `v` and all gauge bosons, the kinetic term of the constant Higgs field
  with value `(0, √(v² / 2))` at `x` is
  `m_W² · ∑_μ η^{μμ} |W⁺_μ|² + (m_Z² / 2) · ∑_μ η^{μμ} (Z_μ)²`.

The masses are in units where the reduced Planck constant and the speed of light are one. In
the Lean, `W⁺_μ` at `x` is `G.chargedWBoson x μ` and `Z_μ` is `G.zBoson c x μ`. The masses
`m_W` and `m_Z` are `c.wBosonMass v` and `c.zBosonMass v`.

## What the Lean shows: the photon

The photon is in `Photon.lean` in the folder
`PhyslibFrontier/Particles/StandardModel/ElectroweakGaugeBosons/`. The lemma on the `Z` boson is
in `ZBoson.lean` in the same folder, and the last lemma is in `CovariantDerivative.lean`.

- `StandardModel.ElectroweakGaugeBosons.photon` : the photon
  `A_μ = (g' W³_μ + g B_μ) / √(g² + g'²)`, a real number for each spacetime point and Lorentz
  index. For `g = g' = 0` Lean's division by zero gives `A_μ = 0`.
- `StandardModel.ElectroweakGaugeBosons.weakIsospinBoson_two_eq_zBoson_add_photon` : for
  `g² + g'² ≠ 0`, `W³_μ = (g Z_μ + g' A_μ) / √(g² + g'²)`.
- `StandardModel.ElectroweakGaugeBosons.hyperchargeBoson_eq_photon_sub_zBoson` : for
  `g² + g'² ≠ 0`, `B_μ = (g A_μ - g' Z_μ) / √(g² + g'²)`.
- `StandardModel.ElectroweakGaugeBosons.zBoson_sq_add_photon_sq` : for `g² + g'² ≠ 0`,
  `(Z_μ)² + (A_μ)² = (W³_μ)² + (B_μ)²`.
- `StandardModel.ElectroweakGaugeBosons.zBoson_eq_zero_iff` : for `g² + g'² ≠ 0`, `Z_μ = 0`
  exactly when `g W³_μ = g' B_μ`.
- `StandardModel.HiggsField.covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff` : for
  `g ≠ 0` and `r > 0`, the covariant derivative of the constant Higgs field with value
  `(0, √r)` satisfies `D_μ Φ(x) = 0` exactly when `W⁺_μ(x) = 0` and `Z_μ(x) = 0`.

In the Lean, `A_μ` at `x` is `G.photon c x μ`. The hypothesis `g² + g'² ≠ 0` says that `g` and
`g'` are not both zero. From this section on, `A_μ` is the photon. It is not the generator
`A_μ(x)` of a general gauge field `A` of the sections above.

## Why this bears on the question

The covariant derivative proved in `covariantDerivative_toGaugeField` is the one of Peskin and
Schroeder, Section 20.2, for a doublet of hypercharge `1/2`. It is also the one of Djouadi,
Section 1.1.2, who writes `g₂, g₁` for `g, g'` and uses a hypercharge twice the one here. So
the gauge bosons and the couplings are in the usual normalization.

On the constant vacuum `Φ₀ = (0, √(v² / 2))`, which is the textbook `(0, v / √2)` for `v ≥ 0`,
the derivative term vanishes. The lemma `kineticTerm_toGaugeField_const_ofReal_sq_div_two`
gives `(D_μ Φ₀)† (D^μ Φ₀)` as
`v² / 8 · (g² W¹_μ W^{1μ} + g² W²_μ W^{2μ} + (g W³_μ - g' B_μ)(g W^{3μ} - g' B^μ))`. This is the
mass term of Peskin and Schroeder, Section 20.2, and of Djouadi, Section 1.1.2. It is quadratic
in the gauge bosons, has no derivatives, and is proportional to `v²`. So it is there only
because the vacuum expectation value is not zero.

A real vector field `V_μ` of mass `m` has the mass term `(m² / 2) V_μ V^μ` in the Lagrangian
density. For `g' = 0`, the lemma
`kineticTerm_toGaugeField_const_ofReal_sq_div_two_of_hyperchargeCoupling_eq_zero` shows that each of
`W¹, W², W³` has this term with `m = g v / 2`. This is the `W` mass from the vacuum expectation
value and the `SU(2)` coupling alone.

For all `g` and `g'`, the lemma
`kineticTerm_toGaugeField_const_ofReal_sq_div_two_eq_chargedWBoson_add_zBoson` writes the same
term as `m_W² W⁺_μ W^{-μ} + (m_Z² / 2) Z_μ Z^μ`. This is Djouadi, Section 1.1.2, equation
(1.36), with the fields of equation (1.35) and the masses of equation (1.37). A complex vector
field of mass `m` has the mass term `m² W⁺_μ W^{-μ}`, and a real one has `(m² / 2) Z_μ Z^μ`. So
the charged `W` boson has mass `m_W = g v / 2`, from the vacuum expectation value and the
`SU(2)` coupling. With the `U(1)` coupling, the `Z` boson has mass `m_Z = √(g² + g'²) v / 2`.
Both masses vanish for `v = 0`.

The photon is the field `A_μ` of Peskin and Schroeder, Section 20.2. The lemmas
`weakIsospinBoson_two_eq_zBoson_add_photon` and `hyperchargeBoson_eq_photon_sub_zBoson` give
`W³_μ` and `B_μ` back from `Z_μ` and `A_μ`. With `cos θ_W = g / √(g² + g'²)` and
`sin θ_W = g' / √(g² + g'²)` they are the rotation by the weak mixing angle `θ_W` of that
section. The lemma `zBoson_sq_add_photon_sq` shows that the rotation is orthogonal. So `Z_μ`
and `A_μ` are normalized as `W³_μ` and `B_μ` are, and `m_Z` is the mass of a normalized field.
The mass term above has no `A_μ`. So the photon has no mass term. The lemma
`covariantDerivative_toGaugeField_const_ofReal_eq_zero_iff` states this without the mass term.
For `g ≠ 0` and `v > 0`, the vacuum has `D_μ Φ₀(x) = 0` exactly when `W⁺_μ(x) = 0` and
`Z_μ(x) = 0`. By the two lemmas on `W³_μ` and `B_μ`, the gauge bosons at `x` are then
`W¹_μ = W²_μ = 0`, `W³_μ = g' A_μ / √(g² + g'²)` and `B_μ = g A_μ / √(g² + g'²)`, a photon alone.

The lemmas `covariantDerivative_const_eq_zero_iff` and `gaugeAlgebraRepresentation_ofReal_eq_zero_iff`
together give the massless directions for a general gauge field. For `v ≠ 0`, `D_μ Φ₀(x) = 0`
exactly when the generator of the gauge field at `x` for the index `μ` is the sum of a color
generator and a multiple of the electric charge `Q`.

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

## What is not shown

The ten lemmas of the challenge cover what the question asks. They give the symmetry breaking,
the mass term of the gauge bosons in the Lagrangian density, and the masses of the `W` and `Z`
bosons from the vacuum expectation value and the couplings `g` and `g'`. The question allows a
derivation in terms of the Lagrangian density alone. So the masses are read off from the mass
terms `m² W⁺_μ W^{-μ}` and `(m² / 2) Z_μ Z^μ`. These two forms are not derived in Lean from a
field equation.

The Lean does not show the following, which the question does not ask for. The weak mixing
angle is not a Lean definition, so the relation `m_W = m_Z cos θ_W` is not stated. The Lean does
not show that the photon couples to the electric charge, with the coupling
`e = g g' / √(g² + g'²)`. The field `W⁻_μ` is not a separate Lean definition. The kinetic term
is evaluated on the vacuum only. The Lean does not expand it in a fluctuation of the Higgs field
around the vacuum, which would give the couplings of the Higgs boson to the `W` and `Z` bosons.
The couplings, the gauge bosons and the masses have no dimensions in the Lean. That the
covariant derivative transforms covariantly under gauge transformations is not shown.

## References

- Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*,
  Chapter 20, Section 20.1 (the Higgs potential and its minimum, and the gauge boson mass matrix
  from the generators acting on the vacuum) and Section 20.2 (the gauge transformation of the
  Higgs doublet, the transformation that leaves the vacuum unchanged, the covariant derivative
  of the Higgs doublet, the `W` and `Z` mass terms, the photon `A_μ` orthogonal to `Z_μ` and the
  rotation by the weak mixing angle) [ref: peskin_schroeder_qft].
- J. C. Baez and J. Huerta, *The Algebra of Grand Unified Theories*, Section 2.3.3 (the
  electromagnetic `U(1)` inside the electroweak group),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS3 [ref: baez_guts_notes].
- A. Djouadi, *The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model*, Section 1.1.1 (the gauge bosons `W^a_μ` and `B_μ` and the couplings, written there
  `g₂` and `g₁`), https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS1, and
  Section 1.1.2 (the covariant derivative of the Higgs doublet, the term `|D_μ Φ|²` on
  the vacuum, the fields `W^±` and `Z` in equation (1.35), the mass terms in equation (1.36)
  and the `W` and `Z` masses in equation (1.37)),
  https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2 [ref: djouadi2008_anatomy].
