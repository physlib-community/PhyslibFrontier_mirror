/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.ScalarField.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.DisplacedState
/-!

# Coherent states of a quantum scalar field and their classical limit

## i. Overview

A classical scalar field at a fixed time is given by the field `φ` and its canonical momentum `π`.
The quantum state closest to it is a coherent state. It is the vacuum, displaced so that the field
has the mean value `φ` and the momentum has the mean value `π`.

In a coherent state, the expectation value of the Weyl operator `W ℏ x` is the classical value
`e^{i(∫ f φ + ∫ g π)}` times the expectation value in the vacuum, for a pair `x = (f, g)` of test
functions. The second factor comes from the vacuum fluctuations of the field.

The vacuum of a free field is quasi-free, which means that its fluctuations are Gaussian. The size
of the fluctuations is given by a bilinear form, the covariance. It is proportional to Planck's
constant, so we write it as `|ℏ| • η`. The vacuum expectation value of `W ℏ x` is then
`e^{-|ℏ| η(x, x)/4}`, which tends to one as `ℏ → 0`. So in the classical limit the expectation
values in the coherent state are those of the classical field, without fluctuations.

The same holds for the smeared field operators themselves. In a coherent state the mean of the field
operator of `x` is exactly `∫ f φ + ∫ g π`. As `ℏ → 0`, the correlation functions of the field
operators tend to the products of these classical values.

The classical limit is proved for any quantum scalar field with such vacuum states. The expected
example is the vacuum of the free field. `WeylSystem.HbarFamily.quasiFreeRepresentation` builds a
field from a covariance and a time reversal, and the covariance of the free field is not yet
constructed. The twisted regular representation, which is an example for the commutators in
`PhyslibFrontier/QFT/ScalarField/Basic.lean`, has no quasi-free vacuum.

## ii. Key results

- `QuantumScalarField.coherentState` : the vacuum displaced to a classical field.
- `QuantumScalarField.inner_coherentState_apply_coherentState` : the expectation values of the Weyl
  operators in a coherent state.
- `QuantumScalarField.tendsto_inner_coherentState_apply_coherentState` : as `ℏ → 0` they tend to the
  values for the classical field.
- `QuantumScalarField.tendsto_inner_coherentState_prod_ofFn_apply_coherentState` : the same for
  products of Weyl operators.
- `QuantumScalarField.inner_coherentState_generator` : the mean of a smeared field operator in a
  coherent state is the smeared classical field.
- `QuantumScalarField.tendsto_inner_coherentState_prod_generator` : the correlation functions of the
  field operators tend to the products of the smeared classical fields.

- `QuantumScalarField.tendsto_inner_coherentState_scaledCommutator` : the mean scaled
  commutator tends to the classical bracket of the exponentiated smeared fields.

## iii. Table of contents

- A. Coherent states
- B. The classical limit of coherent states
- C. The field operators in coherent states

## iv. References

* N. P. Landsman, Between classical and quantum, Section 5.1, equation (5.3) (as `ℏ → 0`, the
  expectation value of a quantized observable in the coherent state at a phase-space point tends
  to the value of the classical observable at that point),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.E3. [ref: landsman_2005]
* K. Hepp, The classical limit for quantum mechanical correlation functions, Commun. Math. Phys. 35
  (1974), 265–277, abstract on p. 265 (the classical limit of products of
  Weyl operators in coherent states, also for boson fields). Hepp includes the time evolution, which
  is not treated here.
  https://projecteuclid.org/euclid.cmp/1103859623, https://doi.org/10.1007/BF01646348.
  [ref: hepp_1974]
* N. P. Landsman, Between classical and quantum, Section 5.2, equation (5.20) and the text after it
  (the same limit with time evolution, first established by Hepp),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.E20. [ref: landsman_2005]
* Wikipedia contributors, Coherent state, section Quantum mechanical definition (a coherent state
  is the vacuum displaced to a point of phase space).
  <https://en.wikipedia.org/wiki/Coherent_state#Quantum_mechanical_definition>.
  [ref: wikipedia_coherent_state]

-/

@[expose] public section

namespace QuantumScalarField

open Complex Filter QuantumMechanics ScalarField Topology
open scoped InnerProductSpace SchwartzMap

variable {d : ℕ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Coherent states

-/

/-- The coherent state of a quantum scalar field for the classical field `φ` with canonical momentum
`π`, at the value `ℏ` of Planck's constant. It is the vacuum `Ω`, displaced to the phase-space point
`(π, -φ)`. It is meant for `ℏ ≠ 0`. -/
noncomputable def coherentState (W : QuantumScalarField d (H →L[ℂ] H)) (ℏ : ℝ)
    (π φ : 𝓢(Space d, ℝ)) (Ω : H) : H :=
  W.displacedState ℏ (π, -φ) Ω

/-- For `ℏ ≠ 0`, the expectation value of the Weyl operator `W ℏ x` in the coherent state of the
classical field `φ` with canonical momentum `π` is `e^{i smearedField x π φ}` times its expectation
value in the vacuum `Ω`. The first factor is the value for the classical field. -/
lemma inner_coherentState_apply_coherentState (W : QuantumScalarField d (H →L[ℂ] H)) {ℏ : ℝ}
    (hℏ : ℏ ≠ 0) (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) (Ω : H) :
    ⟪W.coherentState ℏ π φ Ω, W ℏ x (W.coherentState ℏ π φ Ω)⟫_ℂ =
      cexp (I * smearedField x (π.toLp 2) (φ.toLp 2)) * ⟪Ω, W ℏ x Ω⟫_ℂ := by
  rw [smearedField_toLp]
  exact W.inner_displacedState_apply_displacedState (symplecticForm_isAlt d) hℏ _ x Ω

/-!

## B. The classical limit of coherent states

-/

/-- The classical limit of the coherent states of a quantum scalar field. As `ℏ → 0`, the
expectation value of the Weyl operator `W ℏ x` in the coherent state of the classical field `φ` with
canonical momentum `π` tends to `e^{i smearedField x π φ}`, its value for the classical field. The
vacuum states `Ω ℏ` are assumed quasi-free with covariance `|ℏ| • η`. This means that their
fluctuations are Gaussian, with `⟨Ω ℏ, W ℏ x (Ω ℏ)⟩ = e^{-|ℏ| η(x, x)/4}`. This kind of limit is due
to Hepp (1974). -/
lemma tendsto_inner_coherentState_apply_coherentState (W : QuantumScalarField d (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))} {Ω : ℝ → H}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ω ℏ))
    (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) :
    Tendsto (fun ℏ : ℝ =>
        ⟪W.coherentState ℏ π φ (Ω ℏ), W ℏ x (W.coherentState ℏ π φ (Ω ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * smearedField x (π.toLp 2) (φ.toLp 2)))) := by
  rw [smearedField_toLp]
  exact W.tendsto_inner_displacedState_apply_displacedState (symplecticForm_isAlt d) hΩ _ x

/-- In the coherent states of a quantum scalar field, the expectation value of a product of Weyl
operators `W ℏ (x i)` tends to the product of the values `e^{i smearedField (x i) π φ}` for the
classical field `φ` with canonical momentum `π`, as `ℏ → 0`. So the field has no fluctuations in the
classical limit. The vacuum states `Ω ℏ` are assumed quasi-free with covariance `|ℏ| • η`. This
means that their fluctuations are Gaussian, with `⟨Ω ℏ, W ℏ x (Ω ℏ)⟩ = e^{-|ℏ| η(x, x)/4}`. This
kind of limit is due to Hepp (1974). -/
lemma tendsto_inner_coherentState_prod_ofFn_apply_coherentState
    (W : QuantumScalarField d (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))} {Ω : ℝ → H}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ω ℏ))
    {n : ℕ} (x : Fin n → 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) :
    Tendsto (fun ℏ : ℝ => ⟪W.coherentState ℏ π φ (Ω ℏ),
        (List.ofFn fun i => W ℏ (x i)).prod (W.coherentState ℏ π φ (Ω ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (∏ i, cexp (I * smearedField (x i) (π.toLp 2) (φ.toLp 2)))) := by
  simp only [smearedField_toLp]
  exact W.tendsto_inner_displacedState_prod_ofFn_apply_displacedState (symplecticForm_isAlt d) hΩ
    _ x

/-- As the reduced Planck constant `ℏ` tends to zero with quasi-free vacuum covariance
proportional to `|ℏ|`, the mean Weyl commutator divided by `iℏ` in a scalar coherent state tends
to the Poisson bracket of the exponentiated smeared fields at the classical field data. -/
lemma tendsto_inner_coherentState_scaledCommutator (W : QuantumScalarField d (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))} {Ω : ℝ → H}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ω ℏ))
    (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) :
    Tendsto (fun ℏ : ℝ => ⟪W.coherentState ℏ π φ (Ω ℏ),
      W.scaledCommutator ℏ x y (W.coherentState ℏ π φ (Ω ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (ClassicalMechanics.complexPoissonBracket
        (fun r s => cexp (I * smearedField x r s)) (fun r s => cexp (I * smearedField y r s))
        (π.toLp 2) (φ.toLp 2))) := by
  rw [complexPoissonBracket_exp_smearedField, smearedField_toLp, smearedField_toLp]
  exact W.tendsto_inner_displacedState_scaledCommutator (symplecticForm_isAlt d) hΩ _ x y

/-!

## C. The field operators in coherent states

The smeared field operator of a pair `x = (f, g)` of test functions is the generator
`(W ℏ).generator x` of the Weyl operators `W ℏ (t x)`, for a real parameter `t`. It is the quantum
counterpart of the smeared classical field `∫ f φ + ∫ g π`.

-/

/-- In a coherent state of a quantum scalar field, the mean of a smeared field operator is the
smeared classical field, for every `ℏ ≠ 0`. The coherent state is at the classical field `φ` with
canonical momentum `π`. For a pair `x = (f, g)` of test functions, the mean of the field operator of
`x` is `smearedField x π φ`, that is `∫ f φ + ∫ g π`. The vacuum `Ω` is assumed quasi-free, and `χ`
is the field operator applied to the coherent state. -/
lemma inner_coherentState_generator (W : QuantumScalarField d (H →L[ℂ] H)) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    {η : LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))} {Ω : H}
    (hΩ : (W ℏ).IsQuasiFree η Ω) (x : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ))
    {χ : H} (hχ : (W.coherentState ℏ π φ Ω, χ) ∈ ((W ℏ).generator x).graph) :
    ⟪W.coherentState ℏ π φ Ω, χ⟫_ℂ = smearedField x (π.toLp 2) (φ.toLp 2) := by
  rw [smearedField_toLp]
  exact W.inner_displacedState_generator (symplecticForm_isAlt d) hℏ hΩ _ x hχ

/-- Classical field theory as the limit of quantum field theory, for correlation functions in
coherent states. Let `x₁, …, xₙ` be pairs of test functions. The coherent states are at the
classical field `φ` with canonical momentum `π`. As `ℏ → 0`, the correlation of the smeared field
operators of `x₁, …, xₙ` tends to the product of the smeared classical fields
`smearedField (x i) π φ`. The vacuum states `Ω ℏ` are assumed quasi-free with covariance `|ℏ| • η`,
and `χ ℏ` is the product of the field operators applied to the coherent state. -/
lemma tendsto_inner_coherentState_prod_generator (W : QuantumScalarField d (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ))} {Ω : ℝ → H}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ω ℏ))
    {n : ℕ} (x : Fin n → 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) (π φ : 𝓢(Space d, ℝ)) {χ : ℝ → H}
    (hχ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W.coherentState ℏ π φ (Ω ℏ), χ ℏ) ∈
      (List.ofFn fun i => (W ℏ).generator (x i)).prod.graph) :
    Tendsto (fun ℏ : ℝ => ⟪W.coherentState ℏ π φ (Ω ℏ), χ ℏ⟫_ℂ) (𝓝[≠] 0)
      (𝓝 (∏ i, (smearedField (x i) (π.toLp 2) (φ.toLp 2) : ℂ))) := by
  simp only [smearedField_toLp]
  exact W.tendsto_inner_displacedState_prod_generator (symplecticForm_isAlt d) hΩ _ x hχ

end QuantumScalarField
