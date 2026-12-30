/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.ScaledCommutator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.WickRule
/-!

# Displaced states and their classical limit

## i. Overview

A pure state of a classical system is a point `ξ` of its phase space. Every observable has a
definite value there. In the notation of `WeylSystem.HbarFamily`, the linear observable `A_cl(x)`
has the value `ω(ξ, x)` at `ξ`. The plane wave `e^{iA_cl(x)}` has the value `e^{iω(ξ, x)}`.

Quantum states come close to such a point when Planck's constant `ℏ` is small. Let `W` be a family
of Weyl systems on a Hilbert space, one for each value of `ℏ`. Start from a state `Ψ` that sits at
the origin of phase space, such as the ground state of a harmonic oscillator. The Weyl operator
`W ℏ (ℏ⁻¹ • ξ)` moves it to the point `ξ`. The result is the displaced state
`W.displacedState ℏ ξ Ψ`. For a particle, this Weyl operator is the displacement operator
`e^{i(p·Q - q·P)/ℏ}`. It moves a wave packet to the position `q` and gives it the momentum `p`.
A displaced ground state is called a coherent state. For a particle it is a Gaussian wave packet
(Landsman, Section 4.2).

In the displaced state, the expectation value of `W ℏ x` is the classical value `e^{iω(ξ, x)}`
times its expectation value in `Ψ`. The second factor comes from the quantum fluctuations of `Ψ`.
For a quasi-free state `Ψ` with covariance `|ℏ| • η` it is `e^{-|ℏ| η(x, x)/4}`, which tends to one
as `ℏ → 0`. So in the classical limit the expectation value of `W ℏ x` is the value of the classical
plane wave at `ξ`. The expectation value of a product of Weyl operators tends to the product of
their classical values. So the limit has no fluctuations. It is the classical state `ξ`
(Landsman, Section 5.1).

The same holds for the field operators `Φ(x)`, the generators of the Weyl operators. In a
displaced quasi-free state the mean of `Φ(x)` is exactly `ω(ξ, x)`. All correlation functions of the
fields tend to the products of the classical values as `ℏ → 0`.

For a particle in `n` dimensions, the vector `ξ = (p, -q)` stands for the phase-space point with
momentum `p` and position `q`. There `ω(ξ, x)` is the value
`ClassicalMechanics.linearObservable x p q` of the linear observable. An example of such a family,
with its ground states, is `WeylSystem.HbarFamily.schrodingerRepresentation`.

A linear dynamics of the classical system moves each phase-space point `ξ` to a point `S ξ`, with
`S` a linear map. A unitary operator `U` carries out this dynamics in the quantum theory if it turns
each Weyl operator `W ℏ x` into `W ℏ (S x)`, as `U (W ℏ x ψ) = W ℏ (S x) (U ψ)`. Then `U` maps the
state `Ψ` displaced to `ξ` to the state `U Ψ` displaced to `S ξ`. So if `U` also fixes `Ψ`, the
displaced states follow the classical motion exactly, for every `ℏ`. In the limit `ℏ → 0` the
expectation values in the evolved state are the classical values at `S ξ`. An example is the
harmonic oscillator, in
`PhyslibFrontier/QuantumMechanics/HarmonicOscillator/QuantumEvolution.lean`.

## ii. Key results

- `WeylSystem.HbarFamily.displacedState` : the state `W ℏ (ℏ⁻¹ • ξ) Ψ`, which is `Ψ` displaced to
  the phase-space point `ξ`.
- `WeylSystem.HbarFamily.inner_displacedState_apply_displacedState` : in a displaced state, the
  expectation value of `W ℏ x` is `e^{iω(ξ, x)}` times its expectation value in `Ψ`.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_apply_displacedState` : for displaced
  quasi-free states, the expectation value of `W ℏ x` tends to `e^{iω(ξ, x)}` as `ℏ → 0`.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_prod_ofFn_apply_displacedState` : the
  expectation value of a product of Weyl operators tends to the product of the classical values.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_apply_displacedState_linearObservable` : the
  limit for a particle, with the classical plane wave of `ClassicalMechanics.linearObservable`.
- `WeylSystem.HbarFamily.map_displacedState` : a unitary operator that carries out a linear dynamics
  `S` maps the displaced state at `ξ` to a displaced state at `S ξ`.
- `WeylSystem.HbarFamily.tendsto_inner_map_displacedState` : the classical limit of evolved
  displaced states is the classical state at `S ξ`.
- `WeylSystem.HbarFamily.inner_displacedState_generator` : the mean of a field operator in a
  displaced quasi-free state is its classical value.
- `WeylSystem.HbarFamily.inner_displacedState_prod_generator` : Wick's rule in a displaced state,
  with the classical values and the two-point functions proportional to `ℏ`.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_prod_generator` : the correlation functions
  of the fields tend to the products of the classical values as `ℏ → 0`.

- `WeylSystem.HbarFamily.tendsto_inner_displacedState_scaledCommutator_linearObservable` :
  the mean scaled commutator tends to the classical plane-wave bracket for a particle.

## iii. Table of contents

- A. Displaced states
- B. The classical limit of displaced quasi-free states
- C. The classical limit for a particle
- D. Displaced states under a linear dynamics
- E. Field operators in displaced states

## iv. References

* N. P. Landsman, Between classical and quantum, Section 4.2, equation (4.20) (the coherent
  states of a particle, Gaussian wave packets labelled by a phase-space point `(p, q)`),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S4.SS2. [ref: landsman_2005]
* N. P. Landsman, Between classical and quantum, Section 5.1, equation (5.3) (as `ℏ → 0`, the
  expectation value of a quantized observable in the coherent state at a phase-space point tends
  to the value of the classical observable at that point),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.E3. [ref: landsman_2005]
* K. Hepp, The classical limit for quantum mechanical correlation functions, Commun. Math. Phys. 35
  (1974), 265–277, abstract on p. 265 (the classical limit of products of Weyl operators in coherent
  states). Hepp treats general time evolutions; only linear dynamics are treated here.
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

namespace QuantumMechanics

namespace WeylSystem

namespace HbarFamily

open Complex Filter Topology
open scoped InnerProductSpace

variable? {V : Type*} [PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Displaced states

-/

/-- The state `Ψ` displaced to the phase-space point `ξ`, at the value `ℏ` of Planck's constant.
It is `W ℏ (ℏ⁻¹ • ξ) Ψ`, and it is meant for `ℏ ≠ 0`. For a particle, `W ℏ (ℏ⁻¹ • ξ)` is the
displacement operator `e^{i(p·Q - q·P)/ℏ}` to the position `q` and the momentum `p`, with
`ξ = (p, -q)`. -/
noncomputable def displacedState (W : HbarFamily ω (H →L[ℂ] H)) (ℏ : ℝ) (ξ : V) (Ψ : H) : H :=
  W ℏ (ℏ⁻¹ • ξ) Ψ

lemma displacedState_eq (W : HbarFamily ω (H →L[ℂ] H)) (ℏ : ℝ) (ξ : V) (Ψ : H) :
    W.displacedState ℏ ξ Ψ = W ℏ (ℏ⁻¹ • ξ) Ψ := rfl

/-- For an antisymmetric form `ω`, a displaced state has the same norm as the original state. -/
lemma norm_displacedState (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H)) (ℏ : ℝ) (ξ : V)
    (Ψ : H) : ‖W.displacedState ℏ ξ Ψ‖ = ‖Ψ‖ :=
  (W ℏ).norm_apply_apply (hω.smul ℏ) _ Ψ

/-- For an antisymmetric form `ω` and `ℏ ≠ 0`, the expectation value of the Weyl operator `W ℏ x`
in the state `Ψ` displaced to the phase-space point `ξ` is `e^{iω(ξ, x)}` times its expectation
value in `Ψ`. The first factor is the value at `ξ` of the classical plane wave. -/
lemma inner_displacedState_apply_displacedState (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H))
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ξ x : V) (Ψ : H) :
    ⟪W.displacedState ℏ ξ Ψ, W ℏ x (W.displacedState ℏ ξ Ψ)⟫_ℂ =
      cexp (I * ω ξ x) * ⟪Ψ, W ℏ x Ψ⟫_ℂ := by
  rw [displacedState_eq, (W ℏ).inner_apply_apply_apply (hω.smul ℏ)]
  simp [hℏ]

/-!

## B. The classical limit of displaced quasi-free states

The states `Ψ ℏ` below are quasi-free with covariance `|ℏ| • η`, for a bilinear form `η` on phase
space. The ground state of a harmonic oscillator is of this kind, since its fluctuations are
proportional to Planck's constant. The absolute value is there because `ℏ` runs over all real
numbers, and a covariance is nonnegative.

-/

/-- For an antisymmetric form `ω` and quasi-free states `Ψ ℏ` with covariance `|ℏ| • η`, displaced
to the phase-space point `ξ`, the expectation value of the Weyl operator `W ℏ x` tends to the
value `e^{iω(ξ, x)}` of the classical plane wave at `ξ` as `ℏ → 0`. For coherent states this limit
is due to Hepp (1974). -/
lemma tendsto_inner_displacedState_apply_displacedState (hω : ω.IsAlt)
    (W : HbarFamily ω (H →L[ℂ] H)) {η : LinearMap.BilinForm ℝ V} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ)) (ξ x : V) :
    Tendsto (fun ℏ : ℝ =>
        ⟪W.displacedState ℏ ξ (Ψ ℏ), W ℏ x (W.displacedState ℏ ξ (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * ω ξ x))) := by
  have hc : Continuous fun ℏ : ℝ =>
      cexp (I * ω ξ x) * cexp (-((|ℏ| * η x x : ℝ) : ℂ) / 4) := by
    fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [abs_zero, zero_mul, ofReal_zero, neg_zero, zero_div, Complex.exp_zero, mul_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun ℏ hℏ => ?_)
  simp only [inner_displacedState_apply_displacedState hω W hℏ, hΨ ℏ hℏ x, LinearMap.smul_apply,
    smul_eq_mul]

/-- For an antisymmetric form `ω` and quasi-free states `Ψ ℏ` with covariance `|ℏ| • η`, displaced
to the phase-space point `ξ`, the expectation value of a product of Weyl operators `W ℏ (x i)`
tends to the product of the classical values `e^{iω(ξ, x i)}` as `ℏ → 0`. So the displaced states
have no fluctuations in the classical limit. For coherent states this limit is due to
Hepp (1974). -/
lemma tendsto_inner_displacedState_prod_ofFn_apply_displacedState (hω : ω.IsAlt)
    (W : HbarFamily ω (H →L[ℂ] H)) {η : LinearMap.BilinForm ℝ V} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ)) (ξ : V) {n : ℕ} (x : Fin n → V) :
    Tendsto (fun ℏ : ℝ => ⟪W.displacedState ℏ ξ (Ψ ℏ),
        (List.ofFn fun i => W ℏ (x i)).prod (W.displacedState ℏ ξ (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (∏ i, cexp (I * ω ξ (x i)))) := by
  have hc : Continuous fun ℏ : ℝ =>
      cexp (-(I * (∑ i, ∑ j ∈ Finset.Ioi i, (ℏ • ω) (x i) (x j) : ℝ)) / 2) := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have h := ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul
    (tendsto_inner_displacedState_apply_displacedState hω W hΨ ξ (∑ i, x i))
  convert h using 2 with ℏ
  · rw [(W ℏ).prod_ofFn_apply, smul_apply, inner_smul_right]
  · simp [← exp_sum, Finset.mul_sum]

/-- As the reduced Planck constant `ℏ` tends to zero with quasi-free covariance proportional
to `|ℏ|`, the mean Weyl commutator divided by `iℏ` in a displaced state tends to minus the
symplectic pairing times the product of the classical phase factors. -/
lemma tendsto_inner_displacedState_scaledCommutator (hω : ω.IsAlt)
    (W : HbarFamily ω (H →L[ℂ] H)) {η : LinearMap.BilinForm ℝ V} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ)) (ξ x y : V) :
    Tendsto (fun ℏ : ℝ => ⟪W.displacedState ℏ ξ (Ψ ℏ),
      W.scaledCommutator ℏ x y (W.displacedState ℏ ξ (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (-(ω x y : ℂ) * cexp (I * ω ξ x) * cexp (I * ω ξ y))) := by
  have hn (ℏ : ℝ) (h : ℏ ≠ 0) : ‖W.displacedState ℏ ξ (Ψ ℏ)‖ = 1 := by
    rw [W.norm_displacedState hω, (hΨ ℏ h).norm_eq_one]
  simpa only [map_add, ofReal_add, mul_add, Complex.exp_add, mul_assoc] using
    W.tendsto_inner_scaledCommutator hω hn x y
      (W.tendsto_inner_displacedState_apply_displacedState hω hΨ ξ (x + y))

/-!

## C. The classical limit for a particle

-/

/-- For a particle in `n` dimensions and quasi-free states `Ψ ℏ` with covariance `|ℏ| • η`,
displaced to the position `q` and the momentum `p`, the expectation value of the Weyl operator
`W ℏ x` tends to the classical plane wave `e^{i linearObservable x p q}` as `ℏ → 0`. For coherent
states this limit is due to Hepp (1974). -/
lemma tendsto_inner_displacedState_apply_displacedState_linearObservable {n : ℕ}
    (W : HbarFamily (Space.symplecticForm n) (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (Space n × Space n)} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ))
    (x : Space n × Space n) (p q : Space n) :
    Tendsto (fun ℏ : ℝ =>
        ⟪W.displacedState ℏ (p, -q) (Ψ ℏ), W ℏ x (W.displacedState ℏ (p, -q) (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * ClassicalMechanics.linearObservable x p q))) := by
  simpa [ClassicalMechanics.linearObservable_apply, real_inner_comm, add_comm] using
    tendsto_inner_displacedState_apply_displacedState (Space.symplecticForm_isAlt n) W hΨ
      (p, -q) x

open ClassicalMechanics in
/-- As the reduced Planck constant `ℏ` tends to zero with covariance proportional to `|ℏ|`,
the mean Weyl commutator divided by `iℏ` for a particle in a displaced quasi-free state tends
to the Poisson bracket of the classical plane waves at the displacement point. -/
lemma tendsto_inner_displacedState_scaledCommutator_linearObservable {n : ℕ}
    (W : HbarFamily (Space.symplecticForm n) (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (Space n × Space n)} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ))
    (x y : Space n × Space n) (p q : Space n) :
    Tendsto (fun ℏ : ℝ => ⟪W.displacedState ℏ (p, -q) (Ψ ℏ),
      W.scaledCommutator ℏ x y
        (W.displacedState ℏ (p, -q) (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (complexPoissonBracket (fun r s => cexp (I * linearObservable x r s))
        (fun r s => cexp (I * linearObservable y r s)) p q)) := by
  rw [complexPoissonBracket_exp_linearObservable]
  simpa [linearObservable_apply, real_inner_comm, add_comm] using
    W.tendsto_inner_displacedState_scaledCommutator (Space.symplecticForm_isAlt n) hΨ
      (p, -q) x y

/-!

## D. Displaced states under a linear dynamics

-/

/-- Here `ℏ` is Planck's constant and `W ℏ x` is the Weyl operator at `ℏ` of the phase-space vector
`x`. Let a unitary operator `U` turn each `W ℏ x` into `W ℏ (S x)`, for a linear map `S` of phase
space. Then `U` maps the state `Ψ` displaced to the phase-space point `ξ` to the state `U Ψ`
displaced to the point `S ξ`. -/
lemma map_displacedState (W : HbarFamily ω (H →L[ℂ] H)) {ℏ : ℝ} {S : V →ₗ[ℝ] V}
    {U : H ≃ₗᵢ[ℂ] H} (hU : ∀ x ψ, U (W ℏ x ψ) = W ℏ (S x) (U ψ)) (ξ : V) (Ψ : H) :
    U (W.displacedState ℏ ξ Ψ) = W.displacedState ℏ (S ξ) (U Ψ) := by
  rw [displacedState_eq, hU, map_smul, displacedState_eq]

/-- The classical limit of an evolved displaced state is the classical motion. The states `Ψ ℏ` are
quasi-free with covariance `|ℏ| • η`, so `η` gives their quantum fluctuations in units of Planck's
constant `ℏ`. The unitary operators `U ℏ` fix these states. They also carry out the classical linear
motion `S` on the Weyl operators. Take the state displaced to the phase-space point `ξ` and then
evolved by `U ℏ`. As `ℏ → 0`, the expectation value in it of the Weyl operator `W ℏ x` of the
phase-space vector `x` tends to `e^{iω(S ξ, x)}`. This is the value at `S ξ` of the classical plane
wave, with `ω` the symplectic form. -/
lemma tendsto_inner_map_displacedState (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ V} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ)) {S : V →ₗ[ℝ] V}
    {U : ℝ → H ≃ₗᵢ[ℂ] H} (hUΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → U ℏ (Ψ ℏ) = Ψ ℏ)
    (hU : ∀ ℏ : ℝ, ℏ ≠ 0 → ∀ x ψ, U ℏ (W ℏ x ψ) = W ℏ (S x) (U ℏ ψ)) (ξ x : V) :
    Tendsto (fun ℏ : ℝ => ⟪U ℏ (W.displacedState ℏ ξ (Ψ ℏ)),
        W ℏ x (U ℏ (W.displacedState ℏ ξ (Ψ ℏ)))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * ω (S ξ) x))) := by
  refine (tendsto_inner_displacedState_apply_displacedState hω W hΨ (S ξ) x).congr'
    (eventually_nhdsWithin_of_forall fun ℏ hℏ => ?_)
  simp only [W.map_displacedState (hU ℏ hℏ), hUΨ ℏ hℏ]

/-!

## E. Field operators in displaced states

The field operator `Φ(x)` at `ℏ` is the generator `(W ℏ).generator x` of the Weyl operators
`W ℏ (t x)`, for a real parameter `t`. It is the quantum counterpart of the linear observable
`A_cl(x)`. In a displaced quasi-free state its mean is the classical value `ω(ξ, x)`, exactly. If
the state has covariance `|ℏ| • η`, the variance of the field is `|ℏ| η(x, x)/2`.

The correlation functions of the fields obey Wick's rule. Each contracted pair of fields gives a
two-point function of the state at the origin, which is proportional to Planck's constant. Each
uncontracted field gives its classical value. So as `ℏ → 0` only the term without contractions is
left. All correlation functions then tend to the products of the classical values. This is how the
classical theory arises from the quantum one.

-/

/-- In a quasi-free state `Ψ` displaced to the phase-space point `ξ`, the mean of the field `Φ(x)`
of a phase-space vector `x` is its classical value `ω(ξ, x)`, for every `ℏ ≠ 0`. Here `ω` is an
antisymmetric form, and `φ` is the field `Φ(x)` applied to the displaced state. -/
lemma inner_displacedState_generator (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H)) {ℏ : ℝ}
    (hℏ : ℏ ≠ 0) {η : LinearMap.BilinForm ℝ V} {Ψ : H} (h : (W ℏ).IsQuasiFree η Ψ) (ξ x : V)
    {φ : H} (hφ : (W.displacedState ℏ ξ Ψ, φ) ∈ ((W ℏ).generator x).graph) :
    ⟪W.displacedState ℏ ξ Ψ, φ⟫_ℂ = ω ξ x := by
  rw [(LinearPMap.image_iff (h.mem_domain_generator_apply (hω.smul ℏ) x (ℏ⁻¹ • ξ))).2 hφ,
    displacedState_eq, h.inner_apply_generator_apply (hω.smul ℏ)]
  simp [hℏ]

/-- In a displaced quasi-free state, the variance of the field `Φ(x)` of a phase-space vector `x`
about its classical value `ω(ξ, x)` is `η(x, x)/2`. Here `Ψ` has covariance `η` and is displaced to
the phase-space point `ξ`, for an antisymmetric form `ω` and `ℏ ≠ 0`. The state `φ` is `Φ(x)`
applied to the displaced state. So if `η` is proportional to `ℏ`, the field becomes sharp in the
classical limit. -/
lemma norm_generator_displacedState_sub_sq (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H)) {ℏ : ℝ}
    (hℏ : ℏ ≠ 0) {η : LinearMap.BilinForm ℝ V} {Ψ : H} (h : (W ℏ).IsQuasiFree η Ψ) (ξ x : V)
    {φ : H} (hφ : (W.displacedState ℏ ξ Ψ, φ) ∈ ((W ℏ).generator x).graph) :
    ‖φ - (ω ξ x : ℂ) • W.displacedState ℏ ξ Ψ‖ ^ 2 = η x x / 2 := by
  have hc : (ℏ • ω) (ℏ⁻¹ • ξ) x = ω ξ x := by simp [hℏ]
  rw [(LinearPMap.image_iff (h.mem_domain_generator_apply (hω.smul ℏ) x (ℏ⁻¹ • ξ))).2 hφ,
    displacedState_eq, ← hc, h.norm_generator_apply_sub_sq (hω.smul ℏ)]

/-- Every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators of phase-space vectors `x₁, …, xₙ` is defined
on a displaced quasi-free state, for an antisymmetric form `ω`. -/
lemma mem_domain_prod_generator_displacedState (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H))
    (ℏ : ℝ) {η : LinearMap.BilinForm ℝ V} {Ψ : H} (h : (W ℏ).IsQuasiFree η Ψ) (ξ : V) {n : ℕ}
    (x : Fin n → V) :
    W.displacedState ℏ ξ Ψ ∈ (List.ofFn fun i => (W ℏ).generator (x i)).prod.domain :=
  h.mem_domain_prod_generator_apply (hω.smul ℏ) _ x

/-- **Wick's rule** in a displaced quasi-free state, with Planck's constant `ℏ ≠ 0`. The state `Ψ`
has covariance `|ℏ| • η` and is displaced to the phase-space point `ξ`. The correlation of the
fields `Φ(x₁) ⋯ Φ(xₙ)` of phase-space vectors `x₁, …, xₙ` is a sum over all Wick contractions. Each
contracted pair `j < k` gives the two-point function
`|ℏ| (η(xⱼ, xₖ) + η(xₖ, xⱼ))/4 + iℏω(xⱼ, xₖ)/2`. Each uncontracted field gives its classical value
`ω(ξ, xₖ)`. -/
lemma inner_displacedState_prod_generator (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H)) {ℏ : ℝ}
    (hℏ : ℏ ≠ 0) {η : LinearMap.BilinForm ℝ V} {Ψ : H} (h : (W ℏ).IsQuasiFree (|ℏ| • η) Ψ) (ξ : V)
    {n : ℕ} (x : Fin n → V) {φ : H}
    (hφ : (W.displacedState ℏ ξ Ψ, φ) ∈
      (List.ofFn fun i => (W ℏ).generator (x i)).prod.graph) :
    ⟪W.displacedState ℏ ξ Ψ, φ⟫_ℂ = ∑ c : WickContraction n,
      (∏ p, (((|ℏ| : ℝ) : ℂ) * (η (x (c.fstFieldOfContract p)) (x (c.sndFieldOfContract p)) +
            η (x (c.sndFieldOfContract p)) (x (c.fstFieldOfContract p))) / 4 +
          I * ℏ * ω (x (c.fstFieldOfContract p)) (x (c.sndFieldOfContract p)) / 2)) *
        ∏ i ∈ c.uncontracted, (ω ξ (x i) : ℂ) := by
  have hc (i : Fin n) : (ℏ • ω) (ℏ⁻¹ • ξ) (x i) = ω ξ (x i) := by simp [hℏ]
  rw [(LinearPMap.image_iff (h.mem_domain_prod_generator_apply (hω.smul ℏ) (ℏ⁻¹ • ξ) x)).2 hφ,
    displacedState_eq, h.wick_rule_apply (hω.smul ℏ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hc]
  simp only [h.inner_generator_generator, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  push_cast
  ring

/-- The classical limit of the correlation functions of the field operators. The quasi-free states
`Ψ ℏ` have covariance `|ℏ| • η` and are displaced to the phase-space point `ξ`. Let `x₁, …, xₙ` be
phase-space vectors. As `ℏ → 0`, the correlation of `Φ(x₁) ⋯ Φ(xₙ)` tends to the product
`ω(ξ, x₁) ⋯ ω(ξ, xₙ)` of the classical values, for an antisymmetric form `ω`. The state `φ ℏ` is
the product of the fields applied to the displaced state. -/
lemma tendsto_inner_displacedState_prod_generator (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ V} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ)) (ξ : V) {n : ℕ} (x : Fin n → V)
    {φ : ℝ → H} (hφ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W.displacedState ℏ ξ (Ψ ℏ), φ ℏ) ∈
      (List.ofFn fun i => (W ℏ).generator (x i)).prod.graph) :
    Tendsto (fun ℏ : ℝ => ⟪W.displacedState ℏ ξ (Ψ ℏ), φ ℏ⟫_ℂ) (𝓝[≠] 0)
      (𝓝 (∏ i, (ω ξ (x i) : ℂ))) := by
  set F : WickContraction n → ℝ → ℂ := fun c ℏ =>
    (∏ p, (((|ℏ| : ℝ) : ℂ) * (η (x (c.fstFieldOfContract p)) (x (c.sndFieldOfContract p)) +
          η (x (c.sndFieldOfContract p)) (x (c.fstFieldOfContract p))) / 4 +
        I * ℏ * ω (x (c.fstFieldOfContract p)) (x (c.sndFieldOfContract p)) / 2)) *
      ∏ i ∈ c.uncontracted, (ω ξ (x i) : ℂ)
  have hF (c : WickContraction n) : Continuous (F c) := by fun_prop
  have h0 (c : WickContraction n) (hc : c ≠ WickContraction.empty) : F c 0 = 0 := by
    obtain ⟨i, j, hij⟩ := WickContraction.exists_pair_of_not_eq_empty c hc
    simp only [F]
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨{i, j}, hij⟩ : c.1)) (by simp), zero_mul]
  have hempty : F WickContraction.empty 0 = ∏ i, (ω ξ (x i) : ℂ) := by
    have : IsEmpty (WickContraction.empty (n := n)).1 := Finset.isEmpty_coe_sort.2
      (Finset.card_eq_zero.1 ((WickContraction.card_zero_iff_empty _).2 rfl))
    simp only [F, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      WickContraction.uncontracted_empty]
  have hsum : ∑ c, F c 0 = ∏ i, (ω ξ (x i) : ℂ) := by
    rw [Finset.sum_eq_single WickContraction.empty (fun c _ hc => h0 c hc) (by simp), hempty]
  rw [← hsum]
  refine (((continuous_finsetSum _ fun c _ => hF c).tendsto 0).mono_left
    nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun ℏ hℏ => ?_)
  exact (inner_displacedState_prod_generator hω W hℏ (hΨ ℏ hℏ) ξ x (hφ ℏ hℏ)).symm

/-- The classical limit of the correlations of the quantum linear observables of a particle in `n`
dimensions. The quantum linear observable of a phase-space vector `x` is the generator of the Weyl
operators `W ℏ (t x)`, for a real parameter `t`. The states `Ψ ℏ` are quasi-free with covariance
`|ℏ| • η`. They are displaced to the phase-space point with position `q` and momentum `p`. Let
`x₁, …, xₘ` be phase-space vectors. As `ℏ → 0`, the correlation of their quantum linear observables
tends to the product of the classical values `linearObservable (x i) p q`. The state `φ ℏ` is the
product of these observables applied to the displaced state. -/
lemma tendsto_inner_displacedState_prod_generator_linearObservable {n m : ℕ}
    (W : HbarFamily (Space.symplecticForm n) (H →L[ℂ] H))
    {η : LinearMap.BilinForm ℝ (Space n × Space n)} {Ψ : ℝ → H}
    (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W ℏ).IsQuasiFree (|ℏ| • η) (Ψ ℏ))
    (x : Fin m → Space n × Space n) (p q : Space n) {φ : ℝ → H}
    (hφ : ∀ ℏ : ℝ, ℏ ≠ 0 → (W.displacedState ℏ (p, -q) (Ψ ℏ), φ ℏ) ∈
      (List.ofFn fun i => (W ℏ).generator (x i)).prod.graph) :
    Tendsto (fun ℏ : ℝ => ⟪W.displacedState ℏ (p, -q) (Ψ ℏ), φ ℏ⟫_ℂ) (𝓝[≠] 0)
      (𝓝 (∏ i, (ClassicalMechanics.linearObservable (x i) p q : ℂ))) := by
  simpa [ClassicalMechanics.linearObservable_apply, real_inner_comm, add_comm] using
    tendsto_inner_displacedState_prod_generator (Space.symplecticForm_isAlt n) W hΨ (p, -q) x hφ

end HbarFamily

end WeylSystem

end QuantumMechanics
