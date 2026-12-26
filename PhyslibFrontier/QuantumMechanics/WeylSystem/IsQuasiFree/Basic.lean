/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsUnitarilyEquivalent
/-!

# Quasi-free states of a Weyl system

## i. Overview

In the ground state of a harmonic oscillator, position and momentum are Gaussian random variables.
Quasi-free states, also called Gaussian states, are the states of a bosonic system with this
property. They include the vacuum of a free field, squeezed states and free thermal states.

Let `W` be a Weyl system on a Hilbert space, for the symplectic form `ω` on the phase space `V`. A
state `Ψ` is quasi-free with covariance `η` if the Weyl operators have Gaussian expectation values,
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`
for every phase-space vector `y`. Here `η` is a real bilinear form on `V`. Only its values `η(y, y)`
enter.

The covariance fixes the overlaps of the displaced states `W(y) Ψ` and the correlations
`⟨Ψ, W(x) W(y) Ψ⟩` of two Weyl operators. A quasi-free state is called cyclic if the superpositions
of its displaced states are dense. A Weyl system with a cyclic quasi-free state is regular. The
covariance of this state then fixes the whole representation, up to a unitary operator.

A Bogoliubov transformation is a linear change of phase-space coordinates `S` that preserves the
symplectic form. It turns the Weyl system `W` into the Weyl system `y ↦ W(S y)`, and quasi-free
states into quasi-free states.

The other modules of this folder treat the field operators in a quasi-free state, the uncertainty
relation, Wick's rule and the vacuum of harmonic oscillators.

## ii. Key results

- `WeylSystem.IsQuasiFree` : a state is quasi-free with covariance `η`.
- `WeylSystem.IsQuasiFree.apply_self_nonneg` : the covariance is nonnegative.
- `WeylSystem.IsQuasiFree.inner_apply_apply` : the covariance fixes the overlaps of the displaced
  states.
- `WeylSystem.IsQuasiFree.inner_apply_mul_apply` : the correlation of two Weyl operators.
- `WeylSystem.IsQuasiFree.isRegular` : a Weyl system with a cyclic quasi-free state is regular.
- `WeylSystem.IsQuasiFree.of_comp` : Bogoliubov transformations of quasi-free states.
- `WeylSystem.IsQuasiFree.isUnitarilyEquivalent` : Weyl systems with cyclic quasi-free states of
  the same covariance are unitarily equivalent.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_apply_comp` : a Bogoliubov transformation
  between cyclic quasi-free states is carried out by a unitary operator.

## iii. Table of contents

- A. Quasi-free states
- B. Properties of the covariance
- C. Overlaps and correlations of Weyl operators
- D. Quasi-free representations are regular
- E. Bogoliubov transformations
- F. The covariance fixes the representation

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors, formula (9.70)),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1, Theorem 9.1 (a quasi-free representation is regular),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem1. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.4, Theorem 3.5 (Bogoliubov transformations, spelled Bogolubov there),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.Thmtheorem5. [ref: derezinski2006]
* O. Bratteli, D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1,
  Section 2.3.3, Theorem 2.3.16 (the Gelfand–Naimark–Segal representation of a state, unique up to
  unitary equivalence). [ref: bratteli_robinson_1]
* Wikipedia contributors, Gelfand–Naimark–Segal construction, section The GNS construction (two
  representations with cyclic vectors that give the same state are unitarily equivalent).
  <https://en.wikipedia.org/wiki/Gelfand%E2%80%93Naimark%E2%80%93Segal_construction#The_GNS_construction>.
  [ref: wikipedia_gns_construction]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Quasi-free states

-/

/-- A state `Ψ` of a Weyl system on a Hilbert space is quasi-free with covariance `η` if the Weyl
operators `W(y)` have the Gaussian expectation values `⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}` for every
phase-space vector `y`. Here `η` is a real bilinear form on phase space. These states are also
called Gaussian states. -/
def IsQuasiFree (W : WeylSystem ω (H →L[ℂ] H)) (η : LinearMap.BilinForm ℝ V) (Ψ : H) : Prop :=
  ∀ y, ⟪Ψ, W y Ψ⟫_ℂ = cexp (-(η y y : ℂ) / 4)

variable {W : WeylSystem ω (H →L[ℂ] H)} {η : LinearMap.BilinForm ℝ V} {Ψ : H}

/-- The Weyl operators have real expectation values in a quasi-free state. -/
lemma IsQuasiFree.inner_apply_eq_ofReal_exp (h : W.IsQuasiFree η Ψ) (y : V) :
    ⟪Ψ, W y Ψ⟫_ℂ = (Real.exp (-η y y / 4) : ℝ) := by
  rw [h y]
  push_cast
  rfl

/-- A quasi-free state is normalised. -/
lemma IsQuasiFree.norm_eq_one (h : W.IsQuasiFree η Ψ) : ‖Ψ‖ = 1 := by
  have h0 := h 0
  rw [apply_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K] at h0
  have h1 : ‖Ψ‖ ^ 2 = 1 := by exact_mod_cast (by simpa using h0 : ((‖Ψ‖ : ℂ)) ^ 2 = 1)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ψ) two_ne_zero).1 h1

/-- A quasi-free state is not the zero vector. -/
lemma IsQuasiFree.ne_zero (h : W.IsQuasiFree η Ψ) : Ψ ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_eq_one])

/-!

## B. Properties of the covariance

-/

/-- For an antisymmetric symplectic form `ω`, the covariance `η` of a quasi-free state is
nonnegative. -/
lemma IsQuasiFree.apply_self_nonneg (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (y : V) :
    0 ≤ η y y := by
  have hle : ‖⟪Ψ, W y Ψ⟫_ℂ‖ ≤ 1 := by
    simpa [W.norm_apply_apply hω, h.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) Ψ (W y Ψ)
  rw [h.inner_apply_eq_ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.exp_le_one_iff] at hle
  linarith

/-- A quasi-free state fixes the values `η(y, y)` of its covariance `η`, for every phase-space
vector `y`. -/
lemma IsQuasiFree.apply_self_eq {η' : LinearMap.BilinForm ℝ V} (h : W.IsQuasiFree η Ψ)
    (h' : W.IsQuasiFree η' Ψ) (y : V) : η y y = η' y y := by
  have hy := (h.inner_apply_eq_ofReal_exp y).symm.trans (h'.inner_apply_eq_ofReal_exp y)
  rw [ofReal_inj, Real.exp_eq_exp] at hy
  linarith

/-!

## C. Overlaps and correlations of Weyl operators

-/

/-- The covariance `η` of a quasi-free state `Ψ` fixes the overlap of the displaced states `W(x) Ψ`
and `W(y) Ψ`, for the Weyl operators `W(x)` and `W(y)` of two phase-space vectors `x` and `y`. The
symplectic form `ω` gives the phase of this overlap. -/
lemma IsQuasiFree.inner_apply_apply (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪W x Ψ, W y Ψ⟫_ℂ = cexp (I * ω x y / 2) * cexp (-(η (y - x) (y - x) : ℂ) / 4) := by
  rw [W.inner_apply_apply, h]

/-- In a quasi-free state `Ψ` with covariance `η`, the correlation `⟨Ψ, W(x) W(y) Ψ⟩` of two Weyl
operators is the product of their expectation values times
`e^{-((η(x, y) + η(y, x))/4 + iω(x, y)/2)}`. Here `x` and `y` are phase-space vectors and `ω` is the
symplectic form. -/
lemma IsQuasiFree.inner_apply_mul_apply (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪Ψ, (W x * W y) Ψ⟫_ℂ = ⟪Ψ, W x Ψ⟫_ℂ * ⟪Ψ, W y Ψ⟫_ℂ *
      cexp (-((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
  rw [apply_mul_apply, smul_apply, inner_smul_right, h, h, h, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply]
  push_cast
  ring

/-!

## D. Quasi-free representations are regular

-/

/-- For an antisymmetric symplectic form `ω`, the squared distance between a quasi-free state `Ψ`
and the displaced state `W(t x) Ψ` is `2(1 - e^{-t² η(x, x)/4})`. Here `W(t x)` is a Weyl operator,
`η` is the covariance of the state, `x` is a phase-space vector and `t` is a real number. -/
lemma IsQuasiFree.norm_apply_smul_sub_sq (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) (t : ℝ) :
    ‖W (t • x) Ψ - Ψ‖ ^ 2 = 2 * (1 - Real.exp (-(t ^ 2 * η x x) / 4)) := by
  rw [norm_sub_sq (𝕜 := ℂ), W.norm_apply_apply hω, h.norm_eq_one, inner_re_symm,
    h.inner_apply_eq_ofReal_exp, RCLike.re_to_complex, ofReal_re, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two]
  ring

/-- For an antisymmetric symplectic form `ω`, the Weyl operators `W(t x)` displace a quasi-free
state `Ψ` to states `W(t x) Ψ` that depend continuously on the real parameter `t`, for every
phase-space vector `x`. -/
lemma IsQuasiFree.continuous_apply_smul_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) :
    Continuous fun t : ℝ => W (t • x) Ψ := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hnorm (t : ℝ) : ‖W (t • x) Ψ - W (s • x) Ψ‖ =
      √(2 * (1 - Real.exp (-((t - s) ^ 2 * η x x) / 4))) := by
    rw [← h.norm_apply_smul_sub_sq hω, Real.sqrt_sq (norm_nonneg _),
      ← W.norm_apply_apply hω (s • x) (W ((t - s) • x) Ψ - Ψ), map_sub, ← mul_apply_eq_comp,
      W.apply_smul_mul_apply_smul hω, add_sub_cancel]
  simp only [hnorm]
  have hcont : Continuous fun t : ℝ => √(2 * (1 - Real.exp (-((t - s) ^ 2 * η x x) / 4))) := by
    fun_prop
  simpa using hcont.tendsto s

/-- For an antisymmetric symplectic form `ω`, a Weyl system `W` with a cyclic quasi-free state `Ψ`
is regular. Cyclic means that the superpositions of the displaced states `W(y) Ψ` are dense, for the
Weyl operators `W(y)` of all phase-space vectors `y`. -/
lemma IsQuasiFree.isRegular (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) : W.IsRegular :=
  W.isRegular_of_denseRange_linearCombination hω hΨ (h.continuous_apply_smul_apply hω)

/-- For an antisymmetric symplectic form `ω`, an irreducible Weyl system with a quasi-free state is
regular. -/
lemma IsQuasiFree.isRegular_of_isIrreducible (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (hW : W.IsIrreducible) : W.IsRegular :=
  h.isRegular hω (hW.denseRange_linearCombination h.ne_zero)

/-!

## E. Bogoliubov transformations

-/

/-- Let `f` be a linear map from another phase space into the phase space of the Weyl system `W`
that preserves the symplectic forms. A state that is quasi-free for `W` with covariance `η` is
quasi-free for the Weyl system `y ↦ W(f(y))` with covariance `η(f(y), f(y))`. -/
lemma IsQuasiFree.comp {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    {ω' : LinearMap.BilinForm ℝ V'} (h : W.IsQuasiFree η Ψ) (f : V' →ₗ[ℝ] V)
    (hf : ∀ x y, ω (f x) (f y) = ω' x y) : (W.comp f hf).IsQuasiFree (η.compl₁₂ f f) Ψ :=
  fun y => by simpa using h (f y)

/-- Let `S` be a Bogoliubov transformation, an invertible linear map of phase space that preserves
the symplectic form. A state that is quasi-free with covariance `η` for the transformed Weyl system
`y ↦ W(S y)` is quasi-free for the original Weyl system `W` with covariance `η(S⁻¹ y, S⁻¹ y)`. -/
lemma IsQuasiFree.of_comp (S : V ≃ₗ[ℝ] V) (hS : ∀ x y, ω (S x) (S y) = ω x y)
    (h : (W.comp S.toLinearMap hS).IsQuasiFree η Ψ) :
    W.IsQuasiFree (η.compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ :=
  fun y => by simpa using h (S.symm y)

/-!

## F. The covariance fixes the representation

-/

variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Let `Ψ` and `Ψ'` be cyclic quasi-free states of two Weyl systems `W` and `W'` for the same
symplectic form. If their covariances agree, a unitary operator `U` maps `Ψ` to `Ψ'` and turns the
Weyl operator `W(x)` into `W'(x)` for every phase-space vector `x`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv {W' : WeylSystem ω (H' →L[ℂ] H')}
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H'} (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W'.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W' y Ψ')) (hη : ∀ y, η y y = η' y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H', U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W' x (U ψ) :=
  exists_linearIsometryEquiv_of_inner_apply_eq hΨ hΨ' fun y => by rw [h, h', hη]

/-- Two Weyl systems with cyclic quasi-free states of the same covariance are unitarily
equivalent. -/
lemma IsQuasiFree.isUnitarilyEquivalent {W' : WeylSystem ω (H' →L[ℂ] H')}
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H'} (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W'.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W' y Ψ')) (hη : ∀ y, η y y = η' y y) :
    W.IsUnitarilyEquivalent W' :=
  let ⟨U, _, hU⟩ := h.exists_linearIsometryEquiv hΨ h' hΨ' hη
  ⟨U, hU⟩

/-- A Bogoliubov transformation `S` that takes the covariance `η` of a cyclic quasi-free state `Ψ`
to the covariance `η'` of another one, `Ψ'`, is carried out by a unitary operator `U`. This operator
maps `Ψ` to `Ψ'` and satisfies `U W(x) = W(S x) U` for the Weyl operators `W(x)` of all phase-space
vectors `x`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_apply_comp {η' : LinearMap.BilinForm ℝ V} {Ψ' : H}
    (S : V ≃ₗ[ℝ] V) (hS : ∀ x y, ω (S x) (S y) = ω x y) (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ'))
    (hη : ∀ y, η' (S y) (S y) = η y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W (S x) (U ψ) := by
  have hd : DenseRange (Finsupp.linearCombination ℂ fun y => W.comp S.toLinearMap hS y Ψ') := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination] at hΨ' ⊢
    convert hΨ' using 3
    exact S.surjective.range_comp fun y => W y Ψ'
  exact h.exists_linearIsometryEquiv hΨ (h'.comp S.toLinearMap hS) hd fun y => by simp [hη]

/-- In an irreducible Weyl system, a Bogoliubov transformation `S` that takes the covariance `η` of
a quasi-free state `Ψ` to the covariance `η'` of another one, `Ψ'`, is carried out by a unitary
operator that maps `Ψ` to `Ψ'`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_apply_comp_of_isIrreducible
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H} (hW : W.IsIrreducible) (S : V ≃ₗ[ℝ] V)
    (hS : ∀ x y, ω (S x) (S y) = ω x y) (h : W.IsQuasiFree η Ψ) (h' : W.IsQuasiFree η' Ψ')
    (hη : ∀ y, η' (S y) (S y) = η y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W (S x) (U ψ) :=
  h.exists_linearIsometryEquiv_apply_comp S hS (hW.denseRange_linearCombination h.ne_zero) h'
    (hW.denseRange_linearCombination h'.ne_zero) hη

end WeylSystem

end QuantumMechanics
