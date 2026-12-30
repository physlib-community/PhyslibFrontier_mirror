/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.Hadamard
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsKMSOnWeylOperators
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Basic
public import PhyslibFrontier.SpaceAndTime.Space.FreeTwoPointFunction
public import PhyslibFrontier.StatisticalMechanics.BoseEinsteinOccupation
/-!

# The KMS condition in quasi-free states

## i. Overview

Take `n` harmonic oscillators with frequencies `ε_i`, in units with `ħ = 1`. Thermal equilibrium at
inverse temperature `β` is expressed by the KMS condition, `WeylSystem.IsKMSOnWeylOperators`.

Let `Ω` be a quasi-free state where oscillator `i` holds `ρ_i` quanta on average. It is stationary,
and its correlations are given by the two-point function `Space.freeTwoPointFunction`. We show that
it satisfies the KMS condition exactly when `ρ_i (e^{β ε_i} - 1) = 1` for every oscillator.
This is the Bose–Einstein distribution of the quanta.

## ii. Key results

- `WeylSystem.IsQuasiFree.inner_apply_freeEvolution` : the state is stationary.
- `WeylSystem.IsQuasiFree.inner_apply_mul_apply_freeEvolution` : the correlations at real times.
- `WeylSystem.IsQuasiFree.isKMSOnWeylOperators` : the free thermal states satisfy the KMS
  condition.
- `WeylSystem.IsQuasiFree.isKMSOnWeylOperators_iff` : the converse for occupation covariance.
- `WeylSystem.IsQuasiFree.inner_prod_eq_of_isKMSOnWeylOperators` : uniqueness of equilibrium
  correlations among quasi-free states with occupation covariance.

## iii. Table of contents

- A. Correlations in a quasi-free state
- B. Thermal equilibrium
- C. Recovering occupations from the KMS condition

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (11) and (12) (the free dynamics, and the vacuum of the
  Araki–Woods representation is a KMS vector for the density `γ = e^{-βh}`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped InnerProductSpace NNReal

variable {n : ℕ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Correlations in a quasi-free state

-/

variable {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} {ρ : Fin n → ℝ≥0} {Ω : H}

/-- A quasi-free state with the covariance of given occupation numbers is stationary under the free
evolution. -/
lemma IsQuasiFree.inner_apply_freeEvolution
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (y : Space n × Space n) : ⟪Ω, W (Space.freeEvolution ε t y) Ω⟫_ℂ = ⟪Ω, W y Ω⟫_ℂ := by
  rw [h, h, Space.occupationCovariance_freeEvolution]

/-- In a quasi-free state of free oscillators, the correlation of `W(x)` with `W(y)` evolved for the
time `t` is the product of their expectation values times `e^{-G}`, where `G` is the two-point
function of the phase-space vectors `x` and `y` at the time `t`. -/
lemma IsQuasiFree.inner_apply_mul_apply_freeEvolution
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (x y : Space n × Space n) :
    ⟪Ω, (W x * W (Space.freeEvolution ε t y)) Ω⟫_ℂ =
      ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ * cexp (-Space.freeTwoPointFunction ρ ε x y t) := by
  rw [h.inner_apply_mul_apply, h.inner_apply_freeEvolution, Space.freeTwoPointFunction_ofReal]

/-- In a quasi-free state of free oscillators, the correlation of `W(y)` evolved for the time `t`
with `W(x)` is the product of their expectation values times `e^{-G}`, where `G` is the two-point
function of the phase-space vectors `y` and `x` at the time `-t`. -/
lemma IsQuasiFree.inner_apply_freeEvolution_mul_apply
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (x y : Space n × Space n) :
    ⟪Ω, (W (Space.freeEvolution ε t y) * W x) Ω⟫_ℂ =
      ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ * cexp (-Space.freeTwoPointFunction ρ ε y x (-t)) := by
  have hx : Space.freeEvolution ε t (Space.freeEvolution ε (-t) x) = x := by
    rw [← Space.freeEvolution_add, add_neg_cancel, Space.freeEvolution_zero]
  have hη := Space.occupationCovariance_freeEvolution ρ ε t y (Space.freeEvolution ε (-t) x)
  have hη' := Space.occupationCovariance_freeEvolution ρ ε t (Space.freeEvolution ε (-t) x) y
  have hsymp := Space.symplecticForm_freeEvolution ε t y (Space.freeEvolution ε (-t) x)
  rw [hx] at hη hη' hsymp
  rw [h.inner_apply_mul_apply, h.inner_apply_freeEvolution, mul_comm ⟪Ω, W y Ω⟫_ℂ,
    ← ofReal_neg, Space.freeTwoPointFunction_ofReal, hη, hη', hsymp]

/-!

## B. Thermal equilibrium

-/

/-- A quasi-free state of free oscillators satisfies the KMS condition at inverse temperature `β` on
the Weyl operators if the mean occupation number `ρ_i` and the frequency `ε_i` of every oscillator
satisfy `ρ_i (e^{β ε_i} - 1) = 1`. -/
lemma IsQuasiFree.isKMSOnWeylOperators (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    {ε : Fin n → ℝ} {β : ℝ} (hρ : ∀ i, (ρ i : ℝ) * (Real.exp (β * ε i) - 1) = 1) :
    W.IsKMSOnWeylOperators Ω ε β := fun x y => by
  refine ⟨fun z => ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ *
    cexp (-Space.freeTwoPointFunction ρ ε x y z), ?_⟩
  have hd := ((Space.differentiable_freeTwoPointFunction ρ ε x y).neg.cexp).const_mul
    (⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ)
  refine ⟨hd.differentiableOn, hd.continuous.continuousOn,
    Space.isBounded_image_mul_exp_neg_freeTwoPointFunction ρ ε x y _ β,
    fun t => (h.inner_apply_mul_apply_freeEvolution ε t x y).symm, fun t => ?_⟩
  dsimp only
  rw [h.inner_apply_freeEvolution_mul_apply, Space.freeTwoPointFunction_add_I_mul x y hρ]

/-!

## C. Recovering occupations from the KMS condition

-/

variable {ε : Fin n → ℝ} {β : ℝ}

/-- In a quasi-free KMS state of free oscillators, shifting time by the inverse temperature
in the imaginary direction exchanges the two Weyl operators in their correlation divided by
the product of their one-point expectations. -/
lemma IsQuasiFree.exp_neg_freeTwoPointFunction_add_I_mul
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (hk : W.IsKMSOnWeylOperators Ω ε β) (x y : Space n × Space n) (t : ℝ) :
    cexp (-Space.freeTwoPointFunction ρ ε x y (t + I * β)) =
      cexp (-Space.freeTwoPointFunction ρ ε y x (-t)) := by
  obtain ⟨F, hd, hc, hb, h₀, hβ⟩ := hk x y
  have hg := ((Space.differentiable_freeTwoPointFunction ρ ε x y).neg.cexp).const_mul
    (⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ)
  have he := Complex.eqOn_of_isBounded_strip hd hc hb hg.differentiableOn
    hg.continuous.continuousOn (Space.isBounded_image_mul_exp_neg_freeTwoPointFunction ρ ε x y _ β)
    (fun s => (h₀ s).trans (h.inner_apply_mul_apply_freeEvolution ε s x y))
  have ht := he (show (t : ℂ) + I * β ∈ im ⁻¹' Set.uIcc 0 β by simp)
  rw [hβ, h.inner_apply_freeEvolution_mul_apply] at ht
  have hn : ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ ≠ 0 := by
    rw [h, h]
    exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  exact mul_left_cancel₀ hn ht.symm

/-- The KMS condition on Weyl operators implies the imaginary-time exchange identity for the
field two-point function in a quasi-free state of free oscillators. -/
lemma IsQuasiFree.freeTwoPointFunction_add_I_mul
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (hk : W.IsKMSOnWeylOperators Ω ε β) (x y : Space n × Space n) (t : ℝ) :
    Space.freeTwoPointFunction ρ ε x y (t + I * β) = Space.freeTwoPointFunction ρ ε y x (-t) := by
  have he : (fun r : ℝ => cexp (-(r * Space.freeTwoPointFunction ρ ε x y (t + I * β)))) =
      (fun r : ℝ => cexp (-(r * Space.freeTwoPointFunction ρ ε y x (-t)))) := by
    funext r
    simpa only [Space.freeTwoPointFunction_smul_left, Space.freeTwoPointFunction_smul_right]
      using h.exp_neg_freeTwoPointFunction_add_I_mul hk (r • x) y t
  have hd (c : ℂ) : HasDerivAt (fun r : ℝ => cexp (-(r * c))) (-c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).neg.cexp
  have hx := hd (Space.freeTwoPointFunction ρ ε x y (t + I * β))
  rw [he] at hx
  exact neg_injective (hx.unique (hd _))

/-- A quasi-free state with occupation covariance satisfies the KMS condition on Weyl
operators exactly when every mode obeys Bose–Einstein detailed balance. -/
lemma IsQuasiFree.isKMSOnWeylOperators_iff
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) :
    W.IsKMSOnWeylOperators Ω ε β ↔ ∀ i, (ρ i : ℝ) * (Real.exp (β * ε i) - 1) = 1 := by
  refine ⟨fun hk => Space.mul_exp_sub_one_eq_one_of_freeTwoPointFunction_I_mul ?_,
    h.isKMSOnWeylOperators⟩
  intro x y
  simpa using h.freeTwoPointFunction_add_I_mul hk x y 0

/-- In a quasi-free equilibrium state with occupation covariance the product of inverse
 temperature and frequency is strictly positive for every oscillator. -/
lemma IsQuasiFree.mul_pos_of_isKMSOnWeylOperators
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (hk : W.IsKMSOnWeylOperators Ω ε β) (i : Fin n) : 0 < β * ε i := by
  rw [← Real.one_lt_exp_iff, ← sub_pos]
  by_contra! hn
  have he := mul_nonpos_of_nonneg_of_nonpos (ρ i).coe_nonneg hn
  rw [h.isKMSOnWeylOperators_iff.mp hk i] at he
  exact one_pos.not_ge he

/-- Among quasi-free states with occupation covariance, the KMS condition singles out the
Bose–Einstein occupations at strictly positive dimensionless energies. -/
lemma IsQuasiFree.isKMSOnWeylOperators_iff_boseEinsteinOccupation
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) :
    W.IsKMSOnWeylOperators Ω ε β ↔
      (∀ i, 0 < β * ε i) ∧ ρ = fun i => boseEinsteinOccupation (β * ε i) := by
  constructor
  · intro hk
    have hp := h.mul_pos_of_isKMSOnWeylOperators hk
    exact ⟨hp, funext fun i => ((boseEinsteinOccupation_eq_iff (hp i) _).mpr
      (h.isKMSOnWeylOperators_iff.mp hk i)).symm⟩
  · rintro ⟨hp, rfl⟩
    exact h.isKMSOnWeylOperators fun i => (boseEinsteinOccupation_eq_iff (hp i) _).mp rfl

variable? {K : Type*} [QuantumHilbertSpace K] =>
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- At fixed frequencies and inverse temperature all quasi-free KMS states with occupation
covariance agree on finite Weyl correlations, even in different representations. -/
lemma IsQuasiFree.inner_prod_eq_of_isKMSOnWeylOperators
    {W' : WeylSystem (Space.symplecticForm n) (K →L[ℂ] K)} {Ω' : K} {ρ' : Fin n → ℝ≥0}
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (h' : W'.IsQuasiFree (Space.occupationCovariance ρ') Ω')
    (hk : W.IsKMSOnWeylOperators Ω ε β) (hk' : W'.IsKMSOnWeylOperators Ω' ε β)
    {m : ℕ} (x : Fin m → Space n × Space n) :
    ⟪Ω, (List.ofFn fun i => W (x i)).prod Ω⟫_ℂ =
      ⟪Ω', (List.ofFn fun i => W' (x i)).prod Ω'⟫_ℂ := by
  simp only [prod_ofFn_apply, smul_apply, inner_smul_right]
  have he := (h.isKMSOnWeylOperators_iff_boseEinsteinOccupation.mp hk).2.trans
    (h'.isKMSOnWeylOperators_iff_boseEinsteinOccupation.mp hk').2.symm
  subst ρ'
  rw [h, h']

end WeylSystem

end QuantumMechanics
