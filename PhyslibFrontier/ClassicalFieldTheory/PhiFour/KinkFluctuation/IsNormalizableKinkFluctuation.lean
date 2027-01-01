/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkFluctuation.KinkFactorizationOperator
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkFluctuation.InternalMode
public import Mathlib.MeasureTheory.Function.L2Space
/-!

# Normalizable fluctuations of the φ⁴ kink

## i. Overview

The static φ⁴ kink is linearly stable when no small perturbation of it grows exponentially in time.
Such a statement needs a class of allowed perturbations. A fluctuation is a perturbation profile of
the field. Let `H` be the fluctuation operator of the kink. We call a fluctuation profile `ψ`
normalizable when it is twice continuously differentiable and `ψ`, its slope and `H ψ` are square
integrable. Both bound modes of the kink, the translational mode and the internal mode, are
normalizable.

Linear stability is read off from the quadratic form `∫ ψ H ψ dx`. The factorization `H = A† A`,
with `A = d/dx + W` and `W` the superpotential of the kink, turns it into `∫ (A ψ)² dx` on
normalizable fluctuations. So it is never negative, and it vanishes only on the translational mode.
Hence a nonzero normalizable fluctuation with `H ψ = ω² ψ` has `ω² ≥ 0`, and no such mode grows
exponentially in time.

## ii. Key results

- `ScalarField.PhiFour.IsNormalizableKinkFluctuation` : the class of normalizable fluctuations.
- `ScalarField.PhiFour.IsNormalizableKinkFluctuation.integral_mul_kinkFluctuationOperator_nonneg` :
  the quadratic form is nonnegative.
- `ScalarField.PhiFour.IsNormalizableKinkFluctuation.nonneg_of_kinkFluctuationOperator_eq_mul` :
  the eigenvalues are nonnegative.
- `ScalarField.PhiFour.isNormalizableKinkFluctuation_deriv_kink` : the translational mode is
  normalizable.
- `ScalarField.PhiFour.isNormalizableKinkFluctuation_kinkInternalMode` : the internal mode is
  normalizable.

## iii. Table of contents

- A. Normalizable fluctuations
- B. Linear stability
- C. The translational mode
- D. The internal mode

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [appendix A.1](https://arxiv.org/pdf/2009.00355#page=17), in rescaled units.
  [ref: lizunova_van_wezel_2020]
* Wikipedia contributors, Supersymmetric quantum mechanics,
  [section "Example: the harmonic oscillator"](https://en.wikipedia.org/wiki/Supersymmetric_quantum_mechanics#Example:_the_harmonic_oscillator),
  for the factorization of a Hamiltonian. [ref: wikipedia_supersymmetric_quantum_mechanics]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Real MeasureTheory

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. Normalizable fluctuations

-/

/-- A normalizable fluctuation of the φ⁴ kink centered at `x₀` is a twice continuously
differentiable profile such that the profile, its slope and its image under the fluctuation operator
of the kink are square integrable. -/
structure IsNormalizableKinkFluctuation (ψ : ℝ → ℝ) : Prop where
  /-- The profile is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 ψ
  /-- The profile is square integrable. -/
  memLp : MemLp ψ 2
  /-- The slope of the profile is square integrable. -/
  memLp_deriv : MemLp (deriv ψ) 2
  /-- The fluctuation operator of the kink applied to the profile is square integrable. -/
  memLp_kinkFluctuationOperator : MemLp (P.kinkFluctuationOperator x₀ ψ) 2

namespace IsNormalizableKinkFluctuation

variable {P x₀} {ψ : ℝ → ℝ}

lemma continuous_kinkFactorizationOperator (h : P.IsNormalizableKinkFluctuation x₀ ψ) :
    Continuous (P.kinkFactorizationOperator x₀ ψ) := by
  rw [funext (P.kinkFactorizationOperator_apply x₀ ψ)]
  exact (h.contDiff.continuous_deriv one_le_two).add
    ((P.continuous_kinkSuperpotential x₀).mul h.contDiff.continuous)

lemma memLp_kinkFactorizationOperator (h : P.IsNormalizableKinkFluctuation x₀ ψ) :
    MemLp (P.kinkFactorizationOperator x₀ ψ) 2 := by
  rw [funext (P.kinkFactorizationOperator_apply x₀ ψ)]
  refine h.memLp_deriv.add (h.memLp.of_le_mul (c := P.mass)
    ((P.continuous_kinkSuperpotential x₀).mul h.contDiff.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (P.abs_kinkSuperpotential_le x₀ x) (norm_nonneg _)

lemma of_kinkFluctuationOperator_eq_mul {E : ℝ} (hψ : ContDiff ℝ 2 ψ) (h : MemLp ψ 2)
    (h' : MemLp (deriv ψ) 2) (hE : ∀ x, P.kinkFluctuationOperator x₀ ψ x = E * ψ x) :
    P.IsNormalizableKinkFluctuation x₀ ψ :=
  ⟨hψ, h, h', by rw [funext hE]; exact h.const_mul E⟩

/-!

## B. Linear stability

-/

/-- The quadratic form `∫ ψ H ψ dx` of the fluctuation operator `H` of the φ⁴ kink on a
normalizable fluctuation `ψ` is the integral of the square of `ψ' + W ψ`, where `W` is the
superpotential of the kink. -/
lemma integral_mul_kinkFluctuationOperator_eq_integral_sq
    (h : P.IsNormalizableKinkFluctuation x₀ ψ) :
    ∫ x, ψ x * P.kinkFluctuationOperator x₀ ψ x =
      ∫ x, P.kinkFactorizationOperator x₀ ψ x ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (fun z => ψ z * P.kinkFactorizationOperator x₀ ψ z)
      (P.kinkFactorizationOperator x₀ ψ x ^ 2 - ψ x * P.kinkFluctuationOperator x₀ ψ x) x := by
    have h1 := h.contDiff.differentiable two_ne_zero x
    convert h1.hasDerivAt.mul
      (P.hasDerivAt_kinkFactorizationOperator x₀ h1 (h.contDiff.differentiable_deriv_two x)) using 1
    rw [kinkFactorizationOperator_apply]
    ring
  have hA := h.memLp_kinkFactorizationOperator
  have hH : Integrable fun x => ψ x * P.kinkFluctuationOperator x₀ ψ x :=
    h.memLp.integrable_mul h.memLp_kinkFluctuationOperator
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (hA.integrable_sq.sub hH)
    (h.memLp.integrable_mul hA)
  rw [integral_sub hA.integrable_sq hH, sub_eq_zero] at h0
  exact h0.symm

/-- The quadratic form of the fluctuation operator of the φ⁴ kink is nonnegative on normalizable
fluctuations of the kink. -/
lemma integral_mul_kinkFluctuationOperator_nonneg (h : P.IsNormalizableKinkFluctuation x₀ ψ) :
    0 ≤ ∫ x, ψ x * P.kinkFluctuationOperator x₀ ψ x := by
  rw [h.integral_mul_kinkFluctuationOperator_eq_integral_sq]
  exact integral_nonneg fun x => sq_nonneg _

/-- The quadratic form of the fluctuation operator of the φ⁴ kink vanishes on a normalizable
fluctuation of the kink exactly when the fluctuation is a multiple of the slope of the kink. -/
lemma integral_mul_kinkFluctuationOperator_eq_zero_iff
    (h : P.IsNormalizableKinkFluctuation x₀ ψ) :
    ∫ x, ψ x * P.kinkFluctuationOperator x₀ ψ x = 0 ↔
      ∃ c : ℝ, ψ = fun x => c * deriv (P.kink x₀) x := by
  have hc := h.continuous_kinkFactorizationOperator
  rw [h.integral_mul_kinkFluctuationOperator_eq_integral_sq,
    ← P.kinkFactorizationOperator_eq_zero_iff x₀ (h.contDiff.differentiable two_ne_zero),
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      h.memLp_kinkFactorizationOperator.integrable_sq,
    Continuous.ae_eq_iff_eq (f := fun x => P.kinkFactorizationOperator x₀ ψ x ^ 2) volume
      (hc.pow 2) continuous_zero, funext_iff]
  exact forall_congr' fun x => sq_eq_zero_iff

/-- A nonzero normalizable eigenfunction of the fluctuation operator of the φ⁴ kink has a
nonnegative eigenvalue. -/
lemma nonneg_of_kinkFluctuationOperator_eq_mul (h : P.IsNormalizableKinkFluctuation x₀ ψ)
    (h0 : ψ ≠ 0) {E : ℝ} (hE : ∀ x, P.kinkFluctuationOperator x₀ ψ x = E * ψ x) : 0 ≤ E := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  have hpos : 0 < ∫ x, ψ x ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (h.contDiff.continuous.pow 2)
      h.memLp.integrable_sq (fun x => sq_nonneg _) (pow_ne_zero 2 hx)
  have hform : ∫ x, ψ x * P.kinkFluctuationOperator x₀ ψ x = E * ∫ x, ψ x ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [hE x]
      ring)
  exact nonneg_of_mul_nonneg_left (hform ▸ h.integral_mul_kinkFluctuationOperator_nonneg) hpos

end IsNormalizableKinkFluctuation

/-!

## C. The translational mode

-/

/-- The translational mode of the φ⁴ kink, the slope of the kink, is a normalizable
fluctuation of the kink. -/
lemma isNormalizableKinkFluctuation_deriv_kink :
    P.IsNormalizableKinkFluctuation x₀ (deriv (P.kink x₀)) := by
  have hψ : ContDiff ℝ 2 (deriv (P.kink x₀)) := (P.contDiff_kink x₀ (n := 3)).deriv'
  have h0 : MemLp (deriv (P.kink x₀)) 2 := by
    refine P.memLp_two_of_sq_le_mul_deriv_kink x₀ hψ.continuous
      (C := P.mass * P.vacuumAmplitude / 2) fun x => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (P.deriv_kink_pos x₀ x).le
    rw [P.deriv_kink_eq_mul_one_div_cosh_sq]
    exact mul_le_of_le_one_right P.mass_mul_vacuumAmplitude_div_two_pos.le
      ((div_le_one (pow_pos (cosh_pos _) 2)).mpr (one_le_pow₀ (one_le_cosh _)))
  have hA : ∀ x, P.kinkFactorizationOperator x₀ (deriv (P.kink x₀)) x = 0 :=
    (P.kinkFactorizationOperator_eq_zero_iff x₀ (hψ.differentiable two_ne_zero)).mpr
      ⟨1, by simp⟩
  refine .of_kinkFluctuationOperator_eq_mul (E := 0) hψ h0 ?_
    fun x => by rw [kinkFluctuationOperator_deriv_kink, zero_mul]
  refine h0.of_le_mul (c := P.mass) (hψ.continuous_deriv one_le_two).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hx := hA x
  rw [kinkFactorizationOperator_apply] at hx
  rw [eq_neg_of_add_eq_zero_left hx, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right (P.abs_kinkSuperpotential_le x₀ x) (norm_nonneg _)

/-!

## D. The internal mode

-/

/-- The internal mode of the φ⁴ kink is a normalizable fluctuation of the kink. -/
lemma isNormalizableKinkFluctuation_kinkInternalMode :
    P.IsNormalizableKinkFluctuation x₀ (P.kinkInternalMode x₀) := by
  have hψ : ContDiff ℝ 2 (P.kinkInternalMode x₀) := P.contDiff_kinkInternalMode x₀
  have hK := P.mass_mul_vacuumAmplitude_div_two_pos.ne'
  refine .of_kinkFluctuationOperator_eq_mul hψ ?_ ?_
    (P.kinkFluctuationOperator_kinkInternalMode x₀)
  · refine P.memLp_two_of_sq_le_mul_deriv_kink x₀ hψ.continuous
      (C := 1 / (P.mass * P.vacuumAmplitude / 2)) fun x => ?_
    rw [P.deriv_kink_eq_mul_one_div_cosh_sq, ← mul_assoc, one_div_mul_cancel hK,
      kinkInternalMode_apply, div_pow, one_mul]
    gcongr
    exact (tanh_sq_lt_one _).le
  · refine P.memLp_two_of_sq_le_mul_deriv_kink x₀ (hψ.continuous_deriv one_le_two)
      (C := (P.mass / 2) ^ 2 / (P.mass * P.vacuumAmplitude / 2)) fun x => ?_
    have ht := tanh_sq_lt_one (P.mass / 2 * (x - x₀))
    rw [P.deriv_kink_eq_mul_one_div_cosh_sq x₀, ← mul_assoc, div_mul_cancel₀ _ hK]
    rw [(P.hasDerivAt_kinkInternalMode x₀ x).deriv, mul_pow, div_pow (1 - _)]
    gcongr
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> nlinarith [sq_nonneg (tanh (P.mass / 2 * (x - x₀)))]

end ScalarField.PhiFour
