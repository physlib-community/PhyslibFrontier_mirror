/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhyslibFrontier.SpaceAndTime.Space.FreeEvolution
/-!

# The two-point function of free oscillators

## i. Overview

Take `n` harmonic oscillators with frequencies `ε_i`, in units with `ħ = 1`, where oscillator `i`
holds `ρ_i` quanta on average. For phase-space vectors `x` and `y`, let `x_i = q_i + i p_i` for
`x = (q, p)`, and form `y_i` in the same way. The two-point function of the field of `x` and the
field of `y` evolved for the complex time `z` is
`G(z) = ∑ i, ((1 + ρ_i) x̄_i y_i e^{i ε_i z} + ρ_i x_i ȳ_i e^{-i ε_i z}) / 2`.

At a real time it is built from the covariance of the occupation numbers and the symplectic form.
It is analytic in `z`, and `e^{-G}` is bounded on each strip of complex times with imaginary part
between `0` and a real number `β`.

Let `β` be an inverse temperature. If `ρ_i (e^{β ε_i} - 1) = 1` for every oscillator, then moving
the time by `iβ` exchanges the order of the two fields. This is the algebra behind the KMS
condition of thermal equilibrium.

## ii. Key results

- `Space.freeTwoPointFunction` : the two-point function `G` at complex times.
- `Space.freeTwoPointFunction_ofReal` : its value at real times.
- `Space.freeTwoPointFunction_add_I_mul` : the time shift by `iβ` exchanges the two fields.

## iii. Table of contents

- A. The two-point function
- B. The time shift by an imaginary time
- C. Detailed balance from single-mode correlations

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (4), (11) and (12) (the two-point functions, the free
  dynamics, and the density `γ = e^{-βh}` of thermal equilibrium),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

noncomputable section

open Complex
open scoped NNReal

variable {n : ℕ} (ρ : Fin n → ℝ≥0) (ε : Fin n → ℝ) (x y : Space n × Space n)

/-!

## A. The two-point function

-/

/-- The two-point function at the complex time `z` of `n` free oscillators with frequencies `ε_i`
and mean occupation numbers `ρ_i`, for the fields of the phase-space vectors `x` and `y`. It is
`∑ i, ((1 + ρ_i) x̄_i y_i e^{i ε_i z} + ρ_i x_i ȳ_i e^{-i ε_i z}) / 2`, where `x_i = q_i + i p_i`
for `x = (q, p)`. -/
def freeTwoPointFunction (z : ℂ) : ℂ :=
  ∑ i, ((1 + ρ i) * (x.1 i - I * x.2 i) * (y.1 i + I * y.2 i) * cexp (ε i * z * I) +
    ρ i * (x.1 i + I * x.2 i) * (y.1 i - I * y.2 i) * cexp (-(ε i * z) * I)) / 2

lemma freeTwoPointFunction_apply (z : ℂ) :
    freeTwoPointFunction ρ ε x y z =
      ∑ i, ((1 + ρ i) * (x.1 i - I * x.2 i) * (y.1 i + I * y.2 i) * cexp (ε i * z * I) +
        ρ i * (x.1 i + I * x.2 i) * (y.1 i - I * y.2 i) * cexp (-(ε i * z) * I)) / 2 := rfl

/-- The two-point function is analytic at every complex time. -/
lemma differentiable_freeTwoPointFunction : Differentiable ℂ (freeTwoPointFunction ρ ε x y) := by
  rw [funext (freeTwoPointFunction_apply ρ ε x y)]
  fun_prop

/-- The exponential `e^{-G}` of the two-point function `G`, times any constant `c`, is bounded on
the strip of complex times with imaginary part between `0` and `β`. -/
lemma isBounded_image_mul_exp_neg_freeTwoPointFunction (c : ℂ) (β : ℝ) :
    Bornology.IsBounded ((fun z => c * cexp (-freeTwoPointFunction ρ ε x y z)) ''
      (im ⁻¹' Set.uIcc 0 β)) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn
    (f := fun s => ∑ i, (‖(1 + ρ i : ℂ) * (x.1 i - I * x.2 i) * (y.1 i + I * y.2 i)‖ *
      Real.exp (-(ε i * s)) + ‖(ρ i : ℂ) * (x.1 i + I * x.2 i) * (y.1 i - I * y.2 i)‖ *
        Real.exp (ε i * s)) / 2)
    (Continuous.continuousOn (by fun_prop))
  refine isBounded_iff_forall_norm_le.2 ⟨‖c‖ * Real.exp C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [norm_mul, norm_exp]
  gcongr
  refine (re_le_norm _).trans ((norm_neg _).trans_le
    (le_trans ?_ ((Real.le_norm_self _).trans (hC _ hz))))
  rw [freeTwoPointFunction_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_div, RCLike.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) zero_le_two
  simp [norm_exp]

/-- At a real time `t` the two-point function of the phase-space vectors `x` and `y` is
`(η(x, y_t) + η(y_t, x))/4 + iΠ(x, y_t)/2`, where `y_t` is the freely evolved `y`, `η` is the
covariance of the occupation numbers and `Π` is the symplectic form. -/
lemma freeTwoPointFunction_ofReal (t : ℝ) :
    freeTwoPointFunction ρ ε x y t =
      (occupationCovariance ρ x (freeEvolution ε t y) +
        occupationCovariance ρ (freeEvolution ε t y) x : ℂ) / 4 +
      I * symplecticForm n x (freeEvolution ε t y) / 2 := by
  simp only [freeTwoPointFunction_apply, occupationCovariance_apply, symplecticForm_apply,
    inner_eq_sum, ← Finset.sum_sub_distrib]
  push_cast
  simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [exp_mul_I, cos_neg, sin_neg, freeEvolution_apply_fst, freeEvolution_apply_snd]
  push_cast
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- Scaling the first field scales the two-point function at every complex time. -/
lemma freeTwoPointFunction_smul_left (r : ℝ) (z : ℂ) :
    freeTwoPointFunction ρ ε (r • x) y z = r * freeTwoPointFunction ρ ε x y z := by
  simp only [freeTwoPointFunction_apply, Prod.smul_fst, Prod.smul_snd, smul_apply,
    ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Scaling the second field scales the two-point function at every complex time. -/
lemma freeTwoPointFunction_smul_right (r : ℝ) (z : ℂ) :
    freeTwoPointFunction ρ ε x (r • y) z = r * freeTwoPointFunction ρ ε x y z := by
  simp only [freeTwoPointFunction_apply, Prod.smul_fst, Prod.smul_snd, smul_apply,
    ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-!

## B. The time shift by an imaginary time

-/

variable {ρ ε} in
/-- If `ρ_i (e^{β ε_i} - 1) = 1` for the mean occupation number `ρ_i` and frequency `ε_i` of every
oscillator, the two-point function of `x` and `y` at the time `t + iβ`, with `β` the inverse
temperature, is that of `y` and `x` at the time `-t`. -/
lemma freeTwoPointFunction_add_I_mul {β : ℝ}
    (hρ : ∀ i, (ρ i : ℝ) * (Real.exp (β * ε i) - 1) = 1) (t : ℝ) :
    freeTwoPointFunction ρ ε x y (t + I * β) = freeTwoPointFunction ρ ε y x (-t) := by
  simp only [freeTwoPointFunction_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (ρ i : ℂ) * cexp (β * ε i) = 1 + ρ i := by
    have : (ρ i : ℝ) * Real.exp (β * ε i) = 1 + ρ i := by linear_combination hρ i
    exact_mod_cast this
  have h' : (1 + ρ i : ℂ) * cexp (-(β * ε i)) = ρ i := by
    rw [← h, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h1 : cexp (ε i * (t + I * β) * I) = cexp (ε i * t * I) * cexp (-(β * ε i)) := by
    rw [← exp_add]
    congr 1
    linear_combination (ε i : ℂ) * β * I_sq
  have h2 : cexp (-(ε i * (t + I * β)) * I) = cexp (-(ε i * t) * I) * cexp (β * ε i) := by
    rw [← exp_add]
    congr 1
    linear_combination -(ε i : ℂ) * β * I_sq
  rw [h1, h2, mul_neg, neg_neg]
  linear_combination
    ((x.1 i - I * x.2 i) * (y.1 i + I * y.2 i) * cexp (ε i * t * I) / 2) * h' +
    ((x.1 i + I * x.2 i) * (y.1 i - I * y.2 i) * cexp (-(ε i * t) * I) / 2) * h

/-!

## C. Detailed balance from single-mode correlations

-/

/-- The position autocorrelation of one oscillator is a weighted sum of positive- and
negative-frequency terms. -/
lemma freeTwoPointFunction_basis_zero_basis_zero (i : Fin n) (z : ℂ) :
    freeTwoPointFunction ρ ε (basis i, 0) (basis i, 0) z =
      ((1 + ρ i) * cexp (ε i * z * I) + ρ i * cexp (-(ε i * z) * I)) / 2 := by
  rw [freeTwoPointFunction_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [basis_apply, Ne.symm hj]
  · simp

/-- The position-momentum correlation of one oscillator is proportional to the difference of
the two frequency terms in its position autocorrelation. -/
lemma freeTwoPointFunction_basis_zero_zero_basis (i : Fin n) (z : ℂ) :
    freeTwoPointFunction ρ ε (basis i, 0) (0, basis i) z =
      I * (((1 + ρ i) * cexp (ε i * z * I) - ρ i * cexp (-(ε i * z) * I)) / 2) := by
  rw [freeTwoPointFunction_apply, Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hj
    simp [basis_apply, Ne.symm hj]
  · simp

/-- Interchanging position and momentum reverses the sign of their free correlation. -/
lemma freeTwoPointFunction_zero_basis_basis_zero (i : Fin n) (z : ℂ) :
    freeTwoPointFunction ρ ε (0, basis i) (basis i, 0) z =
      -freeTwoPointFunction ρ ε (basis i, 0) (0, basis i) z := by
  simp only [freeTwoPointFunction_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zero_apply, ofReal_zero, zero_sub, mul_neg, mul_zero, add_zero, neg_mul,
    zero_add, sub_zero]
  ring

variable {ρ ε}

/-- Each oscillator obeys detailed balance if the field two-point function at the imaginary
time set by the inverse temperature equals the equal-time correlation in reversed field order. -/
lemma mul_exp_sub_one_eq_one_of_freeTwoPointFunction_I_mul {β : ℝ}
    (h : ∀ x y, freeTwoPointFunction ρ ε x y (I * β) = freeTwoPointFunction ρ ε y x 0)
    (i : Fin n) : (ρ i : ℝ) * (Real.exp (β * ε i) - 1) = 1 := by
  have hq := h (basis i, 0) (basis i, 0)
  have hp := h (basis i, 0) (0, basis i)
  rw [freeTwoPointFunction_zero_basis_basis_zero] at hp
  have hz : -((ε i : ℂ) * (I * β)) * I = β * ε i := by
    linear_combination -(ε i : ℂ) * β * I_sq
  simp only [freeTwoPointFunction_basis_zero_basis_zero, freeTwoPointFunction_basis_zero_zero_basis,
    hz, mul_zero, neg_zero, zero_mul, exp_zero] at hq hp
  rw [← mul_neg] at hp
  have he : (ρ i : ℂ) * (cexp (β * ε i) - 1) = 1 := by
    linear_combination hq - mul_left_cancel₀ I_ne_zero hp
  exact_mod_cast he

end

end Space
