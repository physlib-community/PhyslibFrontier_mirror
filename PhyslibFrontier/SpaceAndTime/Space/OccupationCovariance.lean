/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import PhyslibFrontier.SpaceAndTime.Space.VacuumCovariance
/-!

# The covariance of oscillators with given occupation numbers

## i. Overview

Consider `n` harmonic oscillators in units with `ħ = 1`, with phase-space vectors `x = (q, p)` in
`ℝⁿ × ℝⁿ`. In the vacuum, position and momentum have the variance `1/2`. When oscillator `i` is
excited, with `ρ_i` quanta on average, these fluctuations grow. In a Gaussian state without
correlations between the oscillators, and with equal fluctuations of position and momentum, both
variances are `(1 + 2ρ_i)/2`. These fluctuations are recorded by the covariance
`η((q, p), (q', p')) = ∑ i, (1 + 2ρ_i) (q_i q'_i + p_i p'_i)`.

Without excitations, `ρ = 0`, this is the vacuum covariance. The covariance of oscillators in
thermal equilibrium also has this form.

## ii. Key results

- `Space.occupationCovariance` : the covariance `η` for the mean occupation numbers `ρ`.
- `Space.occupationCovariance_zero` : without excitations it is the vacuum covariance.
- `Space.occupationCovariance_isSymm` : it is symmetric.

## iii. Table of contents

- A. The covariance for given occupation numbers

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, part (4) (the expectation values with the covariance
  `(1 + γ)/(1 - γ) = 1 + 2ρ`, for the particle density `ρ = γ/(1 - γ)`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

noncomputable section

open scoped NNReal

/-!

## A. The covariance for given occupation numbers

-/

/-- The covariance `η((q, p), (q', p')) = ∑ i, (1 + 2ρ_i) (q_i q'_i + p_i p'_i)` of `n` harmonic
oscillators, where oscillator `i` has the mean occupation number `ρ_i`. -/
def occupationCovariance {n : ℕ} (ρ : Fin n → ℝ≥0) : LinearMap.BilinForm ℝ (Space n × Space n) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, (1 + 2 * (ρ i : ℝ)) * (x.1 i * y.1 i + x.2 i * y.2 i))
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma occupationCovariance_apply {n : ℕ} (ρ : Fin n → ℝ≥0) (x y : Space n × Space n) :
    occupationCovariance ρ x y =
      ∑ i, (1 + 2 * (ρ i : ℝ)) * (x.1 i * y.1 i + x.2 i * y.2 i) := rfl

/-- If no oscillator is excited, the covariance is that of the vacuum. -/
@[simp]
lemma occupationCovariance_zero (n : ℕ) :
    occupationCovariance (0 : Fin n → ℝ≥0) = vacuumCovariance n := by
  refine LinearMap.ext₂ fun x y => ?_
  simp [occupationCovariance_apply, inner_eq_sum, Finset.sum_add_distrib]

/-- The covariance for given occupation numbers is symmetric. -/
lemma occupationCovariance_isSymm {n : ℕ} (ρ : Fin n → ℝ≥0) :
    (occupationCovariance ρ).IsSymm :=
  ⟨fun x y => by simp [occupationCovariance_apply, mul_comm]⟩

end

end Space
