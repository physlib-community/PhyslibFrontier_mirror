/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# The vacuum covariance on `ℝⁿ × ℝⁿ`

## i. Overview

Consider `n` harmonic oscillators, each with energy `(q² + p²)/2` in units with `ħ = 1`. Their
phase space is `ℝ²ⁿ = ℝⁿ × ℝⁿ`, with elements `x = (q, p)`, as in `Space.symplecticForm`. In the
vacuum, the state in which every oscillator is in its ground state, position and momentum are
uncorrelated Gaussian variables, each with variance `1/2`. These fluctuations are recorded by the
vacuum covariance, the bilinear form
`η((q, p), (q', p')) = q·q' + p·p'`
on phase space. On the diagonal it is `η(x, x) = ‖q‖² + ‖p‖²`, twice the energy of the classical
oscillators at `x`.

The vacuum covariance is the covariance of a quasi-free state, see
`QuantumMechanics.WeylSystem.exists_isQuasiFree_vacuumCovariance`.

## ii. Key results

- `Space.vacuumCovariance` : the vacuum covariance `η` on `Space n × Space n`.
- `Space.vacuumCovariance_apply_self` : `η(x, x) = ‖q‖² + ‖p‖²`.
- `Space.vacuumCovariance_isSymm` : `η` is symmetric.

## iii. Table of contents

- A. The vacuum covariance

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

noncomputable section

open scoped InnerProductSpace

/-!

## A. The vacuum covariance

-/

/-- The vacuum covariance on the phase space `ℝⁿ × ℝⁿ` of `n` harmonic oscillators,
`η((q, p), (q', p')) = q·q' + p·p'`. In the vacuum of the oscillators every position and every
momentum has variance `1/2`, which is `η(x, x)/2` for a unit vector `x` along that coordinate. -/
def vacuumCovariance (n : ℕ) : LinearMap.BilinForm ℝ (Space n × Space n) :=
  (innerₗ (Space n)).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (innerₗ (Space n)).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

@[simp]
lemma vacuumCovariance_apply {n : ℕ} (x y : Space n × Space n) :
    vacuumCovariance n x y = ⟪x.1, y.1⟫_ℝ + ⟪x.2, y.2⟫_ℝ := rfl

/-- On the diagonal the vacuum covariance is `η(x, x) = ‖q‖² + ‖p‖²` for `x = (q, p)`, where `q`
is `x.1` and `p` is `x.2`. -/
lemma vacuumCovariance_apply_self {n : ℕ} (x : Space n × Space n) :
    vacuumCovariance n x x = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [vacuumCovariance_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The vacuum covariance is symmetric, `η(x, y) = η(y, x)`. -/
lemma vacuumCovariance_isSymm (n : ℕ) : (vacuumCovariance n).IsSymm :=
  ⟨fun x y => by simp [real_inner_comm]⟩

end

end Space
