/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.Basic
/-!

# Feynman parametrisation

## i. Overview

At fixed loop momentum, Feynman parametrisation replaces a product of scalar propagators
by a power of a single propagator averaged over a simplex. We assume positive real
propagator denominators, as for massive particles in Euclidean momentum space.

## ii. Key results

- `FeynmanParametrisation.scalarPropagator_mul_eq_integral` combines two propagators.

## iii. Table of contents

- A. Combining two denominators

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.3, equation (2.171).
  <https://arxiv.org/pdf/2201.03593#page=47>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

namespace FeynmanParametrisation

/-!

## A. Combining two denominators

-/

/-- The combined propagator denominator gives the first denominator `A` weight `x`
and the second denominator `B` weight `1 - x` for Feynman parameter `x`. -/
def combinedDenominator (A B x : ℝ) : ℝ := x * A + (1 - x) * B

lemma combinedDenominator_eq_lineMap (A B x : ℝ) :
    combinedDenominator A B x = AffineMap.lineMap B A x := by
  rw [AffineMap.lineMap_apply_ring, add_comm, combinedDenominator]

@[simp]
lemma combinedDenominator_self (A x : ℝ) : combinedDenominator A A x = A := by
  rw [combinedDenominator_eq_lineMap, AffineMap.lineMap_same_apply]

variable {A B x : ℝ}

@[simp]
lemma combinedDenominator_zero (A B : ℝ) : combinedDenominator A B 0 = B := by
  simp [combinedDenominator]

@[simp]
lemma combinedDenominator_one (A B : ℝ) : combinedDenominator A B 1 = A := by
  simp [combinedDenominator]

lemma combinedDenominator_pos (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < combinedDenominator A B x := by
  rcases hx.1.eq_or_lt with h | h
  · simpa [← h] using hB
  exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg (sub_nonneg.mpr hx.2) hB.le)

/-- The derivative with respect to the Feynman parameter is the difference of the two
propagator denominators. -/
lemma hasDerivAt_combinedDenominator (A B x : ℝ) :
    HasDerivAt (combinedDenominator A B) (A - B) x := by
  rw [funext (combinedDenominator_eq_lineMap A B)]
  exact AffineMap.hasDerivAt_lineMap

/-- The product of `n + 1` propagators with positive denominator `A` and one with positive
denominator `B` equals the average of the `(n + 2)`nd power of the combined propagator
over Feynman parameters `0 ≤ x ≤ 1` with weight `(n + 1) * x ^ n`. -/
lemma scalarPropagator_pow_mul_eq_mul_integral (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    scalarPropagator A ^ (n + 1) * scalarPropagator B =
      (n + 1 : ℝ) * ∫ x in (0 : ℝ)..1,
        x ^ n * scalarPropagator (combinedDenominator A B x) ^ (n + 2) := by
  simp only [scalarPropagator_eq_inv, inv_pow, ← div_eq_mul_inv]
  let F := fun x => (x / combinedDenominator A B x) ^ (n + 1) / B
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((n + 1 : ℝ) * (x ^ n / combinedDenominator A B x ^ (n + 2))) x := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    have h := (combinedDenominator_pos hA hB hx).ne'
    have hq : HasDerivAt (fun y => y / combinedDenominator A B y)
        (B / combinedDenominator A B x ^ 2) x := by
      convert (hasDerivAt_id' x).div (hasDerivAt_combinedDenominator A B x) h using 1
      rw [combinedDenominator_eq_lineMap, AffineMap.lineMap_apply_ring]
      ring
    convert (hq.pow (n + 1)).div_const B using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_pow, pow_add]
    field_simp
  have intervalIntegrable_pow_div_combinedDenominator_pow :
      IntervalIntegrable (fun x => x ^ n / combinedDenominator A B x ^ (n + 2))
        MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_id.pow n).div
      ((show Continuous (combinedDenominator A B) from continuous_iff_continuousAt.mpr
        fun x => (hasDerivAt_combinedDenominator A B x).continuousAt).continuousOn.pow (n + 2))
      (fun _ hx => pow_ne_zero _ (combinedDenominator_pos hA hB hx).ne')
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_pow_div_combinedDenominator_pow.const_mul _)]
  simp [F, div_eq_mul_inv]

/-- The product of two scalar propagators with positive denominators `A` and `B` equals the
uniform average of the squared propagator with denominator `x * A + (1 - x) * B` over the
Feynman parameter `x` from 0 to 1. -/
lemma scalarPropagator_mul_eq_integral (hA : 0 < A) (hB : 0 < B) :
    scalarPropagator A * scalarPropagator B =
      ∫ x in (0 : ℝ)..1, scalarPropagator (combinedDenominator A B x) ^ 2 := by
  simpa using scalarPropagator_pow_mul_eq_mul_integral hA hB 0

end FeynmanParametrisation
