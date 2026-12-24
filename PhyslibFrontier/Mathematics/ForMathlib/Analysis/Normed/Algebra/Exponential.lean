/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-!

# Exponentials of elements whose cube is plus or minus themselves

## i. Overview

Let `A` be an element of a real topological algebra. If `A³ = A`, every odd power of `A` is `A`
and every even power past the zeroth is `A²`. The exponential series of `t A` then collects into
the series of the hyperbolic sine and cosine:
`exp(t A) = 1 + sinh t A + (cosh t - 1) A²`. If instead `A³ = -A`, the signs alternate and the
series collects into the sine and cosine: `exp(t A) = 1 + sin t A + (1 - cos t) A²`.

For example, any `A` with `A² = 1`, such as the matrix `!![0, 1; 1, 0]`, has `A³ = A`.
The matrix `K` of the cross product with a unit vector of `ℝ³` is skew-symmetric with `K³ = -K`.
For it the second formula is Rodrigues' rotation formula.

## ii. Key results

- `NormedSpace.exp_smul_of_pow_three_eq_self` : the exponential when `A³ = A`.
- `NormedSpace.exp_smul_of_pow_three_eq_neg` : the exponential when `A³ = -A`.

## iii. Table of contents

- A. Exponentials when the cube is plus or minus the element

## iv. References

* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the relation
  `K³ = -K` and the resulting closed form of the exponential).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]

-/

@[expose] public section

namespace NormedSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
  [ContinuousSMul ℝ 𝔸] [T2Space 𝔸]

/-!

## A. Exponentials when the cube is plus or minus the element

-/

/-- If an element `A` of a real topological algebra satisfies `A³ = A`, then for every real `t`,
`exp(t A) = 1 + sinh t A + (cosh t - 1) A²`. The odd powers of `A` are `A`
and the even powers past the zeroth are `A²`, so the exponential series collects into the series
of the hyperbolic sine and cosine. -/
lemma exp_smul_of_pow_three_eq_self {A : 𝔸} (hA : A ^ 3 = A) (t : ℝ) :
    exp (t • A) = 1 + Real.sinh t • A + (Real.cosh t - 1) • A ^ 2 := by
  have hodd (k : ℕ) : A ^ (2 * k + 1) = A := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, ih, ← pow_succ', hA]
  have heven (k : ℕ) : A ^ (2 * (k + 1)) = A ^ 2 := by
    rw [show 2 * (k + 1) = 1 + (2 * k + 1) by ring, pow_add, hodd, pow_one, ← sq]
  rw [congrFun (exp_eq_tsum ℝ) _, show 1 + Real.sinh t • A + (Real.cosh t - 1) • A ^ 2 =
    ((1 - A ^ 2) + Real.cosh t • A ^ 2) + Real.sinh t • A by module]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · refine ((hasSum_ite_eq 0 _).add ((Real.hasSum_cosh t).smul_const _)).congr_fun fun k => ?_
    rcases k with _ | k
    · simp
    · rw [smul_pow, smul_smul, heven]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
      congr 1
      ring
  · refine ((Real.hasSum_sinh t).smul_const _).congr_fun fun k => ?_
    rw [smul_pow, smul_smul, hodd]
    congr 1
    ring

/-- If an element `A` of a real topological algebra satisfies `A³ = -A`, then for every real `t`,
`exp(t A) = 1 + sin t A + (1 - cos t) A²`. The odd powers of `A` are
`± A` and the even powers past the zeroth are `± A²`, so the exponential series collects into the
series of the sine and cosine. For the matrix of the cross product with a unit vector of `ℝ³`
this is Rodrigues' rotation formula. -/
lemma exp_smul_of_pow_three_eq_neg {A : 𝔸} (hA : A ^ 3 = -A) (t : ℝ) :
    exp (t • A) = 1 + Real.sin t • A + (1 - Real.cos t) • A ^ 2 := by
  have hodd (k : ℕ) : A ^ (2 * k + 1) = (-1 : ℝ) ^ k • A := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, ih, smul_mul_assoc,
        ← pow_succ', hA, pow_succ]
      module
  have heven (k : ℕ) : A ^ (2 * (k + 1)) = (-1 : ℝ) ^ (k + 1) • -A ^ 2 := by
    rw [show 2 * (k + 1) = 1 + (2 * k + 1) by ring, pow_add, hodd, pow_one, mul_smul_comm, ← sq,
      pow_succ]
    module
  rw [congrFun (exp_eq_tsum ℝ) _, show 1 + Real.sin t • A + (1 - Real.cos t) • A ^ 2 =
    ((1 + A ^ 2) + Real.cos t • -A ^ 2) + Real.sin t • A by module]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · refine ((hasSum_ite_eq 0 _).add ((Real.hasSum_cos t).smul_const _)).congr_fun fun k => ?_
    rcases k with _ | k
    · simp
    · rw [smul_pow, smul_smul, heven]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add, smul_smul]
      congr 1
      ring
  · refine ((Real.hasSum_sin t).smul_const _).congr_fun fun k => ?_
    rw [smul_pow, smul_smul, hodd, smul_smul]
    congr 1
    ring

end NormedSpace
