/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.ModifiedNewtonianDynamics.Basic
/-!

# The simple interpolating function of modified Newtonian dynamics

## i. Overview

The simple interpolating function is `μ(x) = x / (1 + x)`. It is close to `x` for small `x`, the
deep-MOND regime, and tends to `1` for large `x`, the Newtonian regime.

With it, Milgrom's law `μ(a / a₀) a = a_N` is the quadratic equation `a² = a_N (a + a₀)`. For every
Newtonian acceleration `a_N > 0` it has one positive solution,
`a = (a_N + √(a_N² + 4 a_N a₀)) / 2`.

## ii. Key results

- `ModifiedNewtonianDynamics.simpleInterpolatingFunction` : the function `μ(x) = x / (1 + x)`.
- `ModifiedNewtonianDynamics.milgromLaw_simpleInterpolatingFunction_iff_sq` : Milgrom's law is
  `a² = a_N (a + a₀)`.
- `ModifiedNewtonianDynamics.pos_and_milgromLaw_simpleInterpolatingFunction_iff` : the unique
  positive solution of Milgrom's law.

## iii. Table of contents

- A. The simple interpolating function
- B. Milgrom's law solved for the acceleration

## iv. References

* B. Famaey and J. Binney, Modified Newtonian dynamics in the Milky Way, Section 3.1, equation (3)
  (the simple interpolating function, under that name).
  <https://ar5iv.labs.arxiv.org/html/astro-ph/0506723#S3.SS1>. [ref: famaey_binney_2005]
* B. Famaey and S. McGaugh, Modified Newtonian Dynamics (MOND): Observational Phenomenology and
  Relativistic Extensions, Section 6.2, equation (42) (the simple interpolating function) and
  equation (43) (Milgrom's law solved for the acceleration, as the factor `a / a_N` in terms of
  `a_N / a₀`). <https://ar5iv.labs.arxiv.org/html/1112.3960#S6.SS2>. [ref: famaey_mcgaugh_2012]

-/

@[expose] public section

namespace Cosmology.ModifiedNewtonianDynamics

/-!

## A. The simple interpolating function

-/

/-- The simple interpolating function `μ(x) = x / (1 + x)`, equation (3) of Famaey and Binney. -/
noncomputable def simpleInterpolatingFunction (x : ℝ) : ℝ := x / (1 + x)

/-- The simple interpolating function is `μ(x) = x / (1 + x)`. -/
lemma simpleInterpolatingFunction_eq (x : ℝ) : simpleInterpolatingFunction x = x / (1 + x) := rfl

/-!

## B. Milgrom's law solved for the acceleration

-/

variable {T : ModifiedNewtonianDynamics}

/-- With the simple interpolating function, Milgrom's law for an acceleration `a > 0` and the
  Newtonian acceleration `a_N` is a quadratic equation. -/
lemma milgromLaw_simpleInterpolatingFunction_iff_sq
    (hμ : T.interpolatingFunction = simpleInterpolatingFunction) {a : ℝ} (ha : 0 < a) (a_N : ℝ) :
    T.MilgromLaw a a_N ↔ a ^ 2 = a_N * (a + T.accelerationConstant) := by
  have h₀ := T.accelerationConstant_pos
  have h : simpleInterpolatingFunction (a / T.accelerationConstant) * a =
      a ^ 2 / (a + T.accelerationConstant) := by
    rw [simpleInterpolatingFunction_eq]
    field_simp
    ring
  rw [T.milgromLaw_iff_of_pos ha, hμ, h, div_eq_iff (by positivity)]

/-- With the simple interpolating function and a Newtonian acceleration `a_N > 0`, Milgrom's law
  has exactly one positive solution for the acceleration `a`. The solution is equation (43) of
  Famaey and McGaugh. -/
lemma pos_and_milgromLaw_simpleInterpolatingFunction_iff
    (hμ : T.interpolatingFunction = simpleInterpolatingFunction) {a_N : ℝ} (hN : 0 < a_N)
    (a : ℝ) :
    0 < a ∧ T.MilgromLaw a a_N ↔
      a = (a_N + √(a_N ^ 2 + 4 * a_N * T.accelerationConstant)) / 2 := by
  have h₀ := T.accelerationConstant_pos
  have hs := Real.sq_sqrt (show 0 ≤ a_N ^ 2 + 4 * a_N * T.accelerationConstant by positivity)
  have hlt : a_N < √(a_N ^ 2 + 4 * a_N * T.accelerationConstant) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hN h₀])
  constructor
  · rintro ⟨ha, h⟩
    rw [milgromLaw_simpleInterpolatingFunction_iff_sq hμ ha] at h
    have hprod : (2 * a - a_N - √(a_N ^ 2 + 4 * a_N * T.accelerationConstant)) *
        (2 * a - a_N + √(a_N ^ 2 + 4 * a_N * T.accelerationConstant)) = 0 := by
      linear_combination 4 * h - hs
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  · rintro rfl
    have ha : 0 < (a_N + √(a_N ^ 2 + 4 * a_N * T.accelerationConstant)) / 2 := by linarith
    refine ⟨ha, (milgromLaw_simpleInterpolatingFunction_iff_sq hμ ha a_N).mpr ?_⟩
    linear_combination hs / 4

end Cosmology.ModifiedNewtonianDynamics
