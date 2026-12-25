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

There are no references for this file.

-/

@[expose] public section

namespace ModifiedNewtonianDynamics

/-!

## A. The simple interpolating function

-/

/-- The simple interpolating function `μ(x) = x / (1 + x)`. -/
noncomputable def simpleInterpolatingFunction (x : ℝ) : ℝ := x / (1 + x)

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
    rw [simpleInterpolatingFunction]
    field_simp
    ring
  rw [T.milgromLaw_iff_of_pos ha, hμ, h, div_eq_iff (by positivity)]

/-- With the simple interpolating function and a Newtonian acceleration `a_N > 0`, Milgrom's law
  has exactly one positive solution for the acceleration `a`. -/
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

end ModifiedNewtonianDynamics
