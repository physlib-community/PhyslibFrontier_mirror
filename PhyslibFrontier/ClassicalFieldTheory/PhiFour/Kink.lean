/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Mass
public import PhyslibFrontier.Mathematics.ForMathlib.Trigonometry.Tanh
/-!

# The static φ⁴ kink

## i. Overview

In one spatial dimension the field can approach different vacua at opposite ends
of the line. The kink is the increasing profile connecting the negative vacuum to
the positive one. Its slope is a quadratic function of the local field value.
Differentiating this first-order equation gives the static field equation.

## ii. Key results

- `ScalarField.PhiFour.tendsto_kink_atBot` and `ScalarField.PhiFour.tendsto_kink_atTop`
  give the vacuum boundary conditions.
- `ScalarField.PhiFour.deriv_kink_eq_sqrt_two_mul_potential`
  gives the positive Bogomolny equation.
- `ScalarField.PhiFour.deriv_deriv_kink` gives the static field equation.
- `ScalarField.PhiFour.deriv_kink_eq_mul_one_div_cosh_sq`
  gives the slope of the kink in terms of the mass.

## iii. Table of contents

- A. The profile and its boundary conditions
- B. The first-order and static field equations
- C. The kink in terms of the mass

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2](https://arxiv.org/pdf/2009.00355#page=4) for the Bogomolny equation and
  [section 2.2](https://arxiv.org/pdf/2009.00355#page=5), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Filter Topology MeasureTheory

variable (P : PhiFour)

/-!

## A. The profile and its boundary conditions

-/

/-- The static φ⁴ kink centered at the spatial coordinate `x₀`.
Setting the coupling and vacuum amplitude to one gives the rescaled kink of
Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]. -/
def kink (x₀ x : ℝ) : ℝ :=
  P.vacuumAmplitude * Real.tanh (Real.sqrt (P.coupling / 2) * P.vacuumAmplitude * (x - x₀))

@[simp]
lemma kink_self_eq_zero (x₀ : ℝ) : P.kink x₀ x₀ = 0 := by
  simp [kink]

/-- The kink stays strictly between the two vacua at every finite position. -/
lemma abs_kink_lt_vacuumAmplitude (x₀ x : ℝ) : |P.kink x₀ x| < P.vacuumAmplitude := by
  rw [kink, abs_mul, abs_of_pos P.vacuumAmplitude_pos]
  exact mul_lt_of_lt_one_right P.vacuumAmplitude_pos (Real.abs_tanh_lt_one _)

/-- The φ⁴ kink approaches the negative vacuum on the left
(cf. Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]). -/
lemma tendsto_kink_atBot (x₀ : ℝ) : Tendsto (P.kink x₀) atBot (𝓝 (-P.vacuumAmplitude)) := by
  have h := mul_pos (Real.sqrt_pos.mpr (half_pos P.coupling_pos)) P.vacuumAmplitude_pos
  have ht : Tendsto (fun x : ℝ => x - x₀) atBot atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, mul_neg, mul_one] using!
    (tendsto_tanh_atBot.comp ((tendsto_const_mul_atBot_of_pos h).mpr ht)).const_mul
      P.vacuumAmplitude

/-- The φ⁴ kink approaches the positive vacuum on the right
(cf. Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]). -/
lemma tendsto_kink_atTop (x₀ : ℝ) : Tendsto (P.kink x₀) atTop (𝓝 P.vacuumAmplitude) := by
  have h := mul_pos (Real.sqrt_pos.mpr (half_pos P.coupling_pos)) P.vacuumAmplitude_pos
  have ht : Tendsto (fun x : ℝ => x - x₀) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, mul_one] using!
    (tendsto_tanh_atTop.comp ((tendsto_const_mul_atTop_of_pos h).mpr ht)).const_mul
      P.vacuumAmplitude

/-!

## B. The first-order and static field equations

-/

lemma hasDerivAt_kink (x₀ x : ℝ) : HasDerivAt (P.kink x₀)
    (Real.sqrt (P.coupling / 2) * (P.vacuumAmplitude ^ 2 - P.kink x₀ x ^ 2)) x := by
  have h := ((hasDerivAt_id' x).sub_const x₀).const_mul
    (Real.sqrt (P.coupling / 2) * P.vacuumAmplitude)
  convert ((hasDerivAt_tanh _).comp x h).const_mul P.vacuumAmplitude using 1
  · rfl
  simp only [kink]
  ring

lemma deriv_kink (x₀ x : ℝ) : deriv (P.kink x₀) x =
    Real.sqrt (P.coupling / 2) * (P.vacuumAmplitude ^ 2 - P.kink x₀ x ^ 2) :=
  (P.hasDerivAt_kink x₀ x).deriv

lemma deriv_kink_pos (x₀ x : ℝ) : 0 < deriv (P.kink x₀) x := by
  rw [P.deriv_kink]
  apply mul_pos (Real.sqrt_pos.mpr (half_pos P.coupling_pos))
  exact sub_pos.mpr (sq_lt_sq.mpr ((P.abs_kink_lt_vacuumAmplitude x₀ x).trans_le (le_abs_self _)))

/-- The gradient and potential contributions to the kink energy density are equal. -/
lemma deriv_kink_sq_div_two_eq_potential (x₀ x : ℝ) :
    deriv (P.kink x₀) x ^ 2 / 2 = P.potential (P.kink x₀ x) := by
  rw [P.deriv_kink, mul_pow, Real.sq_sqrt (half_pos P.coupling_pos).le, potential]
  ring

/-- The φ⁴ kink solves the positive branch of the Bogomolny equation
(cf. Lizunova and van Wezel, §2 [ref: lizunova_van_wezel_2020]). -/
lemma deriv_kink_eq_sqrt_two_mul_potential (x₀ x : ℝ) :
    deriv (P.kink x₀) x = Real.sqrt (2 * P.potential (P.kink x₀ x)) := by
  rw [← P.deriv_kink_sq_div_two_eq_potential, mul_div_cancel₀ _ two_ne_zero,
    Real.sqrt_sq (P.deriv_kink_pos x₀ x).le]

lemma hasDerivAt_deriv_kink (x₀ x : ℝ) : HasDerivAt (deriv (P.kink x₀))
    (deriv P.potential (P.kink x₀ x)) x := by
  rw [show deriv (P.kink x₀) = _ from funext (P.deriv_kink x₀), P.deriv_potential]
  convert (((P.hasDerivAt_kink x₀ x).pow 2).const_sub (P.vacuumAmplitude ^ 2)).const_mul
    (Real.sqrt (P.coupling / 2)) using 1
  linear_combination 2 * P.kink x₀ x * (P.vacuumAmplitude ^ 2 - P.kink x₀ x ^ 2) *
    Real.sq_sqrt (half_pos P.coupling_pos).le

/-- The translated φ⁴ kink solves the static field equation
(cf. Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]). -/
lemma deriv_deriv_kink (x₀ x : ℝ) :
    deriv (deriv (P.kink x₀)) x = deriv P.potential (P.kink x₀ x) :=
  (P.hasDerivAt_deriv_kink x₀ x).deriv

lemma contDiff_kink (x₀ : ℝ) {n : ℕ} : ContDiff ℝ n (P.kink x₀) :=
  contDiff_const.mul (contDiff_tanh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma contDiff_one_kink (x₀ : ℝ) : ContDiff ℝ 1 (P.kink x₀) :=
  P.contDiff_kink x₀

lemma integrable_deriv_kink (x₀ : ℝ) : Integrable (deriv (P.kink x₀)) := by
  have hc : Continuous (deriv (P.kink x₀)) :=
    (P.contDiff_one_kink x₀).continuous_deriv le_rfl
  have hn : Tendsto (fun r : ℝ => -r) atTop atBot := tendsto_neg_atTop_atBot
  refine integrable_of_intervalIntegral_norm_tendsto _ (fun _ => hc.integrableOn_Ioc) hn
    tendsto_id (((P.tendsto_kink_atTop x₀).sub ((P.tendsto_kink_atBot x₀).comp hn)).congr
      fun r => ?_)
  simp only [id, Function.comp_apply, Real.norm_of_nonneg (P.deriv_kink_pos x₀ _).le]
  exact (intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (P.hasDerivAt_kink x₀ x).differentiableAt) (hc.intervalIntegrable _ _)).symm

lemma memLp_two_of_sq_le_mul_deriv_kink (x₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h : ∀ x, f x ^ 2 ≤ C * deriv (P.kink x₀) x) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ((P.integrable_deriv_kink x₀).const_mul C).mono' (hf.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h x

/-!

## C. The kink in terms of the mass

-/

lemma kink_eq_mul_tanh_mass (x₀ x : ℝ) :
    P.kink x₀ x = P.vacuumAmplitude * Real.tanh (P.mass / 2 * (x - x₀)) := by
  rw [kink, sqrt_coupling_div_two_mul_vacuumAmplitude]

/-- The slope of the φ⁴ kink at the position `x` is proportional to `1 / cosh² y` with
`y = m (x - x₀) / 2`, where `m` is the mass of small oscillations about either vacuum and `x₀` the
center of the kink. -/
lemma deriv_kink_eq_mul_one_div_cosh_sq (x₀ x : ℝ) : deriv (P.kink x₀) x =
    P.mass * P.vacuumAmplitude / 2 * (1 / Real.cosh (P.mass / 2 * (x - x₀)) ^ 2) := by
  rw [P.deriv_kink, P.kink_eq_mul_tanh_mass, ← Real.one_sub_tanh_sq]
  linear_combination P.vacuumAmplitude * (1 - Real.tanh (P.mass / 2 * (x - x₀)) ^ 2) *
    P.sqrt_coupling_div_two_mul_vacuumAmplitude

end ScalarField.PhiFour
