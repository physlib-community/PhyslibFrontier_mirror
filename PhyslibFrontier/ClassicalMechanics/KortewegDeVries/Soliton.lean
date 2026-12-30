/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SolitonProfile
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.TravellingWave
/-!

# Propagation of the Korteweg–de Vries soliton

## i. Overview

A solitary depression of inverse width `k > 0` travels to the right without changing shape.
Its depth is `2 * k ^ 2` and its speed is `4 * k ^ 2`. We take `x₀` to be the initial
centre, the negative of the shift in Torrielli's equation (5.2).

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSolution_soliton` verifies the KdV equation.
- `ClassicalMechanics.KortewegDeVries.soliton_centre` gives the value at the moving centre.
- `ClassicalMechanics.KortewegDeVries.tendsto_soliton_atBot` and
  `ClassicalMechanics.KortewegDeVries.tendsto_soliton_atTop` give the boundary conditions.

## iii. Table of contents

- A. Propagation and localization
- B. Solution of the KdV equation

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [equation (5.2)](https://arxiv.org/pdf/1606.02946#page=24) and
  [equation (5.29)](https://arxiv.org/pdf/1606.02946#page=29).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

open Filter Topology

variable (k x₀ : ℝ)

/-!

## A. Propagation and localization

-/

/-- The KdV soliton with initial centre `x₀` and inverse width `k`, moving at speed
`4 * k ^ 2`. At zero inverse width this is the zero solution. -/
def soliton : ℝ → ℝ → ℝ := travellingWave (solitonProfile k x₀) (4 * k ^ 2)

lemma soliton_apply (t x : ℝ) : soliton k x₀ t x =
    solitonProfile k x₀ (x - 4 * k ^ 2 * t) := rfl

/-- The value at the moving centre of the KdV soliton is minus half its speed. -/
lemma soliton_centre (t : ℝ) : soliton k x₀ t (x₀ + 4 * k ^ 2 * t) = -(2 * k ^ 2) := by
  simp [soliton_apply, solitonProfile_eq_tanh_sq_sub_one]

/-- The KdV soliton reaches its minimum at its moving centre. -/
lemma soliton_centre_le (t x : ℝ) :
    soliton k x₀ t (x₀ + 4 * k ^ 2 * t) ≤ soliton k x₀ t x := by
  rw [soliton_centre, soliton_apply, solitonProfile_eq_tanh_sq_sub_one, mul_sub, mul_one]
  rw [sub_eq_add_neg, le_add_iff_nonneg_left]
  positivity

variable {k}

/-- A KdV soliton of positive inverse width lies strictly below the undisturbed level. -/
lemma soliton_neg (hk : 0 < k) (t x : ℝ) : soliton k x₀ t x < 0 := by
  rw [soliton_apply, solitonProfile_eq_div_cosh_sq, neg_div]
  exact neg_neg_of_pos (div_pos (by positivity) (pow_pos (Real.cosh_pos _) _))

/-- The KdV soliton approaches the undisturbed level far to the left. -/
lemma tendsto_soliton_atBot (hk : 0 < k) (t : ℝ) :
    Tendsto (soliton k x₀ t) atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x - 4 * k ^ 2 * t - x₀) atBot atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _ tendsto_id)
  have ht := tendsto_tanh_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr h)
  rw [show soliton k x₀ t = _ from funext (soliton_apply k x₀ t)]
  simp only [solitonProfile_eq_tanh_sq_sub_one]
  simpa [Function.comp_def] using ((ht.pow 2).sub_const 1).const_mul (2 * k ^ 2)

/-- The KdV soliton approaches the undisturbed level far to the right. -/
lemma tendsto_soliton_atTop (hk : 0 < k) (t : ℝ) :
    Tendsto (soliton k x₀ t) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x - 4 * k ^ 2 * t - x₀) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have ht := tendsto_tanh_atTop.comp ((tendsto_const_mul_atTop_of_pos hk).mpr h)
  rw [show soliton k x₀ t = _ from funext (soliton_apply k x₀ t)]
  simp only [solitonProfile_eq_tanh_sq_sub_one]
  simpa [Function.comp_def] using ((ht.pow 2).sub_const 1).const_mul (2 * k ^ 2)

variable (k)

/-!

## B. Solution of the KdV equation

-/

/-- The travelling soliton solves the Korteweg–de Vries equation for all time. -/
lemma isSolution_soliton : IsSolution (soliton k x₀) := by
  apply (isSolution_travellingWave_iff (4 * k ^ 2)
    (fun x => (hasDerivAt_solitonProfile k x₀ x).differentiableAt)
    (fun x => (hasDerivAt_deriv_solitonProfile k x₀ x).differentiableAt)).mpr
  exact ⟨0, fun x => by rw [deriv_deriv_solitonProfile, add_zero]⟩

end ClassicalMechanics.KortewegDeVries
