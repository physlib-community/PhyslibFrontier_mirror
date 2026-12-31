/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SolitonSuperpotential
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.Soliton
/-!

# The exceptional spectral solution of the KdV soliton

## i. Overview

At the energy where the two Darboux transformations cease to be inverses up to
scale, the soliton supports a mode that decays on both sides. We take its value
at the soliton centre to be one rather than imposing unit integral of its square.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSpectralSolution_solitonBoundState` gives
  the energy of the hyperbolic secant mode.
- `ClassicalMechanics.KortewegDeVries.solitonProfile_eq_mul_solitonBoundState_sq`
  recovers the soliton profile from the squared mode.

## iii. Table of contents

- A. The exceptional mode
- B. Spatial decay

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25)
  for the spectral problem. [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

open Filter Topology

/-!

## A. The exceptional mode

-/

/-- The bound mode of a KdV soliton centred at `x₀` with positive inverse width `k`.
At zero inverse width this formula gives the constant one, not a bound mode. -/
def solitonBoundState (k x₀ x : ℝ) : ℝ := (Real.cosh (k * (x - x₀)))⁻¹

variable (k x₀ : ℝ)

lemma solitonBoundState_apply (x : ℝ) :
    solitonBoundState k x₀ x = (Real.cosh (k * (x - x₀)))⁻¹ := rfl

lemma solitonBoundState_centre : solitonBoundState k x₀ x₀ = 1 := by
  simp [solitonBoundState_apply]

/-- The soliton bound mode has no nodes. -/
lemma solitonBoundState_pos (x : ℝ) : 0 < solitonBoundState k x₀ x :=
  inv_pos.mpr (Real.cosh_pos _)

lemma hasDerivAt_solitonBoundState (x : ℝ) : HasDerivAt (solitonBoundState k x₀)
    (-solitonSuperpotential k x₀ x * solitonBoundState k x₀ x) x := by
  have d := ((hasDerivAt_id' x).sub_const x₀).const_mul k
  have hn := (Real.cosh_pos (k * (x - x₀))).ne'
  convert d.cosh.inv hn using 1
  · rfl
  rw [solitonSuperpotential_apply, solitonBoundState_apply, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The reverse Darboux transformation annihilates the soliton bound mode. -/
lemma darbouxTransform_neg_solitonSuperpotential_solitonBoundState :
    darbouxTransform (-solitonSuperpotential k x₀) (solitonBoundState k x₀) = 0 := by
  funext x
  simp [darbouxTransform_apply, (hasDerivAt_solitonBoundState k x₀ x).deriv]

/-- The soliton bound mode has energy minus the square of the inverse width. -/
lemma isSpectralSolution_solitonBoundState :
    IsSpectralSolution (solitonProfile k x₀) (-(k ^ 2)) (solitonBoundState k x₀) := by
  have d := hasDerivAt_solitonBoundState k x₀
  refine ⟨fun x => (d x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (d y).deriv]
  convert (hasDerivAt_solitonSuperpotential k x₀ x).neg.mul (d x) using 1
  rw [solitonProfile_eq_two_mul_solitonSuperpotential_sq_sub_two_mul_sq, Pi.neg_apply]
  ring

/-- The KdV soliton profile is proportional to the square of its bound mode. -/
lemma solitonProfile_eq_mul_solitonBoundState_sq (x : ℝ) :
    solitonProfile k x₀ x = -(2 * k ^ 2) * solitonBoundState k x₀ x ^ 2 := by
  rw [solitonProfile_eq_div_cosh_sq, solitonBoundState_apply, inv_pow, div_eq_mul_inv]

/-!

## B. Spatial decay

-/

variable {k}

lemma tendsto_solitonBoundState_of_tendsto_soliton (hk : 0 < k) {l : Filter ℝ}
    (h : Tendsto (soliton k x₀ 0) l (𝓝 0)) : Tendsto (solitonBoundState k x₀) l (𝓝 0) := by
  have e : solitonBoundState k x₀ = fun x => √(soliton k x₀ 0 x / -(2 * k ^ 2)) := by
    funext x
    have hn : -(2 * k ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
    rw [soliton_apply, mul_zero, sub_zero, solitonProfile_eq_mul_solitonBoundState_sq,
      mul_div_cancel_left₀ _ hn, Real.sqrt_sq (solitonBoundState_pos k x₀ x).le]
  rw [e]
  simpa using (h.div_const (-(2 * k ^ 2))).sqrt

/-- The soliton bound mode decays far to the left. -/
lemma tendsto_solitonBoundState_atBot (hk : 0 < k) :
    Tendsto (solitonBoundState k x₀) atBot (𝓝 0) :=
  tendsto_solitonBoundState_of_tendsto_soliton x₀ hk (tendsto_soliton_atBot x₀ hk 0)

/-- The soliton bound mode decays far to the right. -/
lemma tendsto_solitonBoundState_atTop (hk : 0 < k) :
    Tendsto (solitonBoundState k x₀) atTop (𝓝 0) :=
  tendsto_solitonBoundState_of_tendsto_soliton x₀ hk (tendsto_soliton_atTop x₀ hk 0)

end ClassicalMechanics.KortewegDeVries
