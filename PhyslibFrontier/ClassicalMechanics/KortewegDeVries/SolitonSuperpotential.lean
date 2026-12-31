/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.DarbouxTransform
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SolitonProfile
/-!

# The KdV soliton superpotential

## i. Overview

The logarithmic derivative of a hyperbolic cosine gives two Darboux partner
potentials. The first vanishes
and the second is the KdV soliton. Thus free waves give spectral solutions for the
soliton without having to solve a new second-order equation.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSpectralSolution_solitonProfile_iff` describes
  all soliton spectral solutions away from the exceptional energy.

## iii. Table of contents

- A. From free waves to the soliton

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1, equation (5.4)](https://arxiv.org/pdf/1606.02946#page=25)
  for the spectral problem. [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. From free waves to the soliton

-/

/-- The superpotential connecting the vacuum to the KdV soliton of inverse width `k`
centred at `x₀`. -/
def solitonSuperpotential (k x₀ x : ℝ) : ℝ := k * Real.tanh (k * (x - x₀))

variable (k x₀ : ℝ) {a : ℝ} {ψ : ℝ → ℝ}

lemma solitonSuperpotential_apply (x : ℝ) :
    solitonSuperpotential k x₀ x = k * Real.tanh (k * (x - x₀)) := rfl

lemma hasDerivAt_solitonSuperpotential (x : ℝ) : HasDerivAt (solitonSuperpotential k x₀)
    (k ^ 2 - solitonSuperpotential k x₀ x ^ 2) x := by
  have d := ((hasDerivAt_id' x).sub_const x₀).const_mul k
  convert ((hasDerivAt_tanh _).comp x d).const_mul k using 1
  · rfl
  simp only [solitonSuperpotential_apply]
  ring

lemma solitonProfile_eq_two_mul_solitonSuperpotential_sq_sub_two_mul_sq (x : ℝ) :
    solitonProfile k x₀ x = 2 * solitonSuperpotential k x₀ x ^ 2 - 2 * k ^ 2 := by
  rw [solitonProfile_eq_tanh_sq_sub_one, solitonSuperpotential_apply]
  ring

/-- The soliton Darboux transform takes free waves to spectral solutions in the
KdV soliton potential. -/
lemma IsSpectralSolution.darbouxTransform_solitonSuperpotential
    (h : IsSpectralSolution 0 a ψ) :
    IsSpectralSolution (solitonProfile k x₀) a
      (KortewegDeVries.darbouxTransform (solitonSuperpotential k x₀) ψ) :=
  h.darbouxTransform (k := k) (by simpa using hasDerivAt_solitonSuperpotential k x₀)
    (by simpa using solitonProfile_eq_two_mul_solitonSuperpotential_sq_sub_two_mul_sq k x₀)

/-- Except at minus the squared inverse width, the spectral solutions in the KdV
soliton potential are precisely the Darboux transforms of free waves. -/
lemma isSpectralSolution_solitonProfile_iff (ha : a ≠ -(k ^ 2)) :
    IsSpectralSolution (solitonProfile k x₀) a ψ ↔
      ∃ φ, IsSpectralSolution 0 a φ ∧ darbouxTransform (solitonSuperpotential k x₀) φ = ψ :=
  isSpectralSolution_iff_exists_darbouxTransform
    (by simpa using hasDerivAt_solitonSuperpotential k x₀)
    (by simpa using solitonProfile_eq_two_mul_solitonSuperpotential_sq_sub_two_mul_sq k x₀) ha


variable {k}
open Filter Topology

lemma tendsto_solitonSuperpotential_atBot (hk : 0 < k) :
    Tendsto (solitonSuperpotential k x₀) atBot (𝓝 (-k)) := by
  have h : Tendsto (fun x : ℝ => x - x₀) atBot atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_right _ _ tendsto_id
  have ht := tendsto_tanh_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr h)
  simpa [Function.comp_def, solitonSuperpotential] using! ht.const_mul k

lemma tendsto_solitonSuperpotential_atTop (hk : 0 < k) :
    Tendsto (solitonSuperpotential k x₀) atTop (𝓝 k) := by
  have h : Tendsto (fun x : ℝ => x - x₀) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have ht := tendsto_tanh_atTop.comp ((tendsto_const_mul_atTop_of_pos hk).mpr h)
  simpa [Function.comp_def, solitonSuperpotential] using! ht.const_mul k

end ClassicalMechanics.KortewegDeVries
