/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.Basic
public import PhyslibFrontier.ClassicalMechanics.TravellingWave
/-!

# Travelling waves of the Korteweg–de Vries equation

## i. Overview

For a wave of fixed shape moving at velocity `v`, the KdV equation becomes an ordinary
differential equation for the profile. Integrating once leaves a second-order equation
with a free constant, so the reduction does not require decay at infinity.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSolution_travellingWave_iff` gives the integrated
  profile equation.

## iii. Table of contents

- A. Travelling waves

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.1)](https://arxiv.org/pdf/1606.02946#page=24).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Travelling waves

-/

variable {f : ℝ → ℝ} (v : ℝ)

/-- A travelling wave solves KdV exactly when its profile satisfies the third-order
travelling wave equation. -/
lemma isSolution_travellingWave_iff_deriv (hf : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f)) (hf₃ : Differentiable ℝ (deriv (deriv f))) :
    IsSolution (travellingWave f v) ↔ ∀ x, deriv (deriv (deriv f)) x =
      (v + 6 * f x) * deriv f x := by
  constructor
  · intro h x
    have he := h.equation 0 x
    rw [(hasDerivAt_travellingWave_time v hf 0 x).deriv, travellingWave_zero,
      mul_zero, sub_zero] at he
    linarith
  · intro h
    refine ⟨fun x t => (hasDerivAt_travellingWave_time v hf t x).differentiableAt,
      fun t x => (hasDerivAt_travellingWave_space v hf t x).differentiableAt, ?_, ?_, ?_⟩
    · intro t
      rw [deriv_travellingWave v hf]
      exact fun x => (hasDerivAt_travellingWave_space v hf₂ t x).differentiableAt
    · intro t
      rw [deriv_travellingWave v hf, deriv_travellingWave v hf₂]
      exact fun x => (hasDerivAt_travellingWave_space v hf₃ t x).differentiableAt
    · intro t x
      rw [(hasDerivAt_travellingWave_time v hf t x).deriv, deriv_travellingWave v hf,
        deriv_travellingWave v hf₂, deriv_travellingWave v hf₃]
      simp only [travellingWave_apply, h]
      ring

/-- A travelling wave solves KdV exactly when its profile satisfies the integrated
KdV travelling wave equation for some integration constant. -/
lemma isSolution_travellingWave_iff (hf : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f)) :
    IsSolution (travellingWave f v) ↔ ∃ C : ℝ, ∀ x,
      deriv (deriv f) x = v * f x + 3 * f x ^ 2 + C := by
  let g := fun x => v * f x + 3 * f x ^ 2
  have hg (x : ℝ) : HasDerivAt g ((v + 6 * f x) * deriv f x) x := by
    have hx := (hf x).hasDerivAt
    convert (hx.const_mul v).add ((hx.pow 2).const_mul 3) using 1
    ring
  constructor
  · intro h
    have hf₃ := h.space₃ 0
    rw [travellingWave_zero] at hf₃
    have he := (isSolution_travellingWave_iff_deriv v hf hf₂ hf₃).mp h
    have hd (x : ℝ) : HasDerivAt (deriv (deriv f) - g) 0 x := by
      simpa only [he, sub_self] using ((hf₃ x).hasDerivAt.sub (hg x))
    refine ⟨(deriv (deriv f) - g) 0, fun x => ?_⟩
    rw [← is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0, Pi.sub_apply]
    simp only [g]
    ring
  · rintro ⟨C, h⟩
    have hd (x : ℝ) : HasDerivAt (deriv (deriv f)) ((v + 6 * f x) * deriv f x) x := by
      rw [funext h]
      exact (hg x).add_const C
    exact (isSolution_travellingWave_iff_deriv v hf hf₂
      (fun x => (hd x).differentiableAt)).mpr fun x => (hd x).deriv

end ClassicalMechanics.KortewegDeVries
