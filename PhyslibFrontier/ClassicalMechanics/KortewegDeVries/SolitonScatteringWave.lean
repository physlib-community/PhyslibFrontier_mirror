/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SolitonSuperpotential
public import PhyslibFrontier.ClassicalMechanics.KortewegDeVries.SolitonTransmissionAmplitude
public import Mathlib.Analysis.Complex.RealDeriv
/-!

# Reflectionless scattering by the KdV soliton

## i. Overview

For positive wave number we send a plane wave of unit amplitude from the left.
The complex wave packages two real solutions of the spatial spectral problem.
After removing the incident phase, both the wave and its derivative have limits
at each end. There is no reflected wave and the transmitted wave differs from
the incident wave only by a phase. The formula also covers negative wave numbers
by conjugation, with the normalisation still imposed on the left.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.isSpectralSolution_solitonScatteringWave`
  verifies the two real spectral equations.
- `ClassicalMechanics.KortewegDeVries.tendsto_solitonScatteringWave_div_exp_atBot`
  gives the incident boundary condition.
- `ClassicalMechanics.KortewegDeVries.tendsto_solitonScatteringWave_div_exp_atTop`
  gives the transmission amplitude.

## iii. Table of contents

- A. The scattering wave
- B. The spectral equation
- C. Scattering asymptotics

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5.1](https://arxiv.org/pdf/1606.02946#page=25)
  for the spectral problem and scattering data. [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

open Filter Topology Complex

/-!

## A. The scattering wave

-/

/-- The scattering wave of wave number `p` for the KdV soliton with positive
inverse width `k` and centre `x₀`, normalised on the left. -/
def solitonScatteringWave (k x₀ p x : ℝ) : ℂ :=
  ((solitonIncidentAmplitude k p)⁻¹ * (p * I - solitonSuperpotential k x₀ x)) *
      exp (↑(p * x) * I)

variable (k x₀ p : ℝ)

lemma solitonScatteringWave_apply (x : ℝ) : solitonScatteringWave k x₀ p x =
    ((solitonIncidentAmplitude k p)⁻¹ * (p * I - solitonSuperpotential k x₀ x)) *
      exp (↑(p * x) * I) := rfl

lemma solitonScatteringWave_div_exp (x : ℝ) :
    solitonScatteringWave k x₀ p x / exp (↑(p * x) * I) =
      (solitonIncidentAmplitude k p)⁻¹ * (p * I - solitonSuperpotential k x₀ x) := by
  rw [solitonScatteringWave_apply, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-!

## B. The spectral equation

-/

/-- The KdV soliton scattering wave is a normalised pair of Darboux transforms of free waves. -/
lemma solitonScatteringWave_eq_darbouxTransform (x : ℝ) :
    solitonScatteringWave k x₀ p x = (solitonIncidentAmplitude k p)⁻¹ *
      (↑(darbouxTransform (solitonSuperpotential k x₀) (fun y => Real.cos (p * y)) x) +
       ↑(darbouxTransform (solitonSuperpotential k x₀) (fun y => Real.sin (p * y)) x) * I) := by
  have d := (hasDerivAt_id' x).const_mul p
  rw [solitonScatteringWave_apply, exp_mul_I, darbouxTransform_apply, darbouxTransform_apply,
    d.cos.deriv, d.sin.deriv]
  push_cast
  linear_combination ((solitonIncidentAmplitude k p)⁻¹ * p * sin (↑p * ↑x)) * I_sq

/-- Both quadratures of the KdV soliton scattering wave solve the stationary Schrödinger
equation in the soliton potential at the squared wave number. -/
lemma isSpectralSolution_solitonScatteringWave :
    IsSpectralSolution (solitonProfile k x₀) (p ^ 2)
      (fun x => (solitonScatteringWave k x₀ p x).re) ∧
    IsSpectralSolution (solitonProfile k x₀) (p ^ 2)
      (fun x => (solitonScatteringWave k x₀ p x).im) := by
  have c := (isSpectralSolution_zero_cos p).darbouxTransform_solitonSuperpotential k x₀
  have s := (isSpectralSolution_zero_sin p).darbouxTransform_solitonSuperpotential k x₀
  let z := (solitonIncidentAmplitude k p)⁻¹
  simp only [solitonScatteringWave_eq_darbouxTransform, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  constructor
  · simpa only [neg_mul, sub_eq_add_neg] using (c.const_mul z.re).add (s.const_mul (-z.im))
  · exact (s.const_mul z.re).add (c.const_mul z.im)

lemma hasDerivAt_solitonScatteringWave (x : ℝ) :
    HasDerivAt (solitonScatteringWave k x₀ p)
      (((solitonIncidentAmplitude k p)⁻¹ *
        (↑(solitonSuperpotential k x₀ x) ^ 2 - (k : ℂ) ^ 2) +
        (solitonIncidentAmplitude k p)⁻¹ * (p * I - solitonSuperpotential k x₀ x) * (p * I)) *
        exp (↑(p * x) * I)) x := by
  have d := ((hasDerivAt_solitonSuperpotential k x₀ x).ofReal_comp.const_sub
    (p * I)).const_mul (solitonIncidentAmplitude k p)⁻¹
  have e := (((hasDerivAt_id' x).const_mul p).ofReal_comp.mul_const I).cexp
  convert d.mul e using 1
  · rfl
  push_cast
  ring

/-!

## C. Scattering asymptotics

-/

lemma tendsto_solitonScatteringWave_div_exp {l : Filter ℝ} {w : ℝ}
    (h : Tendsto (solitonSuperpotential k x₀) l (𝓝 w)) :
    Tendsto (fun x => solitonScatteringWave k x₀ p x / exp (↑(p * x) * I)) l
      (𝓝 ((solitonIncidentAmplitude k p)⁻¹ * (p * I - w))) := by
  simp only [solitonScatteringWave_div_exp]
  exact (h.ofReal.const_sub (p * I)).const_mul _

lemma tendsto_deriv_solitonScatteringWave_div_exp {l : Filter ℝ} {w : ℝ}
    (h : Tendsto (solitonSuperpotential k x₀) l (𝓝 w)) (hw : w ^ 2 = k ^ 2) :
    Tendsto (fun x => deriv (solitonScatteringWave k x₀ p) x / exp (↑(p * x) * I)) l
      (𝓝 ((solitonIncidentAmplitude k p)⁻¹ * (p * I - w) * (p * I))) := by
  simp only [(hasDerivAt_solitonScatteringWave k x₀ p _).deriv,
    mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have d :=
    (((h.ofReal.pow 2).sub_const ((k : ℂ) ^ 2)).const_mul (solitonIncidentAmplitude k p)⁻¹)
  have e := (h.ofReal.const_sub (p * I)).const_mul (solitonIncidentAmplitude k p)⁻¹
  simpa only [← ofReal_pow, hw, sub_self, mul_zero, zero_add] using d.add (e.mul_const (p * I))

variable {k}

/-- The KdV soliton scattering wave approaches a unit incident plane wave on the left. -/
lemma tendsto_solitonScatteringWave_div_exp_atBot (hk : 0 < k) :
    Tendsto (fun x => solitonScatteringWave k x₀ p x / exp (↑(p * x) * I)) atBot (𝓝 1) := by
  simpa only [ofReal_neg, sub_neg_eq_add, ← solitonIncidentAmplitude_eq,
    inv_mul_cancel₀ (solitonIncidentAmplitude_ne_zero p hk)]
    using tendsto_solitonScatteringWave_div_exp k x₀ p
      (tendsto_solitonSuperpotential_atBot x₀ hk)

/-- The spatial derivative of the KdV soliton scattering wave matches that of the
 incident plane wave on the left. -/
lemma tendsto_deriv_solitonScatteringWave_div_exp_atBot (hk : 0 < k) :
    Tendsto (fun x => deriv (solitonScatteringWave k x₀ p) x / exp (↑(p * x) * I)) atBot
      (𝓝 (p * I)) := by
  simpa only [ofReal_neg, sub_neg_eq_add, ← solitonIncidentAmplitude_eq,
    inv_mul_cancel₀ (solitonIncidentAmplitude_ne_zero p hk),
    one_mul] using tendsto_deriv_solitonScatteringWave_div_exp k x₀ p
      (tendsto_solitonSuperpotential_atBot x₀ hk) (neg_sq k)

/-- The KdV soliton scattering wave approaches a single transmitted plane wave on the right. -/
lemma tendsto_solitonScatteringWave_div_exp_atTop (hk : 0 < k) :
    Tendsto (fun x => solitonScatteringWave k x₀ p x / exp (↑(p * x) * I)) atTop
      (𝓝 (solitonTransmissionAmplitude k p)) := by
  rw [solitonTransmissionAmplitude_eq, div_eq_inv_mul]
  exact tendsto_solitonScatteringWave_div_exp k x₀ p (tendsto_solitonSuperpotential_atTop x₀ hk)

/-- The spatial derivative of the KdV soliton scattering wave matches that of the
 transmitted plane wave on the right. -/
lemma tendsto_deriv_solitonScatteringWave_div_exp_atTop (hk : 0 < k) :
    Tendsto (fun x => deriv (solitonScatteringWave k x₀ p) x / exp (↑(p * x) * I)) atTop
      (𝓝 (solitonTransmissionAmplitude k p * (p * I))) := by
  rw [solitonTransmissionAmplitude_eq, div_eq_inv_mul]
  exact tendsto_deriv_solitonScatteringWave_div_exp k x₀ p
    (tendsto_solitonSuperpotential_atTop x₀ hk) rfl

end ClassicalMechanics.KortewegDeVries
