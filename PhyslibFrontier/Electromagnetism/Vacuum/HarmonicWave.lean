/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneWave
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Basic
public import PhyslibFrontier.Electromagnetism.Dynamics.IsExtrema
public import Physlib.Electromagnetism.Kinematics.GaugeTransformation
public import Physlib.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
/-!

# Harmonic waves of the electromagnetic potential

## i. Overview

A photon of four-momentum `k` and polarization `ε` corresponds to a monochromatic plane wave of the
electromagnetic potential. The potential is real, so it is the real part of a complex plane wave.
At the event `x` it is

`A(x) = Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`.

The complex amplitude `a` sets the size and the phase of the wave. Physlib's `harmonicWaveX`
travels along the `x` axis. The wave here has any four-momentum, so Lorentz transformations act on
it directly.

Adding a multiple of `k` to the polarization is a gauge transformation. The field strength
therefore depends only on the class of `ε` in `Lorentz.Vector.PolarizationSpace k`, the space of
physical polarizations.

Maxwell's equations in vacuum select massless photons. For a nonzero null four-momentum they
reduce to the Lorenz condition `⟪k, ε⟫ₘ = 0`. For a four-momentum that is not null a solution has no
electric or magnetic field.

Physlib's `harmonicWaveX` is a superposition of these waves, one for each transverse axis. Its
relativistic Doppler shift then follows from the boost of the photon four-momentum.

A circularly polarized wave has the complex polarization `ε₁ + i s ε₂`, with `s = ± 1` the sign of
its helicity. A rotation about the direction of motion only changes its phase.

## ii. Key results

- `ElectromagneticPotential.harmonicWave` : the harmonic wave with a given four-momentum, amplitude
  and polarization.
- `ElectromagneticPotential.lorentzGroup_smul_harmonicWave` : Lorentz covariance of the wave.
- `ElectromagneticPotential.harmonicWave_add_smul` : shifting the polarization by a multiple of
  the four-momentum is a gauge transformation.
- `ElectromagneticPotential.toFieldStrength_eval_harmonicWave` : the field strength.
- `ElectromagneticPotential.isExtrema_harmonicWave_iff` : when the wave solves Maxwell's equations
  in vacuum.
- `ElectromagneticPotential.isExtrema_sum_harmonicWave` : superpositions of massless waves solve
  Maxwell's equations in vacuum.
- `ElectromagneticPotential.harmonicWaveX_eq_sum_harmonicWave` : Physlib's harmonic wave along the
  `x` axis is a superposition of photon waves.
- `ElectromagneticPotential.boostAxis_smul_harmonicWaveX` : the relativistic Doppler shift.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul` :
  a little-group element changes the phase of a circularly polarized wave.
- `toFieldStrength_harmonicWave_add_harmonicWave_inducedRepresentation_ofSL2C` : a Lorentz
  transformation of a photon wave function transforms the field strength of each of its waves.

## iii. Table of contents

- A. The harmonic wave
- B. Translations and Lorentz transformations
- C. Smoothness and derivatives
- D. Gauge shifts of the polarization
- E. The field strength
- F. Maxwell's equations in vacuum
- G. Superpositions of harmonic waves
- H. Physlib's harmonic wave along the x axis
- I. Lorentz transformations of a circularly polarized wave

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the gauge equivalence `ϕ ∼ ϕ + p ϵ` of massless polarizations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia, Electromagnetic wave equation, section Covariant form of the homogeneous wave
  equation, the wave equation for the four-potential in the Lorenz gauge.
  <https://en.wikipedia.org/wiki/Electromagnetic_wave_equation#Covariant_form_of_the_homogeneous_wave_equation>.
  [ref: wikipedia_electromagnetic_wave_equation]
* Wikipedia, Relativistic Doppler effect, section Relativistic longitudinal Doppler effect, the
  frequency shift for motion along the line of sight.
  <https://en.wikipedia.org/wiki/Relativistic_Doppler_effect#Relativistic_longitudinal_Doppler_effect>.
  [ref: wikipedia_relativistic_doppler_effect]
* Wikipedia, Classical electromagnetism and special relativity, section E and B fields, the
  transformation of the transverse fields under a boost. For a light wave moving along the boost,
  with `E = c B`, it multiplies the transverse electric field by the Doppler factor.
  <https://en.wikipedia.org/wiki/Classical_electromagnetism_and_special_relativity#E_and_B_fields>.
  [ref: wikipedia_classical_electromagnetism_special_relativity]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector minkowskiMatrix TensorSpecies Tensor
open scoped Lorentz.Vector

variable {d : ℕ}

/-!

## A. The harmonic wave

-/

/-- The electromagnetic potential of a monochromatic plane wave with four-momentum `k`, complex
amplitude `a` and polarization `ε`. At the event `x` it is `Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`, with `ℏ`
the reduced Planck constant. The amplitude sets the size and the phase of the wave. -/
noncomputable def harmonicWave (ℏ : ℝ) (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d) :
    ElectromagneticPotential d where
  val x := (a * planeWave ℏ k x).re • ε

variable (ℏ : ℝ)

/-- The harmonic wave is the real part of its amplitude `a` times the plane wave, along its
polarization `ε`. -/
lemma harmonicWave_apply (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x : SpaceTime d) :
    harmonicWave ℏ k a ε x = (a * planeWave ℏ k x).re • ε := rfl

/-- Each component of the harmonic wave is the real part of a complex amplitude times the plane
wave. -/
lemma harmonicWave_apply_apply (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) :
    harmonicWave ℏ k a ε x μ = (a * ε μ * planeWave ℏ k x).re := by
  rw [harmonicWave_apply, apply_smul, mul_right_comm, Complex.re_mul_ofReal]

/-- The harmonic wave with zero amplitude is the zero potential. -/
lemma harmonicWave_zero (k : Lorentz.Vector d) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k 0 ε = 0 := by
  ext x μ
  simp [harmonicWave_apply]

/-- The harmonic wave is additive in its complex amplitude. -/
lemma harmonicWave_add (k : Lorentz.Vector d) (a b : ℂ) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k (a + b) ε = harmonicWave ℏ k a ε + harmonicWave ℏ k b ε := by
  ext x μ
  simp [harmonicWave_apply, add_mul, add_smul]

/-- Multiplying the amplitude of the harmonic wave by a real number `r` multiplies the potential by
`r`. -/
lemma harmonicWave_ofReal_mul (k : Lorentz.Vector d) (r : ℝ) (a : ℂ) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k (r * a) ε = r • harmonicWave ℏ k a ε := by
  ext x μ
  simp [harmonicWave_apply, mul_assoc, smul_smul]

/-!

## B. Translations and Lorentz transformations

-/

/-- Translating the harmonic wave by a spacetime vector `y` multiplies its amplitude by the phase
`exp(i ⟪k, y⟫ₘ / ℏ)`, with `k` the four-momentum and `ℏ` the reduced Planck constant. -/
lemma harmonicWave_apply_sub (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x y : SpaceTime d) :
    harmonicWave ℏ k a ε (x - y) = harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε x := by
  rw [harmonicWave_apply, harmonicWave_apply, planeWave_sub]
  congr 2
  ring

/-- A Lorentz transformation `Λ` of the harmonic wave gives the harmonic wave with the same
amplitude and the transformed four-momentum and polarization. -/
lemma lorentzGroup_smul_harmonicWave (Λ : LorentzGroup d) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) : Λ • harmonicWave ℏ k a ε = harmonicWave ℏ (Λ • k) a (Λ • ε) := by
  ext1
  funext x
  rw [action_val]
  simp only
  rw [harmonicWave_apply, harmonicWave_apply, ← planeWave_lorentzGroup_smul ℏ Λ k (Λ⁻¹ • x),
    smul_inv_smul, smul_comm]

/-- A Lorentz transformation `Λ` of two superposed harmonic waves with the same four-momentum, such
as a circularly polarized wave, transforms their four-momentum and polarizations. -/
lemma lorentzGroup_smul_harmonicWave_add_harmonicWave (Λ : LorentzGroup d) (k : Lorentz.Vector d)
    (a b : ℂ) (ε₁ ε₂ : Lorentz.Vector d) :
    Λ • (harmonicWave ℏ k a ε₁ + harmonicWave ℏ k b ε₂) =
      harmonicWave ℏ (Λ • k) a (Λ • ε₁) + harmonicWave ℏ (Λ • k) b (Λ • ε₂) := by
  rw [_root_.smul_add, lorentzGroup_smul_harmonicWave, lorentzGroup_smul_harmonicWave]

/-!

## C. Smoothness and derivatives

-/

/-- The harmonic wave is a smooth potential. -/
lemma contDiff_harmonicWave (n : WithTop ℕ∞) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) : ContDiff ℝ n (harmonicWave ℏ k a ε) := by
  have h : ⇑(harmonicWave ℏ k a ε) = fun x => (Complex.reCLM (a * planeWave ℏ k x)) • ε := by
    funext x
    simp [harmonicWave_apply]
  rw [h]
  have := (contDiff_planeWave ℏ k).of_le (le_top (a := n))
  fun_prop

/-- The harmonic wave is a differentiable potential. -/
lemma differentiable_harmonicWave (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d) :
    Differentiable ℝ (harmonicWave ℏ k a ε) :=
  (contDiff_harmonicWave ℏ 1 k a ε).differentiable one_ne_zero

/-- The superposition of two harmonic waves with the same four-momentum, such as a circularly
polarized wave, is a differentiable potential. -/
lemma differentiable_harmonicWave_add_harmonicWave (k : Lorentz.Vector d) (a b : ℂ)
    (ε₁ ε₂ : Lorentz.Vector d) :
    Differentiable ℝ (harmonicWave ℏ k a ε₁ + harmonicWave ℏ k b ε₂) :=
  (differentiable_harmonicWave ℏ k a ε₁).add (differentiable_harmonicWave ℏ k b ε₂)

/-- Differentiating the harmonic wave along the coordinate `μ` multiplies its amplitude by `-i/ℏ`
times the covariant component `minkowskiMatrix μ μ * k μ` of its four-momentum, with `ℏ` the reduced
Planck constant. -/
lemma deriv_harmonicWave (μ : Fin 1 ⊕ Fin d) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) :
    ∂_ μ (harmonicWave ℏ k a ε) =
      harmonicWave ℏ k (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * k μ : ℝ) * a) ε := by
  have h : ⇑(harmonicWave ℏ k a ε) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ε) ∘ fun x => (a * planeWave ℏ k x).re := by
    funext x
    simp [harmonicWave_apply]
  rw [h, SpaceTime.deriv_clm_comp, deriv_re_mul_planeWave]
  · funext x
    simp [harmonicWave_apply, mul_assoc]
  · exact Complex.reCLM.differentiable.comp ((differentiable_planeWave ℏ k).const_mul a)

/-!

## D. Gauge shifts of the polarization

-/

/-- Adding a multiple `b • k` of the four-momentum to the polarization of the harmonic wave is a
gauge transformation. -/
lemma harmonicWave_add_smul (hℏ : ℏ ≠ 0) (k : Lorentz.Vector d) (a : ℂ) (b : ℝ)
    (ε : Lorentz.Vector d) :
    harmonicWave ℏ k a (ε + b • k) = gaugeTransform
      (fun x => (Complex.I * ℏ * b * a * planeWave ℏ k x).re) (harmonicWave ℏ k a ε) := by
  ext x μ
  have e : (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * k μ : ℝ) * (Complex.I * ℏ * b * a) *
      planeWave ℏ k x) = ((minkowskiMatrix μ μ * k μ * b : ℝ) : ℂ) * (a * planeWave ℏ k x) := by
    have : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    push_cast
    field_simp
    linear_combination (-(minkowskiMatrix μ μ : ℂ) * k μ * b * a * planeWave ℏ k x) *
      Complex.I_sq
  rw [gaugeTransform_apply, apply_add, ofGradient_apply, deriv_re_mul_planeWave]
  simp only [e, Complex.re_ofReal_mul, harmonicWave_apply, apply_smul, apply_add]
  linear_combination (-(a * planeWave ℏ k x).re * k μ * b) * η_apply_mul_η_apply_diag μ

/-!

## E. The field strength

-/

/-- The component `μ ν` of the field strength of the harmonic wave at the event `x` is
`Re(-(i/ℏ) a exp(-i ⟪k, x⟫ₘ / ℏ)) (k μ * ε ν - k ν * ε μ)`, with `k` the four-momentum, `a` the
amplitude, `ε` the polarization and `ℏ` the reduced Planck constant. -/
lemma toFieldStrength_eval_harmonicWave (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    toScalar {(harmonicWave ℏ k a ε).toFieldStrength x | [μ] [ν]}ᵀ =
      (-(Complex.I / ℏ) * a * planeWave ℏ k x).re * (k μ * ε ν - k ν * ε μ) := by
  rw [toFieldStrength_eval_apply_eq_single, deriv_harmonicWave, deriv_harmonicWave,
    harmonicWave_apply, harmonicWave_apply]
  have e (r : ℝ) : (-(Complex.I / ℏ) * (r : ℂ) * a * planeWave ℏ k x).re =
      r * (-(Complex.I / ℏ) * a * planeWave ℏ k x).re := by
    rw [← Complex.re_ofReal_mul]
    ring_nf
  simp only [apply_smul, e]
  linear_combination ((-(Complex.I / ℏ) * a * planeWave ℏ k x).re * k μ * ε ν) *
    η_apply_mul_η_apply_diag μ - ((-(Complex.I / ℏ) * a * planeWave ℏ k x).re * k ν * ε μ) *
    η_apply_mul_η_apply_diag ν

/-- Adding a multiple `b • k` of the four-momentum to the polarization does not change the field
strength of the harmonic wave. -/
lemma toFieldStrength_harmonicWave_add_smul (k : Lorentz.Vector d) (a : ℂ) (b : ℝ)
    (ε : Lorentz.Vector d) :
    (harmonicWave ℏ k a (ε + b • k)).toFieldStrength = (harmonicWave ℏ k a ε).toFieldStrength := by
  funext x
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_harmonicWave, toFieldStrength_eval_harmonicWave]
  simp only [apply_add, apply_smul]
  ring

/-- Two polarizations in the same class of the space `Lorentz.Vector.PolarizationSpace k` of
physical polarizations of a photon with four-momentum `k` give harmonic waves with the same field
strength. -/
lemma toFieldStrength_harmonicWave_eq_of_mk_eq (k : Lorentz.Vector d) (a : ℂ)
    {ε ε' : Lorentz.Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0)
    (h : PolarizationSpace.mk k ε' hε' = PolarizationSpace.mk k ε hε) :
    (harmonicWave ℏ k a ε').toFieldStrength = (harmonicWave ℏ k a ε).toFieldStrength := by
  obtain ⟨b, rfl⟩ := (PolarizationSpace.mk_eq_mk_iff hε hε').mp h
  exact toFieldStrength_harmonicWave_add_smul ℏ k a b ε

/-- Translating the field strength of the harmonic wave by a spacetime vector `y` multiplies the
amplitude by the phase `exp(i ⟪k, y⟫ₘ / ℏ)`, with `k` the four-momentum and `ℏ` the reduced Planck
constant. -/
lemma toFieldStrength_harmonicWave_apply_sub (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) (x y : SpaceTime d) :
    (harmonicWave ℏ k a ε).toFieldStrength (x - y) =
      (harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε).toFieldStrength x := by
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_harmonicWave, toFieldStrength_eval_harmonicWave, planeWave_sub]
  congr 2
  ring

/-!

## F. Maxwell's equations in vacuum

-/

/-- Each component `ν` of the divergence of the field strength of the harmonic wave is proportional
to `⟪k, k⟫ₘ * ε ν - ⟪k, ε⟫ₘ * k ν`, with `k` the four-momentum and `ε` the polarization. -/
lemma sum_deriv_toFieldStrength_eval_harmonicWave (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, ∂_ μ (fun x => toScalar {(harmonicWave ℏ k a ε).toFieldStrength x | [μ] [ν]}ᵀ) x =
      ((-(Complex.I / ℏ)) ^ 2 * a * planeWave ℏ k x).re *
        (⟪k, k⟫ₘ * ε ν - ⟪k, ε⟫ₘ * k ν) := by
  simp only [toFieldStrength_eval_harmonicWave]
  set w : ℂ := -(Complex.I / ℏ) * a
  have h (μ : Fin 1 ⊕ Fin d) : ∂_ μ (fun x => (w * planeWave ℏ k x).re *
      (k μ * ε ν - k ν * ε μ)) x = minkowskiMatrix μ μ * k μ * (k μ * ε ν - k ν * ε μ) *
      (-(Complex.I / ℏ) * w * planeWave ℏ k x).re := by
    have hf : (fun x => (w * planeWave ℏ k x).re * (k μ * ε ν - k ν * ε μ)) =
        fun x => ((w * ((k μ * ε ν - k ν * ε μ : ℝ) : ℂ)) * planeWave ℏ k x).re := by
      funext x
      rw [← Complex.re_mul_ofReal]
      ring_nf
    rw [hf, deriv_re_mul_planeWave, ← Complex.re_ofReal_mul]
    push_cast
    ring_nf
  have hs : ∑ μ, minkowskiMatrix μ μ * k μ * (k μ * ε ν - k ν * ε μ) =
      ⟪k, k⟫ₘ * ε ν - ⟪k, ε⟫ₘ * k ν := by
    rw [minkowskiProduct_toCoord_minkowskiMatrix, minkowskiProduct_toCoord_minkowskiMatrix,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  simp only [h, ← Finset.sum_mul, hs, w]
  ring_nf

/-- The harmonic wave of a massless photon, with null four-momentum `k`, solves Maxwell's equations
in vacuum if its polarization `ε` satisfies the Lorenz condition `⟪k, ε⟫ₘ = 0`. -/
lemma isExtrema_harmonicWave (𝓕 : FreeSpace) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) (hk : ⟪k, k⟫ₘ = 0) (hε : ⟪k, ε⟫ₘ = 0) :
    IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 := by
  rw [isExtrema_iff_toFieldStrength_eval _ (contDiff_harmonicWave ℏ _ k a ε) 0 contDiff_const]
  intro x ν
  rw [sum_deriv_toFieldStrength_eval_harmonicWave, hk, hε]
  simp

/-- A harmonic wave with nonzero amplitude, four-momentum `k` and polarization `ε` solves Maxwell's
equations in vacuum exactly when `⟪k, k⟫ₘ • ε = ⟪k, ε⟫ₘ • k`. -/
lemma isExtrema_harmonicWave_iff (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0) (k : Lorentz.Vector d) {a : ℂ}
    (ha : a ≠ 0) (ε : Lorentz.Vector d) :
    IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 ↔ ⟪k, k⟫ₘ • ε = ⟪k, ε⟫ₘ • k := by
  rw [isExtrema_iff_toFieldStrength_eval _ (contDiff_harmonicWave ℏ _ k a ε) 0 contDiff_const]
  simp only [sum_deriv_toFieldStrength_eval_harmonicWave]
  refine ⟨fun h => ?_, fun h x ν => ?_⟩
  · by_cases hk : k = 0
    · simp [hk]
    ext ν
    rw [apply_smul, apply_smul]
    by_contra hν
    have hc : (-(Complex.I / ℏ)) ^ 2 * a ≠ 0 := by
      have : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
      simp [ha, this]
    refine hc ((forall_re_mul_planeWave_eq_zero_iff ℏ hℏ hk _).mp fun x => ?_)
    exact (mul_eq_zero.mp ((h x ν).trans (by simp))).resolve_right (sub_ne_zero.mpr hν)
  · have hν := congrArg (fun v => v ν) h
    simp only [apply_smul] at hν
    simp [hν]

/-- A harmonic wave with nonzero amplitude and a nonzero null four-momentum `k`, that of a massless
photon, solves Maxwell's equations in vacuum exactly when its polarization `ε` satisfies the Lorenz
condition `⟪k, ε⟫ₘ = 0`. -/
lemma isExtrema_harmonicWave_iff_of_minkowskiProduct_self_eq_zero (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (hk0 : k ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (ε : Lorentz.Vector d) : IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 ↔ ⟪k, ε⟫ₘ = 0 := by
  rw [isExtrema_harmonicWave_iff ℏ 𝓕 hℏ k ha ε, hk, zero_smul, eq_comm, smul_eq_zero]
  exact or_iff_left hk0

/-- A harmonic wave with nonzero amplitude and a four-momentum `k` that is not null solves Maxwell's
equations in vacuum exactly when its polarization `ε` is the multiple `(⟪k, ε⟫ₘ / ⟪k, k⟫ₘ) • k` of
the four-momentum. -/
lemma isExtrema_harmonicWave_iff_of_minkowskiProduct_self_ne_zero (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ ≠ 0) {a : ℂ} (ha : a ≠ 0) (ε : Lorentz.Vector d) :
    IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 ↔ ε = (⟪k, ε⟫ₘ / ⟪k, k⟫ₘ) • k := by
  rw [isExtrema_harmonicWave_iff ℏ 𝓕 hℏ k ha ε, div_eq_inv_mul, mul_smul,
    eq_inv_smul_iff₀ hk]

/-- A harmonic wave whose four-momentum is not null has no electric or magnetic field if it solves
Maxwell's equations in vacuum. -/
lemma toFieldStrength_harmonicWave_eq_zero_of_isExtrema (𝓕 : FreeSpace)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ ≠ 0) (a : ℂ) (ε : Lorentz.Vector d)
    (h : IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0) :
    (harmonicWave ℏ k a ε).toFieldStrength = 0 := by
  funext x
  refine toFieldStrength_apply_eq_zero_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_harmonicWave]
  by_cases hℏa : ℏ = 0 ∨ a = 0
  · rcases hℏa with hℏ | ha <;> simp [*]
  push Not at hℏa
  rw [(isExtrema_harmonicWave_iff_of_minkowskiProduct_self_ne_zero ℏ 𝓕 hℏa.1 hk hℏa.2 ε).mp h]
  simp only [apply_smul]
  ring

/-!

## G. Superpositions of harmonic waves

-/

/-- A finite superposition of harmonic waves is a smooth potential. -/
lemma contDiff_sum_harmonicWave (n : WithTop ℕ∞) {ι : Type*} (s : Finset ι)
    (k : ι → Lorentz.Vector d) (a : ι → ℂ) (ε : ι → Lorentz.Vector d) :
    ContDiff ℝ n (∑ i ∈ s, harmonicWave ℏ (k i) (a i) (ε i) : ElectromagneticPotential d) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact contDiff_const
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (contDiff_harmonicWave ℏ n (k i) (a i) (ε i)).add ih

/-- A finite superposition of harmonic waves of massless photons, each satisfying the Lorenz
condition, solves Maxwell's equations in vacuum. -/
lemma isExtrema_sum_harmonicWave (𝓕 : FreeSpace) {ι : Type*} (s : Finset ι)
    (k : ι → Lorentz.Vector d) (a : ι → ℂ) (ε : ι → Lorentz.Vector d)
    (hk : ∀ i ∈ s, ⟪k i, k i⟫ₘ = 0) (hε : ∀ i ∈ s, ⟪k i, ε i⟫ₘ = 0) :
    IsExtrema 𝓕 (∑ i ∈ s, harmonicWave ℏ (k i) (a i) (ε i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [harmonicWave_zero] using
      isExtrema_harmonicWave ℏ 𝓕 (0 : Lorentz.Vector d) 0 0 (by simp) (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := (isExtrema_harmonicWave ℏ 𝓕 (k i) (a i) (ε i) (hk i (Finset.mem_insert_self i s))
      (hε i (Finset.mem_insert_self i s))).add
      (B := ∑ j ∈ s, harmonicWave ℏ (k j) (a j) (ε j)) (J := 0) (K := 0)
      (contDiff_harmonicWave ℏ _ _ _ _)
      (contDiff_sum_harmonicWave ℏ _ s k a ε) contDiff_const contDiff_const
      (ih (fun j hj => hk j (Finset.mem_insert_of_mem hj))
        (fun j hj => hε j (Finset.mem_insert_of_mem hj)))
    rwa [add_zero] at h

/-!

## H. Physlib's harmonic wave along the x axis

-/

/-- Each transverse component `j` of Physlib's harmonic wave along the `x` axis is
`-E₀ j / (c κ) sin(κ (c t - x.space 0) + φ j)` at the event `x`, with `κ` the wave number, `E₀` the
electric field amplitudes, `φ` the phases, `c` the speed of light and `t` the time of the event. -/
lemma harmonicWaveX_inr_succ (𝓕 : FreeSpace) (κ : ℝ) (E₀ φ : Fin d → ℝ) (x : SpaceTime d.succ)
    (j : Fin d) :
    harmonicWaveX 𝓕 κ E₀ φ x (Sum.inr j.succ) = -E₀ j / (𝓕.c * κ) *
      Real.sin (κ * (𝓕.c * (x.time 𝓕.c).val - x.space 0) + φ j) := by
  simp [harmonicWaveX, Fin.succ]

/-- Physlib's harmonic wave along the `x` axis, with wave number `κ`, is a superposition of one
photon harmonic wave of energy `ℏ c κ` for each transverse axis, with `c` the speed of light. -/
lemma harmonicWaveX_eq_sum_harmonicWave (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0) (κ : ℝ)
    (E₀ φ : Fin d → ℝ) :
    harmonicWaveX 𝓕 κ E₀ φ = ∑ i, harmonicWave ℏ (masslessMomentum 𝓕.c (ℏ * 𝓕.c * κ) 0)
      (-(Complex.I * (E₀ i / (𝓕.c * κ) : ℝ)) * Complex.exp (-(φ i : ℂ) * Complex.I))
      (basis (Sum.inr i.succ)) := by
  ext x μ
  rw [sum_apply, apply_sum]
  simp only [harmonicWave_apply, apply_smul, basis_apply, mul_ite, mul_one, mul_zero]
  rcases μ with μ | j
  · simp [Fin.fin_one_eq_zero μ]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp
  rw [harmonicWaveX_inr_succ, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (by simp), ite_eq_left rfl, planeWave_def, minkowskiProduct_masslessMomentum, mul_assoc,
    ← Complex.exp_add]
  have e : ℏ * 𝓕.c * κ / 𝓕.c * (x (Sum.inl 0) - x (Sum.inr 0)) / ℏ =
      κ * (𝓕.c * (x.time 𝓕.c).val - x.space 0) := by
    rw [time_val_toCoord_symm, space_toCoord_symm]
    field_simp [𝓕.c.val_ne_zero]
  rw [e, ← add_mul, ← neg_add, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    add_comm (φ j)]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The relativistic Doppler shift of Physlib's harmonic wave. A boost along its direction of
motion, of rapidity `2 log t` for `t > 0`, divides its wave number `κ` and its electric field
amplitudes `E₀` by `t ^ 2`. -/
lemma boostAxis_smul_harmonicWaveX (𝓕 : FreeSpace) (κ : ℝ) (E₀ φ : Fin 2 → ℝ) (t : ℝ)
    (ht : t ≠ 0) :
    LorentzGroup.boostAxis 0 t ht • harmonicWaveX 𝓕 κ E₀ φ =
      harmonicWaveX 𝓕 (κ / t ^ 2) (fun i => E₀ i / t ^ 2) φ := by
  rw [harmonicWaveX_eq_sum_harmonicWave 1 𝓕 one_ne_zero, harmonicWaveX_eq_sum_harmonicWave 1 𝓕
    one_ne_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lorentzGroup_smul_harmonicWave, boostAxis_smul_masslessMomentum,
    LorentzGroup.boostAxis_smul_basis_inr_of_ne (Fin.succ_ne_zero i)]
  congr 2
  · ring
  · by_cases hκ : κ = 0
    · simp [hκ]
    field_simp

/-!

## I. Lorentz transformations of a circularly polarized wave

-/

/-- Rotating the polarizations `ε₁` and `ε₂` of a circularly polarized wave in their plane by the
angle of `w ^ 2`, for a unit complex number `w`, multiplies its amplitude `a` by the phase
`w ^ (-2 s)`, with `s = ± 1` the helicity sign. -/
lemma harmonicWave_add_harmonicWave_eq_zpow_mul (k : Lorentz.Vector d) (a : ℂ) (s : ℤˣ)
    (w : Circle) (ε₁ ε₂ : Lorentz.Vector d) :
    harmonicWave ℏ k a (((w : ℂ) ^ 2).re • ε₁ + ((w : ℂ) ^ 2).im • ε₂) +
        harmonicWave ℏ k ((s : ℤ) * Complex.I * a)
          ((-((w : ℂ) ^ 2).im) • ε₁ + ((w : ℂ) ^ 2).re • ε₂) =
      harmonicWave ℏ k ((w : ℂ) ^ (-2 * (s : ℤ)) * a) ε₁ +
        harmonicWave ℏ k ((s : ℤ) * Complex.I * ((w : ℂ) ^ (-2 * (s : ℤ)) * a)) ε₂ := by
  have hw : ((w : ℂ) ^ 2)⁻¹ = starRingEnd ℂ ((w : ℂ) ^ 2) := by
    rw [← Circle.coe_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [Units.val_one, mul_one, zpow_neg, zpow_ofNat, hw]
    generalize (w : ℂ) ^ 2 = u
    ext x μ
    simp [harmonicWave_apply, add_apply, Complex.mul_re, Complex.mul_im]
    ring
  · rw [Units.val_neg, Units.val_one, mul_neg_one, neg_neg, zpow_ofNat]
    generalize (w : ℂ) ^ 2 = u
    ext x μ
    simp [harmonicWave_apply, add_apply, Complex.mul_re, Complex.mul_im]
    ring

open LorentzGroup Lorentz.SL2C in
/-- Acting with a little-group element `A` on the polarizations of a circularly polarized photon
wave gives the field strength of the same wave with its amplitude `a` multiplied by the power `-2 s`
of the helicity phase of `A`, with `s = ± 1` the helicity sign. The Lorentz transformation `Λ`
carries the reference momentum, that of a photon of energy `E` along the z axis, to the momentum `p`
of the wave. -/
lemma toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul {c : SpeedOfLight} {E : ℝ}
    (hE : E ≠ 0) (Λ : LorentzGroup 3)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {p : Lorentz.Vector 3}
    (hp : Λ • masslessMomentum c E (2 : Fin 3) = p) (a : ℂ) (s : ℤˣ) :
    (harmonicWave ℏ p a (Λ • toLorentzGroup A.1 • Lorentz.Vector.basis (Sum.inr 0)) +
        harmonicWave ℏ p ((s : ℤ) * Complex.I * a)
          (Λ • toLorentzGroup A.1 • Lorentz.Vector.basis (Sum.inr 1))).toFieldStrength =
      (harmonicWave ℏ p ((helicityPhase c hE A : ℂ) ^ (-2 * (s : ℤ)) * a)
          (Λ • Lorentz.Vector.basis (Sum.inr 0)) +
        harmonicWave ℏ p
          ((s : ℤ) * Complex.I * ((helicityPhase c hE A : ℂ) ^ (-2 * (s : ℤ)) * a))
          (Λ • Lorentz.Vector.basis (Sum.inr 1))).toFieldStrength := by
  obtain ⟨b₀, hb₀⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq hE Λ A
  obtain ⟨b₁, hb₁⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_one_eq hE Λ A
  rw [hb₀, hb₁, hp, ← harmonicWave_add_harmonicWave_eq_zpow_mul]
  funext x
  rw [toFieldStrength_add _ _ x (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _),
    toFieldStrength_add _ _ x (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _),
    toFieldStrength_harmonicWave_add_smul, toFieldStrength_harmonicWave_add_smul]

open LorentzGroup Lorentz.SL2C MatrixGroups in
/-- The Lorentz transformation of the `SL(2, ℂ)` matrix `A` carries the circularly polarized wave of
the momentum `k` to the wave of the transformed momentum, up to a gauge mode with no field strength.
The photon wave function `ψ` transforms with the helicity representation of label `-2 s`, where
`s = ± 1` is the helicity sign. -/
lemma toFieldStrength_harmonicWave_add_harmonicWave_inducedRepresentation_ofSL2C
    {c : SpeedOfLight} {E : ℝ} (hE : E ≠ 0)
    (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) (A : SL(2, ℂ))
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    let ψ' := ISL2C.inducedRepresentation ℏ L (helicityRepresentation c hE (-2 * (s : ℤ)))
      (ISL2C.ofSL2C A) ψ
    let k' := toRestrictedLorentzGroup A • k
    (harmonicWave ℏ (k' : Lorentz.Vector 3) (ψ' k')
          (toLorentzGroup (L k') • Lorentz.Vector.basis (Sum.inr 0)) +
        harmonicWave ℏ (k' : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ' k')
          (toLorentzGroup (L k') • Lorentz.Vector.basis (Sum.inr 1))).toFieldStrength =
      (toLorentzGroup A • (harmonicWave ℏ (k : Lorentz.Vector 3) (ψ k)
          (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr 0)) +
        harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ k)
          (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr 1)))).toFieldStrength := by
  intro ψ' k'
  have hk' : (k' : Lorentz.Vector 3) = toLorentzGroup A • (k : Lorentz.Vector 3) := by
    rw [MulAction.orbit.coe_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup]
  have hk : toRestrictedLorentzGroup A⁻¹ • k' = k := by rw [map_inv, inv_smul_smul]
  have hkv : toRestrictedLorentzGroup A⁻¹ • (k' : Lorentz.Vector 3) = k := congrArg Subtype.val hk
  have hL (v : Lorentz.Vector 3) := ISL2C.toLorentzGroup_lorentz_smul_toLorentzGroup_smul L
    (ISL2C.ofSL2C A) k v
  rw [ISL2C.momentumAction_smul, ISL2C.lorentz_ofSL2C, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, ← hk'] at hL
  rw [lorentzGroup_smul_harmonicWave_add_harmonicWave, hL, hL, ← hk',
    toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul ℏ hE _
      ⟨_, L.wignerElement_mem_comap_stabilizer (ISL2C.ofSL2C A) k.2⟩
      (L.toLorentzGroup_smul_eq k'.2)]
  simp only [ψ', ISL2C.inducedRepresentation_ofSL2C_apply, hk, hkv, helicityRepresentation_apply]

end Electromagnetism.ElectromagneticPotential
