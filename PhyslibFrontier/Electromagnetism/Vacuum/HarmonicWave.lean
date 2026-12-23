/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneWave
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Basic
public import Physlib.Electromagnetism.Dynamics.IsExtrema
public import Physlib.Electromagnetism.Kinematics.GaugeTransformation
/-!

# Covariant harmonic waves of the electromagnetic potential

## i. Overview

A photon of four-momentum `k` and polarization `ε` corresponds to a classical monochromatic
plane wave of the electromagnetic potential. In this module we write this wave as the real part
of a complex plane wave times the polarization:

  `A(x) = Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`.

Here `a` is a complex amplitude. It carries the size and the phase of the wave. The constant `ℏ` is
the reduced Planck constant. The plane wave `exp(-i ⟪k, x⟫ₘ / ℏ)` is `SpaceTime.planeWave ℏ k x`.
Physlib already has the wave `harmonicWaveX`. It travels along the `x` axis and is given by its
electric field. The wave here is instead labelled by a four-momentum and a polarization four-vector.
These are the data of a one-particle state. So the wave can be compared with the photon's
representation of the Poincaré group.

We show the following.

- The wave is Lorentz covariant: transforming the potential by a Lorentz transformation gives the
  wave of the transformed four-momentum and polarization.
- Each spacetime derivative multiplies the amplitude by `-i/ℏ` times a covariant component of `k`.
- Adding a multiple of `k` to the polarization is a gauge transformation of the potential. So the
  field strength only depends on the class of the polarization in
  `Lorentz.Vector.PolarizationSpace k`. These classes are the photon's physical polarizations.
- The field strength is `F^{μν} = Re(-(i/ℏ) a exp(-i ⟪k, x⟫ₘ / ℏ)) (k^μ ε^ν - k^ν ε^μ)`.
- Suppose `k` is a null vector, so the photon is massless. Suppose also that the polarization
  satisfies the Lorenz condition `⟪k, ε⟫ₘ = 0`. Then the wave solves Maxwell's equations in vacuum.

So the one-particle data of the massless helicity `± 1` representation, a null four-momentum and a
polarization class, give solutions of Maxwell's equations.

## ii. Key results

- `ElectromagneticPotential.harmonicWave` : the potential `Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`.
- `ElectromagneticPotential.lorentzGroup_smul_harmonicWave` : Lorentz covariance.
- `ElectromagneticPotential.deriv_harmonicWave` : the spacetime derivatives of the wave.
- `ElectromagneticPotential.harmonicWave_add_smul` : shifting the polarization by a multiple of
  the four-momentum is a gauge transformation.
- `ElectromagneticPotential.toFieldStrength_eval_harmonicWave` : the field strength.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_eq_of_mk_eq` : the field strength only
  depends on the class of the polarization in `Lorentz.Vector.PolarizationSpace k`.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_harmonicWave` : the divergence of the
  field strength is proportional to `⟪k, k⟫ₘ ε - ⟪k, ε⟫ₘ k`.
- `ElectromagneticPotential.isExtrema_harmonicWave` : for a null four-momentum and a polarization
  satisfying the Lorenz condition, the wave solves Maxwell's equations in vacuum.

## iii. Table of contents

- A. The harmonic wave
- B. Lorentz covariance
- C. Smoothness and derivatives
- D. Gauge shifts of the polarization
- E. The field strength
- F. Maxwell's equations in vacuum

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the gauge equivalence `ϕ ∼ ϕ + p ϵ` of massless polarizations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia, Electromagnetic wave equation, section Covariant form of the homogeneous wave
  equation, the wave equation for the four-potential in the Lorenz gauge.
  <https://en.wikipedia.org/wiki/Electromagnetic_wave_equation#Covariant_form_of_the_homogeneous_wave_equation>.
  [ref: wikipedia_electromagnetic_wave_equation]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector minkowskiMatrix TensorSpecies Tensor
open scoped Lorentz.Vector

variable {d : ℕ}

/-!

## A. The harmonic wave

-/

/-- The monochromatic plane wave of the electromagnetic potential with four-momentum `k`, complex
amplitude `a` and polarization four-vector `ε`. At the event `x` it is
`Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`. Here `ℏ` is the reduced Planck constant. The real part is taken
because the classical potential is real. The amplitude sets the size and the phase of the wave. -/
noncomputable def harmonicWave (ℏ : ℝ) (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d) :
    ElectromagneticPotential d where
  val x := (a * planeWave ℏ k x).re • ε

variable (ℏ : ℝ)

/-- The harmonic wave at the event `x` is the real part of the amplitude times the plane wave,
times the polarization. -/
lemma harmonicWave_apply (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x : SpaceTime d) :
    harmonicWave ℏ k a ε x = (a * planeWave ℏ k x).re • ε := rfl

/-!

## B. Lorentz covariance

-/

/-- Lorentz covariance of the harmonic wave. A Lorentz transformation `Λ` sends a potential `A` to
`x ↦ Λ • A (Λ⁻¹ • x)`. Applied to the harmonic wave, it gives the harmonic wave with the same
amplitude. Its four-momentum and polarization are both transformed by `Λ`. -/
lemma lorentzGroup_smul_harmonicWave (Λ : LorentzGroup d) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) : Λ • harmonicWave ℏ k a ε = harmonicWave ℏ (Λ • k) a (Λ • ε) := by
  ext1
  funext x
  rw [action_val]
  simp only
  rw [harmonicWave_apply, harmonicWave_apply, ← planeWave_lorentzGroup_smul ℏ Λ k (Λ⁻¹ • x),
    smul_inv_smul, smul_comm]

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

/-- The derivative of the harmonic wave along the coordinate `μ` is again a harmonic wave with the
same four-momentum and polarization. Its amplitude is multiplied by `-i/ℏ` times the covariant
component `minkowskiMatrix μ μ * k μ` of the four-momentum `k`. Here `ℏ` is the reduced Planck
constant. -/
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

/-- Adding `b` times the four-momentum `k` to the polarization is a gauge transformation of the
harmonic wave with amplitude `a`. At the event `x` the gauge function is
`Re(i ℏ b a exp(-i ⟪k, x⟫ₘ / ℏ))`. Its gradient is the added term. This is why a polarization
proportional to the four-momentum is a pure gauge mode. It needs a nonzero reduced Planck
constant `ℏ`. -/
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

/-- The field strength of the harmonic wave. Its `μ ν` component at the event `x` is
`Re(-(i/ℏ) a exp(-i ⟪k, x⟫ₘ / ℏ))` times `k μ * ε ν - k ν * ε μ`. Here `k` is the four-momentum,
`a` the amplitude, `ε` the polarization and `ℏ` the reduced Planck constant. -/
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

/-- Adding `b` times the four-momentum to the polarization does not change the field strength of
the harmonic wave, for any value of the reduced Planck constant `ℏ`. -/
lemma toFieldStrength_harmonicWave_add_smul (k : Lorentz.Vector d) (a : ℂ) (b : ℝ)
    (ε : Lorentz.Vector d) :
    (harmonicWave ℏ k a (ε + b • k)).toFieldStrength = (harmonicWave ℏ k a ε).toFieldStrength := by
  rw [toFieldStrength_eq_sum_basis_eval (A := harmonicWave ℏ k a (ε + b • k)),
    toFieldStrength_eq_sum_basis_eval (A := harmonicWave ℏ k a ε)]
  have h (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
      toScalar {(harmonicWave ℏ k a (ε + b • k)).toFieldStrength x | [μ] [ν]}ᵀ =
      toScalar {(harmonicWave ℏ k a ε).toFieldStrength x | [μ] [ν]}ᵀ := by
    rw [toFieldStrength_eval_harmonicWave, toFieldStrength_eval_harmonicWave]
    simp only [apply_add, apply_smul]
    ring
  simp only [h]

/-- The field strength of the harmonic wave only depends on the class of the polarization in the
space of photon polarizations of the four-momentum `k`, `Lorentz.Vector.PolarizationSpace k`. Two
polarizations `ε` and `ε'` satisfying the Lorenz condition, with the same class, give the same
field strength. -/
lemma toFieldStrength_harmonicWave_eq_of_mk_eq (k : Lorentz.Vector d) (a : ℂ)
    {ε ε' : Lorentz.Vector d} (hε : ⟪k, ε⟫ₘ = 0) (hε' : ⟪k, ε'⟫ₘ = 0)
    (h : PolarizationSpace.mk k ε' hε' = PolarizationSpace.mk k ε hε) :
    (harmonicWave ℏ k a ε').toFieldStrength = (harmonicWave ℏ k a ε).toFieldStrength := by
  obtain ⟨b, rfl⟩ := (PolarizationSpace.mk_eq_mk_iff hε hε').mp h
  exact toFieldStrength_harmonicWave_add_smul ℏ k a b ε

/-!

## F. Maxwell's equations in vacuum

-/

/-- The divergence of the field strength of the harmonic wave, the left-hand side of Maxwell's
equations. Its component `ν` at the event `x` is `Re((-(i/ℏ))² a exp(-i ⟪k, x⟫ₘ / ℏ))` times
`⟪k, k⟫ₘ ε ν - ⟪k, ε⟫ₘ k ν`. Here `k` is the four-momentum, `a` the amplitude, `ε` the
polarization and `ℏ` the reduced Planck constant. -/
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

/-- The harmonic wave of a massless photon solves Maxwell's equations in vacuum. The
four-momentum `k` is a null vector, `⟪k, k⟫ₘ = 0`, and the polarization `ε` satisfies the Lorenz
condition `⟪k, ε⟫ₘ = 0`. Then the potential extremizes the Maxwell action with zero current, in the
free space `𝓕`. This follows from `sum_deriv_toFieldStrength_eval_harmonicWave`: the divergence
of the field strength is proportional to `⟪k, k⟫ₘ ε - ⟪k, ε⟫ₘ k`. -/
lemma isExtrema_harmonicWave (𝓕 : FreeSpace) (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) (hk : ⟪k, k⟫ₘ = 0) (hε : ⟪k, ε⟫ₘ = 0) :
    IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 := by
  rw [isExtrema_iff_toFieldStrength_eval _ (contDiff_harmonicWave ℏ _ k a ε) 0 contDiff_const]
  intro x ν
  rw [sum_deriv_toFieldStrength_eval_harmonicWave, hk, hε]
  simp

end Electromagnetism.ElectromagneticPotential
