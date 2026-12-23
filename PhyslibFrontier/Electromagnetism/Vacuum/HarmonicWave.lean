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
public import PhyslibFrontier.Electromagnetism.Kinematics.EMPotential
public import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.AxialRotation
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

- Each component `A(x) μ` is the real part of the complex amplitude `a ε μ` times the plane wave.
- The wave is additive in the amplitude, and a real factor of the amplitude scales the wave.
- Translating the wave, or its field strength, by a spacetime vector `y` multiplies the amplitude
  `a` by the phase `exp(i ⟪k, y⟫ₘ / ℏ)`.
- The wave is Lorentz covariant: transforming the potential by a Lorentz transformation gives the
  wave of the transformed four-momentum and polarization.
- Each spacetime derivative multiplies the amplitude by `-i/ℏ` times a covariant component of `k`.
- Adding a multiple of `k` to the polarization is a gauge transformation of the potential. So the
  field strength only depends on the class of the polarization in
  `Lorentz.Vector.PolarizationSpace k`. These classes are the photon's physical polarizations.
- The field strength is `F^{μν} = Re(-(i/ℏ) a exp(-i ⟪k, x⟫ₘ / ℏ)) (k^μ ε^ν - k^ν ε^μ)`.
- Suppose `k` is a null vector, so the photon is massless. Suppose also that the polarization
  satisfies the Lorenz condition `⟪k, ε⟫ₘ = 0`. Then the wave solves Maxwell's equations in vacuum.
- Conversely, a wave with nonzero amplitude solves Maxwell's equations in vacuum exactly when
  `⟪k, k⟫ₘ ε = ⟪k, ε⟫ₘ k`. For a nonzero null `k` this is the Lorenz condition. For `⟪k, k⟫ₘ ≠ 0`
  the polarization must be a multiple of `k`. Then the field strength vanishes, so the wave is a
  pure gauge mode. So only massless four-momenta give waves with electric and magnetic fields.
- Finite sums of such massless waves, with different four-momenta, also solve Maxwell's equations.
- Physlib's `harmonicWaveX` is such a sum. Let `κ` be its wave number, and `c` the speed of light
  in the free space. Each transverse axis gives one wave with the photon four-momentum of energy
  `ℏ c κ`, moving along the `x` axis. Its polarization is the basis vector of that axis.
- This makes the relativistic Doppler shift of `harmonicWaveX` a consequence of the Doppler shift
  of the photon four-momentum. A boost along the `x` axis divides the wave number and the electric
  field amplitudes by the same factor.
- A circularly polarized wave is the real potential of a complex polarization `ε₁ + i s ε₂`, with
  `s = ± 1`. Rotating the polarizations `ε₁` and `ε₂` in their plane by an angle only multiplies
  its amplitude by a phase. This is how a rotation about the direction of motion acts on a photon
  of definite helicity.
- So a little-group element of the photon momentum acts on the field strength of a circularly
  polarized wave by multiplying the amplitude by a power of its helicity phase. This holds also
  after the wave is carried to another momentum by a Lorentz transformation. The helicity phase
  (`Lorentz.Vector.helicityPhase`) of a little-group element is the unit complex number `w` such
  that the element is a null rotation times the axial rotation of `w`. The axial rotation turns
  the plane transverse to the direction of motion by the angle of `w ^ 2`.

So the one-particle data of the massless helicity `± 1` representation, a null four-momentum and a
polarization class, give solutions of Maxwell's equations.

## ii. Key results

- `ElectromagneticPotential.harmonicWave` : the potential `Re(a exp(-i ⟪k, x⟫ₘ / ℏ)) ε`.
- `ElectromagneticPotential.harmonicWave_apply_apply` : each component of the wave is the real
  part of a complex amplitude times the plane wave.
- `ElectromagneticPotential.harmonicWave_apply_sub` : translating the wave multiplies its
  amplitude by a phase.
- `ElectromagneticPotential.lorentzGroup_smul_harmonicWave` : Lorentz covariance.
- `ElectromagneticPotential.deriv_harmonicWave` : the spacetime derivatives of the wave.
- `ElectromagneticPotential.harmonicWave_add_smul` : shifting the polarization by a multiple of
  the four-momentum is a gauge transformation.
- `ElectromagneticPotential.toFieldStrength_eval_harmonicWave` : the field strength.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_eq_of_mk_eq` : the field strength only
  depends on the class of the polarization in `Lorentz.Vector.PolarizationSpace k`.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_apply_sub` : translating the field
  strength multiplies the amplitude by a phase.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_harmonicWave` : the divergence of the
  field strength is proportional to `⟪k, k⟫ₘ ε - ⟪k, ε⟫ₘ k`.
- `ElectromagneticPotential.isExtrema_harmonicWave` : for a null four-momentum and a polarization
  satisfying the Lorenz condition, the wave solves Maxwell's equations in vacuum.
- `ElectromagneticPotential.isExtrema_harmonicWave_iff` : the wave solves Maxwell's equations in
  vacuum exactly when `⟪k, k⟫ₘ ε = ⟪k, ε⟫ₘ k`.
- `ElectromagneticPotential.isExtrema_harmonicWave_iff_of_minkowskiProduct_self_eq_zero` : for a
  nonzero null four-momentum, Maxwell's equations are the Lorenz condition.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_eq_zero_of_isExtrema` : a
  solution with a non-null four-momentum has zero field strength.
- `ElectromagneticPotential.isExtrema_sum_harmonicWave` : finite superpositions of massless waves
  solve Maxwell's equations in vacuum.
- `ElectromagneticPotential.harmonicWaveX_eq_sum_harmonicWave` : Physlib's harmonic wave along the
  `x` axis is a sum of photon harmonic waves.
- `ElectromagneticPotential.boostAxis_smul_harmonicWaveX` : the relativistic Doppler shift of
  Physlib's harmonic wave under a boost along its direction of motion.
- `ElectromagneticPotential.harmonicWave_add_harmonicWave_eq_zpow_mul` : rotating the
  polarizations of a circularly polarized wave in their plane multiplies its amplitude by a phase.
- `ElectromagneticPotential.toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul` :
  a little-group element multiplies the amplitude of a circularly polarized photon wave by a power
  of its helicity phase, as far as the field strength is concerned.

## iii. Table of contents

- A. The harmonic wave
- B. Translations and Lorentz transformations
- C. Smoothness and derivatives
- D. Gauge shifts of the polarization
- E. The field strength
- F. Maxwell's equations in vacuum
- G. Superpositions of harmonic waves
- H. Physlib's harmonic wave along the x axis
- I. Rotating the polarizations of a circularly polarized wave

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

/-- The component `μ` of the harmonic wave at the event `x` is the real part of the complex
amplitude `a * ε μ` times the plane wave. The polarization `ε` is real, so its component can be
moved inside the real part. -/
lemma harmonicWave_apply_apply (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) :
    harmonicWave ℏ k a ε x μ = (a * ε μ * planeWave ℏ k x).re := by
  rw [harmonicWave_apply, apply_smul, mul_right_comm, Complex.re_mul_ofReal]

/-- The harmonic wave with zero amplitude is the zero potential. -/
lemma harmonicWave_zero (k : Lorentz.Vector d) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k 0 ε = 0 := by
  ext x μ
  simp [harmonicWave_apply]

/-- The harmonic wave with the sum `a + b` of two complex amplitudes is the sum of the two waves,
with the same four-momentum `k` and polarization `ε`. -/
lemma harmonicWave_add (k : Lorentz.Vector d) (a b : ℂ) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k (a + b) ε = harmonicWave ℏ k a ε + harmonicWave ℏ k b ε := by
  ext x μ
  simp [harmonicWave_apply, add_mul, add_smul]

/-- Multiplying the complex amplitude `a` by a real number `r` multiplies the harmonic wave by
`r`. A complex factor would also shift the phase of the wave, so only real factors scale it. -/
lemma harmonicWave_ofReal_mul (k : Lorentz.Vector d) (r : ℝ) (a : ℂ) (ε : Lorentz.Vector d) :
    harmonicWave ℏ k (r * a) ε = r • harmonicWave ℏ k a ε := by
  ext x μ
  simp [harmonicWave_apply, mul_assoc, smul_smul]

/-!

## B. Translations and Lorentz transformations

-/

/-- Translating the harmonic wave by the spacetime vector `y` multiplies its amplitude by a phase.
The wave at the event `x - y` is the wave at `x` with the amplitude `a` replaced by
`(planeWave ℏ k y)⁻¹ * a`, that is `exp(i ⟪k, y⟫ₘ / ℏ) a`. Here `k` is the four-momentum. `ℏ` is
the reduced Planck constant. -/
lemma harmonicWave_apply_sub (k : Lorentz.Vector d) (a : ℂ) (ε : Lorentz.Vector d)
    (x y : SpaceTime d) :
    harmonicWave ℏ k a ε (x - y) = harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε x := by
  rw [harmonicWave_apply, harmonicWave_apply, planeWave_sub]
  congr 2
  ring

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

/-- Lorentz covariance of the sum of two harmonic waves with the same four-momentum `k`, such as a
circularly polarized wave. The waves have amplitudes `a` and `b` and polarizations `ε₁` and `ε₂`.
A Lorentz transformation `Λ` gives the sum of the waves with the same amplitudes, the four-momentum
`Λ • k` and the polarizations `Λ • ε₁` and `Λ • ε₂`. -/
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

/-- The sum of two harmonic waves with the same four-momentum `k` is a differentiable potential.
The waves have amplitudes `a` and `b` and polarizations `ε₁` and `ε₂`. Such a sum describes a
wave with a complex polarization, such as a circularly polarized wave. -/
lemma differentiable_harmonicWave_add_harmonicWave (k : Lorentz.Vector d) (a b : ℂ)
    (ε₁ ε₂ : Lorentz.Vector d) :
    Differentiable ℝ (harmonicWave ℏ k a ε₁ + harmonicWave ℏ k b ε₂) :=
  (differentiable_harmonicWave ℏ k a ε₁).add (differentiable_harmonicWave ℏ k b ε₂)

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

/-- Translating the field strength of the harmonic wave by the spacetime vector `y` multiplies the
amplitude `a` by a phase, as for the potential in `harmonicWave_apply_sub`. The field strength at
the event `x - y` is that of the wave with amplitude `(planeWave ℏ k y)⁻¹ * a` at `x`. Here `k` is
the four-momentum and `ℏ` the reduced Planck constant. -/
lemma toFieldStrength_harmonicWave_apply_sub (k : Lorentz.Vector d) (a : ℂ)
    (ε : Lorentz.Vector d) (x y : SpaceTime d) :
    (harmonicWave ℏ k a ε).toFieldStrength (x - y) =
      (harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε).toFieldStrength x := by
  have h (μ ν : Fin 1 ⊕ Fin d) :
      toScalar {(harmonicWave ℏ k a ε).toFieldStrength (x - y) | [μ] [ν]}ᵀ =
      toScalar {(harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε).toFieldStrength x | [μ] [ν]}ᵀ := by
    rw [toFieldStrength_eval_harmonicWave, toFieldStrength_eval_harmonicWave, planeWave_sub]
    congr 2
    ring
  rw [toFieldStrength_eq_sum_basis_eval (A := harmonicWave ℏ k a ε),
    toFieldStrength_eq_sum_basis_eval (A := harmonicWave ℏ k ((planeWave ℏ k y)⁻¹ * a) ε)]
  simp only [h]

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

/-- The harmonic wave with four-momentum `k`, nonzero amplitude `a` and polarization `ε` solves
Maxwell's equations in vacuum exactly when `⟪k, k⟫ₘ ε = ⟪k, ε⟫ₘ k`. This needs a nonzero reduced
Planck constant `ℏ`. The proof that a solution satisfies this condition uses
`sum_deriv_toFieldStrength_eval_harmonicWave`, together with the fact that the real wave of a
nonzero four-momentum does not vanish everywhere. -/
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

/-- Maxwell's equations for a massless photon. Let the four-momentum `k` be nonzero and null,
`⟪k, k⟫ₘ = 0`. Then the harmonic wave with a nonzero amplitude solves Maxwell's equations in
vacuum exactly when its polarization `ε` satisfies the Lorenz condition `⟪k, ε⟫ₘ = 0`. This needs
a nonzero reduced Planck constant `ℏ`. -/
lemma isExtrema_harmonicWave_iff_of_minkowskiProduct_self_eq_zero (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (hk0 : k ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (ε : Lorentz.Vector d) : IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 ↔ ⟪k, ε⟫ₘ = 0 := by
  rw [isExtrema_harmonicWave_iff ℏ 𝓕 hℏ k ha ε, hk, zero_smul, eq_comm, smul_eq_zero]
  exact or_iff_left hk0

/-- Maxwell's equations have no harmonic waves of a massive or tachyonic four-momentum, apart from
pure gauge modes. Let the four-momentum `k` have `⟪k, k⟫ₘ ≠ 0`. Then the harmonic wave with a
nonzero amplitude solves Maxwell's equations in vacuum exactly when its polarization `ε` is the
multiple `(⟪k, ε⟫ₘ / ⟪k, k⟫ₘ) k` of the four-momentum. Such a wave has zero field strength, see
`toFieldStrength_harmonicWave_eq_zero_of_isExtrema`. This needs a nonzero reduced
Planck constant `ℏ`. -/
lemma isExtrema_harmonicWave_iff_of_minkowskiProduct_self_ne_zero (𝓕 : FreeSpace) (hℏ : ℏ ≠ 0)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ ≠ 0) {a : ℂ} (ha : a ≠ 0) (ε : Lorentz.Vector d) :
    IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0 ↔ ε = (⟪k, ε⟫ₘ / ⟪k, k⟫ₘ) • k := by
  rw [isExtrema_harmonicWave_iff ℏ 𝓕 hℏ k ha ε, div_eq_inv_mul, mul_smul,
    eq_inv_smul_iff₀ hk]

/-- Let the four-momentum `k` have `⟪k, k⟫ₘ ≠ 0`. If the harmonic wave solves Maxwell's equations
in vacuum, then its field strength vanishes. So it has no electric or magnetic field: it is a pure
gauge mode. This holds for any value of the reduced Planck constant `ℏ` and any amplitude. -/
lemma toFieldStrength_harmonicWave_eq_zero_of_isExtrema (𝓕 : FreeSpace)
    {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ ≠ 0) (a : ℂ) (ε : Lorentz.Vector d)
    (h : IsExtrema 𝓕 (harmonicWave ℏ k a ε) 0) :
    (harmonicWave ℏ k a ε).toFieldStrength = 0 := by
  have hc (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
      toScalar {(harmonicWave ℏ k a ε).toFieldStrength x | [μ] [ν]}ᵀ = 0 := by
    rw [toFieldStrength_eval_harmonicWave]
    by_cases hℏa : ℏ = 0 ∨ a = 0
    · rcases hℏa with hℏ | ha <;> simp [*]
    push Not at hℏa
    rw [(isExtrema_harmonicWave_iff_of_minkowskiProduct_self_ne_zero ℏ 𝓕 hℏa.1 hk hℏa.2 ε).mp h]
    simp only [apply_smul]
    ring
  rw [toFieldStrength_eq_sum_basis_eval]
  funext x
  simp only [hc, zero_smul, Finset.sum_const_zero, Pi.zero_apply]

/-!

## G. Superpositions of harmonic waves

-/

/-- A finite sum of harmonic waves is a smooth potential. Here wave `i` has four-momentum `k i`,
amplitude `a i` and polarization `ε i`. -/
lemma contDiff_sum_harmonicWave (n : WithTop ℕ∞) {ι : Type*} (s : Finset ι)
    (k : ι → Lorentz.Vector d) (a : ι → ℂ) (ε : ι → Lorentz.Vector d) :
    ContDiff ℝ n (∑ i ∈ s, harmonicWave ℏ (k i) (a i) (ε i) : ElectromagneticPotential d) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact contDiff_const
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (contDiff_harmonicWave ℏ n (k i) (a i) (ε i)).add ih

/-- A finite superposition of harmonic waves of massless photons solves Maxwell's equations in
vacuum. Each wave has a null four-momentum `k i`, an amplitude `a i` and a polarization `ε i`
satisfying the Lorenz condition `⟪k i, ε i⟫ₘ = 0`. The four-momenta may point in different
directions. This is the superposition principle `IsExtrema.add` applied to
`isExtrema_harmonicWave`. -/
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

/-- The transverse components of Physlib's harmonic wave `harmonicWaveX` along the `x` axis, with
wave number `κ`, electric field amplitudes `E₀` and phases `φ`. The component along the spatial
axis `j + 1` at the event `x` is `-E₀ j / (c κ) sin(κ (c t - x.space 0) + φ j)`. Here `c` is the
speed of light in the free space `𝓕`, `t` the time of the event and `x.space 0` its coordinate
along the `x` axis. -/
lemma harmonicWaveX_inr_succ (𝓕 : FreeSpace) (κ : ℝ) (E₀ φ : Fin d → ℝ) (x : SpaceTime d.succ)
    (j : Fin d) :
    harmonicWaveX 𝓕 κ E₀ φ x (Sum.inr j.succ) = -E₀ j * 1 / (𝓕.c * κ) *
      Real.sin (κ * (𝓕.c * (x.time 𝓕.c).val - x.space 0) + φ j) := by
  simp [harmonicWaveX, Fin.succ]

/-- Physlib's harmonic wave `harmonicWaveX` is a sum of the harmonic waves of this module, one for
each transverse axis. It travels along the `x` axis with wave number `κ`. Its electric field along
the spatial axis `i + 1` has amplitude `E₀ i` and phase `φ i`. Let `c` be the speed of light in
the free space `𝓕`. All the waves in the sum have the photon four-momentum
`masslessMomentum 𝓕.c (ℏ * 𝓕.c * κ) 0`, of energy `ℏ c κ`, moving along the `x` axis. The wave
`i` has the polarization `basis (Sum.inr i.succ)` along the spatial axis `i + 1`. Its complex
amplitude is `-I E₀ i / (c κ) exp(-I φ i)`, with `I` the imaginary unit. This needs a nonzero
reduced Planck constant `ℏ`. -/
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

/-- The relativistic Doppler shift of Physlib's harmonic wave `harmonicWaveX` along the `x` axis,
in `3 + 1` dimensions. The wave has wave number `κ`, electric field amplitudes `E₀` and phases `φ`.
Boosting it by `LorentzGroup.boostAxis 0 t ht`, along its direction of motion, gives the same kind
of wave. Its wave number and its electric field amplitudes are both divided by `t²`, and the
phases are unchanged. For `t > 0` the boost has rapidity `2 log t`, so `t⁻²` is the Doppler factor.
The proof writes the wave as a sum of photon waves with `harmonicWaveX_eq_sum_harmonicWave`. The
boost rescales the photon four-momentum, as in `boostAxis_smul_masslessMomentum`. It fixes the
transverse polarizations, by `LorentzGroup.boostAxis_smul_basis_inr_of_ne`. -/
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

## I. Rotating the polarizations of a circularly polarized wave

-/

/-- Rotating the polarizations of a circularly polarized wave in their plane multiplies its
amplitude by a phase. The wave is the real potential of the complex polarization `ε₁ + i s ε₂`,
with amplitude `a`. Here `s = ± 1` is the helicity sign and `i` the imaginary unit `Complex.I`. It
is the sum of two harmonic waves: amplitude `a` with polarization `ε₁`, and amplitude `i s a` with
polarization `ε₂`. Rotate the polarizations in the plane of `ε₁` and `ε₂` by the angle of `w ^ 2`,
for a phase `w` on the unit circle. So `ε₁` becomes `(w ^ 2).re ε₁ + (w ^ 2).im ε₂`, and `ε₂`
becomes `-(w ^ 2).im ε₁ + (w ^ 2).re ε₂`. This gives the same wave with the amplitude multiplied
by `w ^ (-2 s)`. -/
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
/-- A little-group element multiplies the amplitude of a circularly polarized photon wave by a
power of its helicity phase, as far as the field strength is concerned. The reference momentum
`masslessMomentum c E 2` is that of a photon of nonzero energy `E` moving along the z axis. Here `c`
is the speed of light. Write `e_x` and `e_y` for the unit vectors along the x and y axes. A Lorentz
transformation `Λ`, such as a standard Lorentz transformation, carries the reference momentum to
`p`. The wave has momentum `p` and the complex polarization `Λ (e_x + i s e_y)`, with
amplitude `a`. Here `s = ± 1` is the helicity sign. The helicity phase of `A` is the unit complex
number `w` such that `A` is a null rotation times the axial rotation of `w`. The axial rotation
turns the x-y plane by the angle of `w ^ 2` about the direction of motion. Acting first with the
little-group element `A` on the polarizations gives the wave with amplitude multiplied by the
helicity phase of `A` to the power `-2 s`. The potentials differ by a gauge mode, a multiple of
`p` in the polarization, so only the field strengths agree. -/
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

end Electromagnetism.ElectromagneticPotential
