/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationHelicity
public import PhyslibFrontier.Relativity.Poincare.MomentumSpacePotential.HasFiniteMoments
public import PhyslibFrontier.Relativity.Poincare.MomentumSpacePotential.Parity
public import PhyslibFrontier.Relativity.Poincare.ParityHelicity
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
/-!

# The plane-wave integral of a photon wave function

## i. Overview

A photon of definite helicity has a complex wave function `ψ` on the orbit of the reference
momentum `masslessMomentum c E 2`, the positive-energy light cone. Here `c` is the speed of light
and `E` the energy. The momentum-space potential `Lorentz.ISL2C.momentumSpacePotential L s ψ k`
is the wave function times the complex polarization at the momentum `k`. Here `s = ± 1` is the
helicity sign, and `L k` the standard Lorentz transformation to `k`.

The potential of the photon in spacetime superposes the plane waves of all the momenta on the
orbit. The superposition is an integral with a measure `ρ` on the orbit, such as `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`. Here `p` is the spatial momentum, and `‖p‖` is its length.
The plane-wave integral `ElectromagneticPotential.planeWaveIntegral ℏ L ρ s ψ` is a real potential.
For each spacetime index `μ`, its component `μ` at the event `x` is the real part of

  `∫ momentumSpacePotential L s ψ k μ * exp(-I ⟪k, x⟫ₘ / ℏ) dρ(k)`.

Here `ℏ` is the reduced Planck constant and `I` the imaginary unit. We ask that the
momentum-space potential has finite moments, as defined by
`Lorentz.ISL2C.momentumSpacePotential.HasFiniteMoments`. For every natural number `n`, the
product of `‖k‖ ^ n` and each component must be integrable, with `‖k‖` the Euclidean norm. Then the
potential is smooth, since its components are Fourier transforms of functions with finite
moments. Its derivatives are plane-wave integrals of the momentum-space potential times `-I/ℏ`
times the covariant momentum. So for the spacetime indices `μ` and `ν`, the component `μ ν` of
its field strength is the real part of the plane-wave integral of `-I/ℏ` times
`k μ * momentumSpacePotential L s ψ k ν - k ν * momentumSpacePotential L s ψ k μ`. The divergence
of its field strength vanishes because every momentum on the orbit is null and the momentum-space
potential satisfies the Lorenz condition. So the potential solves Maxwell's equations in vacuum.
This is the photon analogue of `Lorentz.ISL2C.dAlembertian_planeWaveIntegral` (Klein–Gordon) and
`Fermion.Dirac.diracOperator_planeWaveIntegral` (Dirac).

The potential is real-linear in the wave function, for wave functions whose momentum-space
potentials are integrable. A translation by `a` acts on the wave function through the induced
representation. It only multiplies the wave function by phases, which the plane waves absorb. So
the potential of the translated wave function is the old potential translated by `a`, and so is
its field strength.

A Lorentz transformation acts on the wave function through the induced representation of the
helicity representation with label `-2 s`. At each momentum it transforms the momentum-space
potential as a four-vector, up to a multiple of the momentum. Such a multiple is a gauge mode, see
`Lorentz.ISL2C.exists_momentumSpacePotential_inducedRepresentation_ofSL2C_add_mul`. The gauge
mode drops out of the field strength. A Lorentz-invariant measure on the orbit then turns this into
the covariance of the field strength. So the field strength of the plane-wave integral transforms
as a tensor field under the Poincaré group. Here we need finite
moments for both the old and the new wave function. The standard Lorentz transformations may be
unbounded on the orbit, so the gauge mode can spoil the moments.

With the invariant measure `d³p / (2 ‖p‖)`, the potential determines the wave function up to a
set of measure zero. Each component of the potential is a real field. At time zero it only fixes
the amplitude at `p` plus the complex conjugate of the amplitude at `-p`. Its time derivative fixes
their difference. The complex polarization is never zero, so the amplitudes fix the wave function.
The field strength is gauge invariant, and it determines the wave function too. So distinct
one-particle states of definite helicity with finite moments give distinct field strengths, and
two wave functions whose potentials differ by a gauge transformation agree almost everywhere.

The one-particle states of a photon of definite helicity form the Hilbert space of
`Lorentz.ISL2C.inducedUnitaryRepresentationHelicity`. A state is a class of square-integrable wave
functions that agree almost everywhere, so it has a well-defined plane-wave integral. With the
light-front boosts as standard Lorentz transformations, the results above carry over to states.
Translating a state translates its potential and its field strength. The field strength of a
transformed state is the transformed field strength. In general this needs finite moments of both
states. Rotations about the z axis and boosts along it keep finite moments, so for them only the
old state needs finite moments. A state with finite moments is determined by its field strength.

Parity reflects space and reverses the helicity. It takes a wave function of helicity sign `s` to
one of helicity sign `-s`, through Wigner's parity `Lorentz.ISL2C.inducedParity`. On the
one-particle states it is `Lorentz.ISL2C.parityHelicity`. The field strength of the new potential
at the event `x` is the old field strength at the reflected event, reflected as a tensor. The
electric field is reversed and the magnetic field is kept. This needs finite moments of both wave
functions, and a measure on the orbit kept by momentum reversal.

## ii. Key results

- `ElectromagneticPotential.planeWaveIntegral` : the plane-wave integral of a photon wave function
  of definite helicity.
- `ElectromagneticPotential.planeWaveIntegral_add` : it is additive in the wave function.
- `ElectromagneticPotential.planeWaveIntegral_smul` : it commutes with real multiples of the wave
  function.
- `ElectromagneticPotential.contDiff_planeWaveIntegral` : it is a smooth potential.
- `ElectromagneticPotential.toFieldStrength_eval_planeWaveIntegral` : its field strength.
- `ElectromagneticPotential.sum_deriv_toFieldStrength_eval_planeWaveIntegral` : the divergence of
  its field strength.
- `ElectromagneticPotential.isExtrema_planeWaveIntegral` : it solves Maxwell's equations in
  vacuum.
- `ElectromagneticPotential.planeWaveIntegral_inducedRepresentation_ofTranslation` : translating
  the wave function translates the potential.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inducedRepresentation_ofTranslation` :
  translating the wave function translates the field strength.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inducedRepresentation_ofSL2C` :
  Lorentz covariance of the field strength.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inducedRepresentation` : Poincaré
  covariance of the field strength.
- `ElectromagneticPotential.planeWaveIntegral_inj` : the potential determines the wave function.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inj` : the field strength determines
  the wave function.
- `ElectromagneticPotential.ae_eq_of_planeWaveIntegral_eq_gaugeTransform` : gauge-equivalent
  potentials come from the same wave function.
- `ElectromagneticPotential.planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofTranslation` :
  translating a one-particle state translates its potential.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity`:
  Poincaré covariance of the field strength of a one-particle state.
- `toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two`:
  rotating a one-particle state about the z axis rotates its field strength.
- `toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofSL2C_boostAxis_two`:
  boosting a one-particle state along the z axis boosts its field strength.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_coeFn_inj` : the field strength
  determines the one-particle state.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_inducedParity` : parity of the wave
  function reflects the field strength as a tensor field.
- `ElectromagneticPotential.toFieldStrength_planeWaveIntegral_parityHelicity` : parity of a
  one-particle state reflects its field strength as a tensor field.

## iii. Table of contents

- A. The plane-wave integral
- B. Smoothness and derivatives
- C. Maxwell's equations
- D. Translations
- E. Lorentz and Poincaré transformations
- F. The potential determines the wave function
- G. The field strength determines the wave function
- H. One-particle states of definite helicity
- I. Parity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the massless vector field. A polarization is defined up to adding a
  multiple of the momentum `k`, a gauge mode.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the helicity representations of massless particles.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, parity on massless one-particle
  states, which reverses the helicity. [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), sections Odd and Even, the electric field is odd and
  the magnetic field even under parity. <https://en.wikipedia.org/wiki/Parity_(physics)#Odd>.
  [ref: wikipedia_parity_physics]
* Wikipedia, Electromagnetic wave equation, section Covariant form of the homogeneous wave
  equation, the wave equation for the four-potential in the Lorenz gauge.
  <https://en.wikipedia.org/wiki/Electromagnetic_wave_equation#Covariant_form_of_the_homogeneous_wave_equation>.
  [ref: wikipedia_electromagnetic_wave_equation]
* Wikipedia, Electromagnetic tensor, section Definition, the field strength as the
  antisymmetrized derivative of the four-potential.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Definition>.
  [ref: wikipedia_electromagnetic_tensor]
* Wikipedia, Fourier transform, section Lebesgue integrable functions, the Fourier transform is
  one-to-one on integrable functions.
  <https://en.wikipedia.org/wiki/Fourier_transform#Lebesgue_integrable_functions>.
  [ref: wikipedia_fourier_transform]
* Wikipedia, Gauge fixing, section Gauge freedom, the fields are unchanged by gauge
  transformations of the potential.
  <https://en.wikipedia.org/wiki/Gauge_fixing#Gauge_freedom>. [ref: wikipedia_gauge_fixing]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector LorentzGroup MeasureTheory MatrixGroups
open TensorSpecies.Tensor (toScalar)
open Lorentz.ISL2C (momentumSpacePotential sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero)
open Lorentz.ISL2C (momentumSpacePotential_def momentumSpacePotential_add
  momentumSpacePotential_smul momentumSpacePotential_sub forall_momentumSpacePotential_eq_zero_iff
  forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff)
open scoped Lorentz.Vector ContDiff

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The plane-wave integral

-/

/-- The plane-wave integral of the photon wave function `ψ` with helicity sign `s = ± 1`. The
wave function lives on the orbit of the reference momentum `masslessMomentum c E 2`, of a photon
of energy `E` moving along the z axis. Here `c` is the speed of light. The standard Lorentz
transformation `L k` carries the reference momentum to the momentum `k`. For each spacetime index
`μ`, the component `μ` of the potential is the real part of the plane-wave integral of the
component `μ` of the momentum-space potential, with the measure `ρ` on the orbit. Here `ℏ` is the
reduced Planck constant. -/
noncomputable def planeWaveIntegral (ℏ : ℝ)
    (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
    (ρ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))) (s : ℤˣ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    ElectromagneticPotential 3 where
  val x := ⟨fun μ => (ISL2C.planeWaveIntegral ℏ ρ
    (fun k => momentumSpacePotential L s ψ k μ) x).re⟩

variable (ℏ : ℝ) (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
  (ρ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))) (s : ℤˣ)

/-- The component `μ` of the plane-wave integral of the photon wave function `ψ` at the event `x`
is the real part of the spin-zero plane-wave integral of the component `μ` of the momentum-space
potential. Here `μ` is a spacetime index. `L` gives the standard Lorentz transformations, `ρ` is
the measure on the orbit and `s = ± 1` the helicity sign. -/
lemma planeWaveIntegral_apply_apply
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ L ρ s ψ x μ =
      (ISL2C.planeWaveIntegral ℏ ρ (fun k => momentumSpacePotential L s ψ k μ) x).re := rfl

/-- Two photon wave functions `ψ` and `φ` that agree almost everywhere for the measure `ρ` on the
orbit have the same plane-wave integral. -/
lemma planeWaveIntegral_congr_ae
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (h : ψ =ᵐ[ρ] φ) :
    planeWaveIntegral ℏ L ρ s ψ = planeWaveIntegral ℏ L ρ s φ := by
  ext x μ
  rw [planeWaveIntegral_apply_apply, planeWaveIntegral_apply_apply]
  refine congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_congr_ae ℏ ρ ?_) x)
  exact h.mono fun k hk => by simp only [momentumSpacePotential_def, hk]

/-- The plane-wave integral of the sum of two photon wave functions `ψ` and `φ` is the sum of their
plane-wave integrals. This is the superposition principle. Each component of their momentum-space
potentials must be integrable for the measure `ρ` on the orbit. -/
lemma planeWaveIntegral_add
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : ∀ μ, Integrable (fun k => momentumSpacePotential L s ψ k μ) ρ)
    (hφ : ∀ μ, Integrable (fun k => momentumSpacePotential L s φ k μ) ρ) :
    planeWaveIntegral ℏ L ρ s (ψ + φ) =
      planeWaveIntegral ℏ L ρ s ψ + planeWaveIntegral ℏ L ρ s φ := by
  ext x μ
  rw [ElectromagneticPotential.add_apply, Vector.apply_add, planeWaveIntegral_apply_apply,
    planeWaveIntegral_apply_apply, planeWaveIntegral_apply_apply, ← Complex.add_re]
  simp only [momentumSpacePotential_add]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_add ℏ ρ (hψ μ) (hφ μ)) x)

/-- Multiplying the photon wave function `ψ` by the real number `r` multiplies its plane-wave
integral by `r`. The potential is real, so it is only real-linear in the wave function. -/
lemma planeWaveIntegral_smul (r : ℝ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    planeWaveIntegral ℏ L ρ s (r • ψ) = r • planeWaveIntegral ℏ L ρ s ψ := by
  ext x μ
  rw [ElectromagneticPotential.smul_apply, Vector.apply_smul, planeWaveIntegral_apply_apply,
    planeWaveIntegral_apply_apply, ← Complex.re_ofReal_mul]
  rw [show r • ψ = (r : ℂ) • ψ from funext fun k => (Complex.coe_smul r (ψ k)).symm]
  simp only [momentumSpacePotential_smul]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_smul ℏ ρ (r : ℂ)
    (fun k => momentumSpacePotential L s ψ k μ)) x)

/-- The plane-wave integral of the difference of two photon wave functions `ψ` and `φ` is the
difference of their plane-wave integrals. Each component of their momentum-space potentials must be
integrable for the measure `ρ` on the orbit. -/
lemma planeWaveIntegral_sub
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : ∀ μ, Integrable (fun k => momentumSpacePotential L s ψ k μ) ρ)
    (hφ : ∀ μ, Integrable (fun k => momentumSpacePotential L s φ k μ) ρ) :
    planeWaveIntegral ℏ L ρ s (ψ - φ) =
      planeWaveIntegral ℏ L ρ s ψ - planeWaveIntegral ℏ L ρ s φ := by
  ext x μ
  rw [ElectromagneticPotential.sub_apply, Vector.apply_sub, planeWaveIntegral_apply_apply,
    planeWaveIntegral_apply_apply, planeWaveIntegral_apply_apply, ← Complex.sub_re]
  simp only [momentumSpacePotential_sub]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveIntegral_sub ℏ ρ (hψ μ) (hφ μ)) x)

/-!

## B. Smoothness and derivatives

-/

/-- The plane-wave integral of a photon wave function `ψ` is a smooth potential, if its
momentum-space potential has finite moments for the measure `ρ`. Here `L` gives the standard
Lorentz transformations and `s = ± 1` is the helicity sign. -/
lemma contDiff_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ) :
    ContDiff ℝ ∞ (planeWaveIntegral ℏ L ρ s ψ) := by
  refine (contDiff_vector _).mp fun μ => ?_
  simp only [planeWaveIntegral_apply_apply]
  exact Complex.reCLM.contDiff.comp (ISL2C.contDiff_planeWaveIntegral ℏ ρ fun n _ =>
    hψ.integrable_pow_mul_norm n μ)

/-- Differentiating the photon plane-wave integral along the coordinate `μ` multiplies its
momentum-space potential by `-I/ℏ` times the covariant momentum `minkowskiMatrix μ μ * k μ`.
Here `k` is the four-momentum on the orbit, `I` the imaginary unit and `ℏ` the reduced Planck
constant. This needs the momentum-space potential to have finite moments. -/
lemma deriv_planeWaveIntegral_apply
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (μ ν : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) :
    ∂_ μ (planeWaveIntegral ℏ L ρ s ψ) x ν = (ISL2C.planeWaveIntegral ℏ ρ (fun k =>
      -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
        momentumSpacePotential L s ψ k ν) x).re := by
  rw [deriv_apply_eq μ ν _ ((contDiff_planeWaveIntegral ℏ L ρ s hψ).differentiable (by simp)),
    ← SpaceTime.deriv_eq]
  simp only [planeWaveIntegral_apply_apply]
  rw [ISL2C.deriv_re_planeWaveIntegral ℏ ρ μ (hψ.integrable ν)
    (by simpa using hψ.integrable_pow_mul_norm 1 ν)]

/-!

## C. Maxwell's equations

-/

/-- The field strength of the photon plane-wave integral. For the spacetime indices `μ` and `ν`,
its component at the event `x` is the real part of the plane-wave integral of `-I/ℏ` times
`k μ * momentumSpacePotential L s ψ k ν - k ν * momentumSpacePotential L s ψ k μ`. Here `k` is
the four-momentum on the orbit and `ψ` the photon wave function. `L` gives the standard Lorentz
transformations and `s = ± 1` is the helicity sign. `I` is the imaginary unit and `ℏ` the reduced
Planck constant. This needs the momentum-space potential to have finite moments. -/
lemma toFieldStrength_eval_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {(planeWaveIntegral ℏ L ρ s ψ).toFieldStrength x | [μ] [ν]}ᵀ =
      (ISL2C.planeWaveIntegral ℏ ρ (fun k => -(Complex.I / ℏ) *
        ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν -
          (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ)) x).re := by
  have h := hψ.integrable_neg_I_div_mul_mul ℏ
  rw [toFieldStrength_eval_apply_eq_single, deriv_planeWaveIntegral_apply ℏ L ρ s hψ,
    deriv_planeWaveIntegral_apply ℏ L ρ s hψ, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul,
    ← Complex.sub_re]
  congr 1
  calc _ = ISL2C.planeWaveIntegral ℏ ρ ((minkowskiMatrix μ μ : ℂ) • (fun k : MulAction.orbit
        (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
          -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
            momentumSpacePotential L s ψ k ν) - (minkowskiMatrix ν ν : ℂ) • (fun k :
        MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
          -(Complex.I / ℏ) * (minkowskiMatrix ν ν * (k : Lorentz.Vector 3) ν : ℝ) *
            momentumSpacePotential L s ψ k μ)) x := by
        rw [ISL2C.planeWaveIntegral_sub ℏ ρ ((h μ ν).smul _) ((h ν μ).smul _),
          ISL2C.planeWaveIntegral_smul, ISL2C.planeWaveIntegral_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
        congr 1
        funext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (norm := (push_cast; ring))
          (-(Complex.I / ℏ) * (k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν) *
            congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag μ) -
          (-(Complex.I / ℏ) * (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ) *
            congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag ν)

/-- Differentiating the field strength of the photon plane-wave integral along the coordinate `σ`
multiplies each term of its momentum-space integrand by `-I/ℏ` times the covariant momentum
`minkowskiMatrix σ σ * k σ`. Here `k` is the four-momentum on the orbit, `I` the imaginary unit
and `ℏ` the reduced Planck constant. This needs the momentum-space potential to have finite
moments. -/
lemma deriv_toFieldStrength_eval_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (x : SpaceTime 3) (σ μ ν : Fin 1 ⊕ Fin 3) :
    ∂_ σ (fun x => toScalar {(planeWaveIntegral ℏ L ρ s ψ).toFieldStrength x | [μ] [ν]}ᵀ) x =
      minkowskiMatrix μ μ * (ISL2C.planeWaveIntegral ℏ ρ (fun k =>
        -(Complex.I / ℏ) * (minkowskiMatrix σ σ * (k : Lorentz.Vector 3) σ : ℝ) *
          (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
            momentumSpacePotential L s ψ k ν)) x).re -
      minkowskiMatrix ν ν * (ISL2C.planeWaveIntegral ℏ ρ (fun k =>
        -(Complex.I / ℏ) * (minkowskiMatrix σ σ * (k : Lorentz.Vector 3) σ : ℝ) *
          (-(Complex.I / ℏ) * (minkowskiMatrix ν ν * (k : Lorentz.Vector 3) ν : ℝ) *
            momentumSpacePotential L s ψ k μ)) x).re := by
  simp only [toFieldStrength_eval_apply_eq_single, deriv_planeWaveIntegral_apply ℏ L ρ s hψ]
  have h := hψ.integrable_neg_I_div_mul_mul ℏ
  have h' := hψ.integrable_norm_mul_norm_neg_I_div_mul_mul ℏ
  have hdiff (μ ν : Fin 1 ⊕ Fin 3) : Differentiable ℝ fun x => (ISL2C.planeWaveIntegral ℏ ρ
      (fun k => -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
        momentumSpacePotential L s ψ k ν) x).re :=
    Complex.reCLM.differentiable.comp
      (ISL2C.differentiable_planeWaveIntegral ℏ ρ (h μ ν) (h' μ ν))
  rw [SpaceTime.deriv_eq, fderiv_fun_sub (((hdiff μ ν) x).const_mul _)
      (((hdiff ν μ) x).const_mul _), fderiv_const_mul ((hdiff μ ν) x),
    fderiv_const_mul ((hdiff ν μ) x), _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, ← SpaceTime.deriv_eq, ← SpaceTime.deriv_eq,
    ISL2C.deriv_re_planeWaveIntegral ℏ ρ σ (h μ ν) (h' μ ν),
    ISL2C.deriv_re_planeWaveIntegral ℏ ρ σ (h ν μ) (h' ν μ)]

/-- The divergence of the field strength of the photon plane-wave integral is the real part of a
plane-wave integral built from `⟪k, k⟫ₘ` and the Minkowski product of `k` with the
momentum-space potential. Here `k` is the four-momentum on the orbit. This needs the
momentum-space potential to have finite moments. -/
lemma sum_deriv_toFieldStrength_eval_planeWaveIntegral
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) :
    ∑ μ, ∂_ μ (fun x => toScalar {(planeWaveIntegral ℏ L ρ s ψ).toFieldStrength x | [μ] [ν]}ᵀ) x =
      (ISL2C.planeWaveIntegral ℏ ρ (fun k => (-(Complex.I / ℏ)) ^ 2 *
        (⟪(k : Lorentz.Vector 3), (k : Lorentz.Vector 3)⟫ₘ * momentumSpacePotential L s ψ k ν -
          (k : Lorentz.Vector 3) ν * ∑ μ, ((minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) :
            ℂ) * momentumSpacePotential L s ψ k μ)) x).re := by
  have h := hψ.integrable_neg_I_div_mul_mul ℏ
  have h' := hψ.integrable_norm_mul_norm_neg_I_div_mul_mul ℏ
  have hi (σ μ ν : Fin 1 ⊕ Fin 3) := ISL2C.integrable_neg_I_div_mul_mul ℏ ρ σ (h μ ν) (h' μ ν)
  simp only [deriv_toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ x, ← Complex.re_ofReal_mul,
    ← Complex.sub_re, ← Complex.re_sum]
  congr 1
  calc _ = ISL2C.planeWaveIntegral ℏ ρ (∑ μ, ((minkowskiMatrix μ μ : ℂ) • (fun k : MulAction.orbit
        (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
          -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
          (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
            momentumSpacePotential L s ψ k ν)) - (minkowskiMatrix ν ν : ℂ) • (fun k :
        MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
          -(Complex.I / ℏ) * (minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) *
          (-(Complex.I / ℏ) * (minkowskiMatrix ν ν * (k : Lorentz.Vector 3) ν : ℝ) *
            momentumSpacePotential L s ψ k μ)))) x := by
        rw [ISL2C.planeWaveIntegral_finsetSum ℏ ρ _
          fun μ _ => ((hi μ μ ν).smul _).sub ((hi μ ν μ).smul _), Finset.sum_apply]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [ISL2C.planeWaveIntegral_sub ℏ ρ ((hi μ μ ν).smul _) ((hi μ ν μ).smul _),
          ISL2C.planeWaveIntegral_smul, ISL2C.planeWaveIntegral_smul]
        rfl
    _ = _ := by
        congr 1
        funext k
        simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [minkowskiProduct_toCoord_minkowskiMatrix, Complex.ofReal_sum, Finset.sum_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        linear_combination (norm := (push_cast; ring))
          ((-(Complex.I / ℏ)) ^ 2 * (k : Lorentz.Vector 3) μ ^ 2 *
            momentumSpacePotential L s ψ k ν * minkowskiMatrix μ μ) *
            congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag μ) -
          ((-(Complex.I / ℏ)) ^ 2 * minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ *
            (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ) *
            congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag ν)

/-- The plane-wave integral of the photon wave function `ψ` solves Maxwell's equations in vacuum
in the free space `𝓕`. Every momentum of the orbit is null, and the momentum-space potential
satisfies the Lorenz condition, so the divergence of the field strength vanishes. The
momentum-space potential must have finite moments. -/
lemma isExtrema_planeWaveIntegral (𝓕 : FreeSpace)
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ) :
    IsExtrema 𝓕 (planeWaveIntegral ℏ L ρ s ψ) 0 := by
  rw [isExtrema_iff_toFieldStrength_eval _ (contDiff_planeWaveIntegral ℏ L ρ s hψ) 0
    contDiff_const]
  intro x ν
  rw [sum_deriv_toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ x ν]
  simp only [minkowskiProduct_self_eq_zero_of_mem_orbit_masslessMomentum (Subtype.prop _),
    sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero, Complex.ofReal_zero, zero_mul, mul_zero,
    sub_zero]
  simp [ISL2C.planeWaveIntegral_def]

/-!

## D. Translations

-/

/-- Translate the photon wave function `ψ` by the spacetime displacement `a`, through the induced
representation with any representation `D` of the little group. The potential of the new wave
function at the event `x` is the old potential at `x - a`. -/
lemma planeWaveIntegral_inducedRepresentation_ofTranslation
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap SL2C.toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (x : SpaceTime 3) :
    planeWaveIntegral ℏ L ρ s (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ) x =
      planeWaveIntegral ℏ L ρ s ψ (x - a) := by
  refine Vector.ext_of_apply fun μ => ?_
  rw [planeWaveIntegral_apply_apply, planeWaveIntegral_apply_apply,
    ← ISL2C.planeWaveIntegral_inducedRepresentation_ofTranslation ℏ ρ L
      (Representation.trivial ℂ _ ℂ) a]
  congr 2
  funext k
  rw [momentumSpacePotential_def, ISL2C.inducedRepresentation_ofTranslation_apply,
    ISL2C.inducedRepresentation_ofTranslation_apply, momentumSpacePotential_def, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- Translate the photon wave function `ψ` by the spacetime displacement `a`, through the induced
representation with any representation `D` of the little group. The field strength of the new
potential at the event `x` is the old field strength at `x - a`. This needs the momentum-space
potential to have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inducedRepresentation_ofTranslation
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap SL2C.toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ) (x : SpaceTime 3) :
    (planeWaveIntegral ℏ L ρ s
        (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ)).toFieldStrength x =
      (planeWaveIntegral ℏ L ρ s ψ).toFieldStrength (x - a) := by
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_planeWaveIntegral ℏ L ρ s
      (hψ.inducedRepresentation_ofTranslation ℏ D a),
    toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ,
    ← ISL2C.planeWaveIntegral_inducedRepresentation_ofTranslation ℏ ρ L
      (Representation.trivial ℂ _ ℂ) a]
  congr 4
  funext k
  rw [ISL2C.inducedRepresentation_ofTranslation_apply, momentumSpacePotential_def,
    momentumSpacePotential_def, momentumSpacePotential_def, momentumSpacePotential_def,
    ISL2C.inducedRepresentation_ofTranslation_apply, smul_eq_mul, smul_eq_mul]
  ring

/-!

## E. Lorentz and Poincaré transformations

The field strength, unlike the potential, is covariant. A general Poincaré transformation is a
translation after a pure Lorentz transformation, so the two parts are handled separately.

-/

/-- Lorentz covariance of the field strength of the photon plane-wave integral. The Lorentz
transformation given by the `SL(2, ℂ)` matrix `A` acts on the wave function `ψ` through the induced
representation of the helicity representation with label `-2 s`. Here `s = ± 1` is the helicity
sign. The field strength of the new potential at the event `x` is the old field strength at
`(SL2C.toLorentzGroup A)⁻¹ • x`, transformed as a tensor by `SL2C.toLorentzGroup A`. The measure
`ρ` on the orbit must be Lorentz invariant. The momentum-space potentials of both wave functions
must have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inducedRepresentation_ofSL2C (hE : E ≠ 0)
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) ρ]
    (A : SL(2, ℂ)) {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (hψ' : momentumSpacePotential.HasFiniteMoments L s ρ (ISL2C.inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ))
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ L ρ s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ)).toFieldStrength x =
      SL2C.toLorentzGroup A •
        (planeWaveIntegral ℏ L ρ s ψ).toFieldStrength ((SL2C.toLorentzGroup A)⁻¹ • x) := by
  have hdiff := (contDiff_planeWaveIntegral ℏ L ρ s hψ).differentiable (by simp)
  have hi (κ τ : Fin 1 ⊕ Fin 3) : Integrable (fun k : MulAction.orbit (restricted 3)
      (masslessMomentum c E (2 : Fin 3)) => -(Complex.I / ℏ) *
        ((k : Lorentz.Vector 3) κ * momentumSpacePotential L s ψ k τ -
          (k : Lorentz.Vector 3) τ * momentumSpacePotential L s ψ k κ)) ρ :=
    ((hψ.integrable_mul κ τ).sub (hψ.integrable_mul τ κ)).const_mul (-(Complex.I / ℏ))
  rw [← toFieldStrength_equivariant _ _ hdiff]
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_eval_equivariant _ _ hdiff,
    toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ']
  simp only [toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ]
  have hG : (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      -(Complex.I / ℏ) * ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s
        (ISL2C.inducedRepresentation ℏ L (helicityRepresentation c hE (-2 * (s : ℤ)))
          (ISL2C.ofSL2C A) ψ) k ν - (k : Lorentz.Vector 3) ν * momentumSpacePotential L s
        (ISL2C.inducedRepresentation ℏ L (helicityRepresentation c hE (-2 * (s : ℤ)))
          (ISL2C.ofSL2C A) ψ) k μ)) =
      ISL2C.inducedRepresentation ℏ L (Representation.trivial ℂ _ ℂ) (ISL2C.ofSL2C A)
        (∑ κ, ∑ τ, ((((SL2C.toLorentzGroup A).1 μ κ * (SL2C.toLorentzGroup A).1 ν τ : ℝ) : ℂ) •
          fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
            -(Complex.I / ℏ) * ((k : Lorentz.Vector 3) κ * momentumSpacePotential L s ψ k τ -
              (k : Lorentz.Vector 3) τ * momentumSpacePotential L s ψ k κ))) := by
    funext k
    rw [ISL2C.inducedRepresentation_trivial_apply, ISL2C.lorentz_inv, ISL2C.lorentz_ofSL2C,
      ISL2C.translationPhase_ofSL2C, Circle.coe_one, one_smul,
      ISL2C.mul_momentumSpacePotential_inducedRepresentation_ofSL2C_sub_mul L s hE ℏ A ψ k μ ν,
      Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hG, ISL2C.planeWaveIntegral_inducedRepresentation_trivial,
    ISL2C.planeWaveIntegral_finsetSum ℏ ρ _ fun κ _ =>
      integrable_finsetSum' _ fun τ _ => (hi κ τ).smul _,
    Finset.sum_apply, Complex.re_sum, ← map_inv, ISL2C.ofSL2C_smul, map_inv]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ISL2C.planeWaveIntegral_finsetSum ℏ ρ _ fun τ _ => (hi κ τ).smul _, Finset.sum_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ISL2C.planeWaveIntegral_smul, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

/-- Poincaré covariance of the field strength of the photon plane-wave integral. The Poincaré
transformation `g` acts on the wave function `ψ` through the induced representation of the
helicity representation with label `-2 s`. Here `s = ± 1` is the helicity sign. The field strength
of the new potential at the event `x` is the old field strength at `g⁻¹ • x`, transformed as a
tensor by the Lorentz part of `g`. The measure `ρ` on the orbit must be Lorentz invariant. The
momentum-space potentials of both wave functions must have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inducedRepresentation (hE : E ≠ 0)
    [SMulInvariantMeasure (restricted 3)
      (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) ρ]
    (g : ISL2C) {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (hψ' : momentumSpacePotential.HasFiniteMoments L s ρ (ISL2C.inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) g ψ))
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ L ρ s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) g ψ)).toFieldStrength x =
      SL2C.toLorentzGroup g.lorentz • (planeWaveIntegral ℏ L ρ s ψ).toFieldStrength (g⁻¹ • x) := by
  have hg : ISL2C.ofTranslation (-g.translation) * g = ISL2C.ofSL2C g.lorentz := by
    nth_rw 2 [← ISL2C.ofTranslation_mul_ofSL2C g]
    rw [← mul_assoc, ← ISL2C.ofTranslation_add, neg_add_cancel, ISL2C.ofTranslation_zero,
      one_mul]
  have hR : momentumSpacePotential.HasFiniteMoments L s ρ (ISL2C.inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C g.lorentz) ψ) := by
    rw [← hg, map_mul, mul_apply_eq_comp]
    exact hψ'.inducedRepresentation_ofTranslation ℏ _ _
  conv_lhs => rw [← ISL2C.ofTranslation_mul_ofSL2C g, map_mul, mul_apply_eq_comp]
  rw [toFieldStrength_planeWaveIntegral_inducedRepresentation_ofTranslation ℏ L ρ s _ _ hR,
    toFieldStrength_planeWaveIntegral_inducedRepresentation_ofSL2C ℏ L ρ s hE _ hψ hR,
    ISL2C.smul_def, ISL2C.lorentz_inv, ISL2C.translation_inv, map_inv, smul_sub, sub_eq_add_neg]

/-!

## F. The potential determines the wave function

From here on the measure is the invariant measure `d³p / (2 ‖p‖)` of
`Lorentz.Vector.masslessOrbitMeasure`. Here `p` is the spatial momentum. Each component of the
potential is the real part of a plane-wave integral on the positive-energy light cone. A real
field of this kind determines its momentum-space amplitude
(`Lorentz.ISL2C.ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero`). The complex
polarization is never zero, so the amplitudes determine the wave function.

-/

section MasslessOrbit

open Lorentz.Vector (masslessOrbitMeasure)

variable {ℏ} (hE : 0 < E)

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- The plane-wave integral of the photon wave function `ψ` vanishes if and only if `ψ` vanishes
almost everywhere. The measure on the orbit is the invariant measure `d³p / (2 ‖p‖)`, with `p` the
spatial momentum. The energy `E` of the reference momentum is positive, and the reduced Planck
constant `ℏ` is nonzero. The momentum-space potential must have finite moments. -/
lemma planeWaveIntegral_eq_zero_iff (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s μ₀ ψ) :
    planeWaveIntegral ℏ L μ₀ s ψ = 0 ↔ ψ =ᵐ[μ₀] 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hμ (μ : Fin 1 ⊕ Fin 3) : (fun k => momentumSpacePotential L s ψ k μ) =ᵐ[μ₀] 0 :=
      ISL2C.ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero _ _ hℏ
        (hψ.integrable μ) (by simpa using hψ.integrable_pow_mul_norm 1 μ) fun x => by
          rw [← planeWaveIntegral_apply_apply, h, zero_apply, Lorentz.Vector.zero_apply]
    filter_upwards [ae_all_iff.2 hμ] with k hk
    exact (forall_momentumSpacePotential_eq_zero_iff L s ψ k).1 hk
  · ext x μ
    rw [planeWaveIntegral_apply_apply, zero_apply, Lorentz.Vector.zero_apply,
      ISL2C.planeWaveIntegral_def,
      integral_eq_zero_of_ae (h.mono fun k hk => by
        simp [(forall_momentumSpacePotential_eq_zero_iff L s ψ k).2 hk]),
      Complex.zero_re]

/-- A photon wave function is determined by its plane-wave integral. Two wave functions `ψ` and
`φ` give the same potential if and only if they agree almost everywhere. The measure on the orbit
is the invariant measure `d³p / (2 ‖p‖)`, with `p` the spatial momentum. The energy `E` of the
reference momentum is positive, and the reduced Planck constant `ℏ` is nonzero. Both
momentum-space potentials must have finite moments. -/
lemma planeWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s μ₀ ψ)
    (hφ : momentumSpacePotential.HasFiniteMoments L s μ₀ φ) :
    planeWaveIntegral ℏ L μ₀ s ψ = planeWaveIntegral ℏ L μ₀ s φ ↔ ψ =ᵐ[μ₀] φ := by
  rw [← sub_eq_zero, ← planeWaveIntegral_sub ℏ L _ s hψ.integrable hφ.integrable,
    planeWaveIntegral_eq_zero_iff L s hE hℏ (hψ.sub hφ), sub_ae_eq_zero]

/-!

## G. The field strength determines the wave function

The potential is not observable, since a gauge transformation changes it. The field strength is
gauge invariant, and it still determines the wave function. Each of its components is the real
part of the plane-wave integral of `-I/ℏ` times the momentum-space field strength. Here `I` is the
imaginary unit and `ℏ` the reduced Planck constant. The complex polarization is not a pure gauge
mode, so the momentum-space field strength vanishes only where the wave function does.

-/

/-- The field strength of the plane-wave integral of the photon wave function `ψ` vanishes if and
only if `ψ` vanishes almost everywhere. The measure on the orbit is the invariant measure
`d³p / (2 ‖p‖)`, with `p` the spatial momentum. The energy `E` of the reference momentum is
positive, and the reduced Planck constant `ℏ` is nonzero. The momentum-space potential must have
finite moments. -/
lemma toFieldStrength_planeWaveIntegral_eq_zero_iff (hℏ : ℏ ≠ 0)
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s μ₀ ψ) :
    (planeWaveIntegral ℏ L μ₀ s ψ).toFieldStrength = 0 ↔ ψ =ᵐ[μ₀] 0 := by
  refine ⟨fun h => ?_, fun h => funext fun x => ?_⟩
  · have hμν (μ ν : Fin 1 ⊕ Fin 3) : (fun k : MulAction.orbit (restricted 3)
        (masslessMomentum c E (2 : Fin 3)) => -(Complex.I / ℏ) *
          ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν -
            (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ)) =ᵐ[μ₀] 0 := by
      refine ISL2C.ae_eq_zero_of_re_planeWaveIntegral_masslessOrbitMeasure_eq_zero _ _ hℏ
        (((hψ.integrable_mul μ ν).sub (hψ.integrable_mul ν μ)).const_mul (-(Complex.I / ℏ)))
        (hψ.integrable_norm_mul_norm_neg_I_div_mul_sub ℏ μ ν) fun x => ?_
      rw [← toFieldStrength_eval_planeWaveIntegral ℏ L _ s hψ x μ ν, h, Pi.zero_apply]
      simp only [map_zero]
    filter_upwards [ae_all_iff.2 fun μ => ae_all_iff.2 (hμν μ)] with k hk
    refine (forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff L s hE.ne' ψ k).1 fun μ ν => ?_
    exact (mul_eq_zero.1 (hk μ ν)).resolve_left (by simp [hℏ])
  · rw [(planeWaveIntegral_eq_zero_iff L s hE hℏ hψ).2 h, toFieldStrength_zero, Pi.zero_apply]

/-- A photon wave function is determined by the field strength of its plane-wave integral. Two
wave functions `ψ` and `φ` give the same field strength if and only if they agree almost
everywhere. The measure on the orbit is the invariant measure `d³p / (2 ‖p‖)`, with `p` the
spatial momentum. The energy `E` of the reference momentum is positive, and the reduced Planck
constant `ℏ` is nonzero. Both momentum-space potentials must have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inj (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s μ₀ ψ)
    (hφ : momentumSpacePotential.HasFiniteMoments L s μ₀ φ) :
    (planeWaveIntegral ℏ L μ₀ s ψ).toFieldStrength =
      (planeWaveIntegral ℏ L μ₀ s φ).toFieldStrength ↔ ψ =ᵐ[μ₀] φ := by
  have hadd (x : SpaceTime 3) : (planeWaveIntegral ℏ L μ₀ s ψ).toFieldStrength x =
      (planeWaveIntegral ℏ L μ₀ s (ψ - φ)).toFieldStrength x +
        (planeWaveIntegral ℏ L μ₀ s φ).toFieldStrength x := by
    rw [← toFieldStrength_add _ _ x
      ((contDiff_planeWaveIntegral ℏ L _ s (hψ.sub hφ)).differentiable (by simp))
      ((contDiff_planeWaveIntegral ℏ L _ s hφ).differentiable (by simp)),
      ← planeWaveIntegral_add ℏ L _ s (hψ.sub hφ).integrable hφ.integrable, sub_add_cancel]
  rw [← sub_ae_eq_zero, ← toFieldStrength_planeWaveIntegral_eq_zero_iff L s hE hℏ (hψ.sub hφ)]
  refine ⟨fun h => funext fun x => ?_, fun h => funext fun x => ?_⟩
  · rw [Pi.zero_apply, ← add_eq_right (b := (planeWaveIntegral ℏ L μ₀ s φ).toFieldStrength x),
      ← hadd, h]
  · rw [hadd, h, Pi.zero_apply, zero_add]

/-- Two photon wave functions `ψ` and `φ` whose plane-wave integrals differ by a gauge
transformation agree almost everywhere. Here the gauge function `χ` is twice continuously
differentiable. The measure on the orbit is the invariant measure `d³p / (2 ‖p‖)`, with `p` the
spatial momentum. The energy `E` of the reference momentum is positive, and the reduced Planck
constant `ℏ` is nonzero. Both momentum-space potentials must have finite moments. -/
lemma ae_eq_of_planeWaveIntegral_eq_gaugeTransform (hℏ : ℏ ≠ 0)
    {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s μ₀ ψ)
    (hφ : momentumSpacePotential.HasFiniteMoments L s μ₀ φ)
    {χ : SpaceTime 3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (h : planeWaveIntegral ℏ L μ₀ s ψ = gaugeTransform χ (planeWaveIntegral ℏ L μ₀ s φ)) :
    ψ =ᵐ[μ₀] φ := by
  refine (toFieldStrength_planeWaveIntegral_inj L s hE hℏ hψ hφ).mp (funext fun x => ?_)
  rw [h, toFieldStrength_gaugeTransform _ _
    ((contDiff_planeWaveIntegral ℏ L _ s hφ).differentiable (by simp)) hχ]

/-!

## H. One-particle states of definite helicity

The one-particle Hilbert space of a photon of definite helicity is the space of square-integrable
wave functions on the positive-energy light cone, for the measure `d³p / (2 ‖p‖)`. A state is a
class of wave functions that agree almost everywhere, and the plane-wave integral does not see the
difference. With the light-front boosts as standard Lorentz transformations, the double cover of
the Poincaré group, `ISL(2, ℂ)`, acts on these states by
`Lorentz.ISL2C.inducedUnitaryRepresentationHelicity`. For the helicity
sign `s`, the photon uses the helicity representation with label `-2 s`. Each state with finite
moments gives a potential that solves Maxwell's equations, by `isExtrema_planeWaveIntegral`. Its
field strength transforms as a tensor field, and it determines the state. Rotations about the z
axis and boosts along it keep finite moments.

-/

/-- Translate a photon state `f` of helicity sign `s` by the spacetime displacement `a`. The
potential of the new state at the event `x` is the old potential at `x - a`. Here `ℏ` is the
reduced Planck constant. The standard Lorentz transformations are the light-front boosts. -/
lemma planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofTranslation (a : SpaceTime 3)
    (f : Lp ℂ 2 μ₀) (x : SpaceTime 3) :
    planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ))
          (ISL2C.ofTranslation a) f) x =
      planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s ⇑f (x - a) := by
  rw [planeWaveIntegral_congr_ae ℏ _ _ s
    (ISL2C.coeFn_inducedUnitaryRepresentationHelicity ℏ c hE _ _ f),
    planeWaveIntegral_inducedRepresentation_ofTranslation]

/-- Translate a photon state `f` of helicity sign `s` by the spacetime displacement `a`. The field
strength of the new state at the event `x` is the old field strength at `x - a`. Here `ℏ` is the
reduced Planck constant. The standard Lorentz transformations are the light-front boosts. The
momentum-space potential of the old state must have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofTranslation
    (a : SpaceTime 3) {f : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀ ⇑f)
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ))
          (ISL2C.ofTranslation a) f)).toFieldStrength x =
      (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s ⇑f).toFieldStrength (x - a) := by
  rw [planeWaveIntegral_congr_ae ℏ _ _ s
    (ISL2C.coeFn_inducedUnitaryRepresentationHelicity ℏ c hE _ _ f)]
  exact toFieldStrength_planeWaveIntegral_inducedRepresentation_ofTranslation ℏ _ _ s _ a hf x

/-- Poincaré covariance of the field strength of a photon state `f` of helicity sign `s`. Transform
`f` by the Poincaré transformation `g`. The field strength of the new state at the event `x` is the
old field strength at `g⁻¹ • x`, transformed as a tensor by the Lorentz part of `g`. Here `ℏ` is the
reduced Planck constant. The standard Lorentz transformations are the light-front boosts. The
momentum-space potentials of both states must have finite moments. -/
lemma toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity (g : ISL2C)
    {f : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀ ⇑f)
    (hf' : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀
      ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ)) g f))
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ)) g f)).toFieldStrength
          x =
      SL2C.toLorentzGroup g.lorentz •
        (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s ⇑f).toFieldStrength (g⁻¹ • x) := by
  have h := ISL2C.coeFn_inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ)) g f
  rw [planeWaveIntegral_congr_ae ℏ _ _ s h]
  exact toFieldStrength_planeWaveIntegral_inducedRepresentation ℏ _ _ s hE.ne' g hf
    (hf'.congr h) x

/-- Rotate a photon state `f` of helicity sign `s` by the angle `θ` about the z axis. The rotation
is lifted to `SL2C.rotationAxis 2 θ`. The field strength of the new state at the event `x` is the
old field strength at the event `(ofSL2C (rotationAxis 2 θ))⁻¹ • x`, transformed as a tensor by the
rotation. Here `ℏ` is the reduced Planck constant. The standard
Lorentz transformations are the light-front boosts. Only the momentum-space potential of the old
state needs finite moments, since the rotation keeps them. -/
lemma toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two
    (θ : ℝ) {f : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀ ⇑f)
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ))
          (ISL2C.ofSL2C (SL2C.rotationAxis 2 θ)) f)).toFieldStrength x =
      SL2C.toLorentzGroup (SL2C.rotationAxis 2 θ) •
        (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s ⇑f).toFieldStrength
          ((ISL2C.ofSL2C (SL2C.rotationAxis 2 θ))⁻¹ • x) :=
  toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity s hE _ hf
    (hf.inducedUnitaryRepresentationHelicity hE ℏ
      (by rw [ISL2C.lorentz_ofSL2C, SL2C.coe_rotationAxis_two_one_zero]) one_pos
      (Circle.exp (θ / 2)) (by rw [ISL2C.lorentz_ofSL2C, SL2C.coe_rotationAxis_two_one_one,
        Complex.ofReal_one, one_mul, Circle.coe_exp])) x

/-- Boost a photon state `f` of helicity sign `s` along the z axis. The boost is lifted to
Physlib's `SL2C.boostAxis 2 t` with `t > 0`, of rapidity `2 log t`. The field strength of the new
state at the event `x` is the old field strength at the event `(ofSL2C (boostAxis 2 t))⁻¹ • x`,
transformed as a tensor by the boost. Here `ℏ` is the reduced Planck constant. The standard
Lorentz transformations are the light-front boosts. Only the momentum-space potential of the old
state needs finite moments, since the boost keeps them. -/
lemma toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity_ofSL2C_boostAxis_two
    {t : ℝ} (ht : 0 < t) {f : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀ ⇑f)
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑(ISL2C.inducedUnitaryRepresentationHelicity ℏ c hE (-2 * (s : ℤ))
          (ISL2C.ofSL2C (SL2C.boostAxis 2 t ht.ne')) f)).toFieldStrength x =
      SL2C.toLorentzGroup (SL2C.boostAxis 2 t ht.ne') •
        (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s ⇑f).toFieldStrength
          ((ISL2C.ofSL2C (SL2C.boostAxis 2 t ht.ne'))⁻¹ • x) :=
  toFieldStrength_planeWaveIntegral_inducedUnitaryRepresentationHelicity s hE _ hf
    (hf.inducedUnitaryRepresentationHelicity hE ℏ (by simp) (inv_pos.mpr ht) 1 (by simp)) x

/-- Two photon states `f` and `f'` whose momentum-space potentials have finite moments have the
same potential only if they are equal. The energy `E` of the reference momentum is positive, and
the reduced Planck constant `ℏ` is nonzero. -/
lemma planeWaveIntegral_coeFn_inj (hℏ : ℏ ≠ 0) {f f' : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments L s μ₀ ⇑f)
    (hf' : momentumSpacePotential.HasFiniteMoments L s μ₀ ⇑f') :
    planeWaveIntegral ℏ L μ₀ s ⇑f = planeWaveIntegral ℏ L μ₀ s ⇑f' ↔ f = f' := by
  rw [planeWaveIntegral_inj L s hE hℏ hf hf', Lp.ext_iff]

/-- Two photon states `f` and `f'` whose momentum-space potentials have finite moments have the
same field strength only if they are equal. The energy `E` of the reference momentum is positive,
and the reduced Planck constant `ℏ` is nonzero. -/
lemma toFieldStrength_planeWaveIntegral_coeFn_inj (hℏ : ℏ ≠ 0) {f f' : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments L s μ₀ ⇑f)
    (hf' : momentumSpacePotential.HasFiniteMoments L s μ₀ ⇑f') :
    (planeWaveIntegral ℏ L μ₀ s ⇑f).toFieldStrength =
      (planeWaveIntegral ℏ L μ₀ s ⇑f').toFieldStrength ↔ f = f' := by
  rw [toFieldStrength_planeWaveIntegral_inj L s hE hℏ hf hf', Lp.ext_iff]

/-!

## I. Parity

Parity reflects space and reverses the helicity. A photon wave function of helicity sign `s` goes
to one of helicity sign `-s` under Wigner's parity `Lorentz.ISL2C.inducedParity`, with the lifted
rotation by `π` about the y axis bringing the reversed reference momentum back. The momentum-space
field strength is then reflected as a tensor at the reversed momentum
(`Lorentz.ISL2C.mul_momentumSpacePotential_inducedParity_sub_mul`). So the field strength of the
plane-wave integral is reflected as a tensor field.

-/

/-- Parity of a photon wave function `ψ` of helicity sign `s` reflects the field strength of its
plane-wave integral as a tensor field. -/
lemma toFieldStrength_planeWaveIntegral_inducedParity (ℏ : ℝ)
    (hρ : MeasurePreserving (momentumReversal _) ρ ρ)
    {ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}
    (hψ : momentumSpacePotential.HasFiniteMoments L s ρ ψ)
    (hψ' : momentumSpacePotential.HasFiniteMoments L (-s) ρ (ISL2C.inducedParity L
      (SL2C.rotationAxis 1 Real.pi) toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
      (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) ψ))
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ L ρ (-s) (ISL2C.inducedParity L (SL2C.rotationAxis 1 Real.pi)
        toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
        (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) ψ)).toFieldStrength x =
      (parity : LorentzGroup 3) •
        (planeWaveIntegral ℏ L ρ s ψ).toFieldStrength ((parity : LorentzGroup 3) • x) := by
  have hdiff := (contDiff_planeWaveIntegral ℏ L ρ s hψ).differentiable (by simp)
  rw [← toFieldStrength_parity_smul _ hdiff]
  refine toFieldStrength_apply_eq_iff.mpr fun μ ν => ?_
  rw [toFieldStrength_parity_smul _ hdiff, parity_smul_toFieldStrength_eval,
    toFieldStrength_eval_planeWaveIntegral ℏ L ρ (-s) hψ',
    toFieldStrength_eval_planeWaveIntegral ℏ L ρ s hψ]
  set G : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ := fun k =>
    -(Complex.I / ℏ) * ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν -
      (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ) with hGdef
  have hG : (fun k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) =>
      -(Complex.I / ℏ) * ((k : Lorentz.Vector 3) μ * momentumSpacePotential L (-s)
        (ISL2C.inducedParity L (SL2C.rotationAxis 1 Real.pi)
          toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
          (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) ψ) k ν -
        (k : Lorentz.Vector 3) ν * momentumSpacePotential L (-s)
        (ISL2C.inducedParity L (SL2C.rotationAxis 1 Real.pi)
          toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
          (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) ψ) k μ)) =
      ((minkowskiMatrix μ μ * minkowskiMatrix ν ν : ℝ) : ℂ) •
        fun k => G (momentumReversal _ k) := by
    funext k
    rw [ISL2C.mul_momentumSpacePotential_inducedParity_sub_mul L s hE.ne' ψ k μ ν, Pi.smul_apply,
      smul_eq_mul, hGdef]
    push_cast
    ring
  rw [hG, ISL2C.planeWaveIntegral_smul, Pi.smul_apply, smul_eq_mul,
    ISL2C.planeWaveIntegral_momentumReversal ℏ ρ hρ G, Complex.re_ofReal_mul]

/-- Parity of a photon state `f` of helicity sign `s` reflects the field strength of its
plane-wave integral as a tensor field. -/
lemma toFieldStrength_planeWaveIntegral_parityHelicity {f : Lp ℂ 2 μ₀}
    (hf : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) s μ₀ ⇑f)
    (hf' : momentumSpacePotential.HasFiniteMoments (ISL2C.lightFrontBoost c hE) (-s) μ₀
      ⇑(ISL2C.parityHelicity c hE (-2 * (s : ℤ)) f))
    (x : SpaceTime 3) :
    (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ (-s)
        ⇑(ISL2C.parityHelicity c hE (-2 * (s : ℤ)) f)).toFieldStrength x =
      (parity : LorentzGroup 3) • (planeWaveIntegral ℏ (ISL2C.lightFrontBoost c hE) μ₀ s
        ⇑f).toFieldStrength ((parity : LorentzGroup 3) • x) := by
  have h : ⇑(ISL2C.parityHelicity c hE (-2 * (s : ℤ)) f) =ᵐ[μ₀] ISL2C.inducedParity
      (ISL2C.lightFrontBoost c hE) (SL2C.rotationAxis 1 Real.pi)
      toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
      (helicityRepresentation c hE.ne' (-2 * (s : ℤ))) ⇑f := by
    rw [ISL2C.parityHelicity_eq]
    exact ISL2C.coeFn_inducedUnitaryParity _ _ _ _ _ _ _ _ f
  rw [planeWaveIntegral_congr_ae ℏ _ _ (-s) h]
  exact toFieldStrength_planeWaveIntegral_inducedParity _ μ₀ s hE ℏ
    (measurePreserving_momentumReversal_masslessOrbitMeasure _ _) hf (hf'.congr h) x

end MasslessOrbit

end Electromagnetism.ElectromagneticPotential
