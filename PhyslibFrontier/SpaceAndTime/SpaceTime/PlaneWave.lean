/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# Plane waves on spacetime

## i. Overview

A quantum particle of definite four-momentum `k` is described in spacetime by the plane wave
`exp(-i ⟪k, x⟫ₘ / ℏ)`, where `ℏ` is the reduced Planck constant. Physlib's Minkowski metric is
mostly minus. So for a particle of energy `E` and momentum `p⃗` the plane wave at time `t` and
position `x⃗` is `exp(-i (E t - p⃗ · x⃗) / ℏ)`. For positive energy it oscillates with positive
frequency in time.

In this module we define the plane wave and prove its basic properties:

- the plane wave of the opposite four-momentum `-k` is the complex conjugate of the plane wave.
  So is the plane wave at the reflected event `-x`;
- it is a pure phase, of modulus one, and depends continuously on the four-momentum. So plane
  waves can be superposed by integrating over momenta;
- at time zero it is the spatial wave `exp(i p⃗ · x⃗ / ℏ)`, a Fourier mode in space. So the plane
  waves at time zero give the kernel of the spatial Fourier transform in the momentum;
- for a nonzero four-momentum, the real wave `Re(a exp(-i ⟪k, x⟫ₘ / ℏ))` vanishes everywhere only
  if the complex amplitude `a` is zero;
- translating the event multiplies it by a constant phase;
- it is unchanged when the momentum and the event are Lorentz transformed together;
- each spacetime derivative multiplies it by `-i/ℏ` times the covariant component of `k`;
- the real part `Re(a exp(-i ⟪k, x⟫ₘ / ℏ))` of a complex amplitude `a` times the plane wave has a
  derivative of the same form. Only `a` is multiplied by `-i/ℏ` times the covariant component of
  `k`;
- it is smooth;
- the d'Alembertian `SpaceTime.dAlembertian` multiplies it by `-⟪k, k⟫ₘ / ℏ²`. On a mass shell,
  where `⟪k, k⟫ₘ` is the square of the product of the mass and the speed of light, this is the
  Klein–Gordon equation;
- every finite superposition of plane waves whose momenta have the same square solves the same
  equation;
- plane waves of different four-momenta are linearly independent. So a finite superposition of
  them determines its amplitudes. This is why a one-particle wave function can be read off from
  the field it gives;
- the real part of a finite superposition of plane waves also determines its complex amplitudes.
  This needs that no four-momentum of the superposition is minus another one, or minus
  itself. In particular, none is zero. Real fields, such as the electromagnetic potential, are
  such real parts. Positive-energy four-momenta satisfy this condition.

## ii. Key results

- `SpaceTime.planeWave` : the plane wave of a four-momentum.
- `SpaceTime.planeWave_neg` : the plane wave of the opposite four-momentum is the complex
  conjugate.
- `SpaceTime.planeWave_apply_neg` : the plane wave at the reflected event is the complex
  conjugate.
- `SpaceTime.planeWave_of_timeComponent_eq_zero` : at time zero the plane wave is a Fourier mode
  in space.
- `SpaceTime.exists_timeComponent_eq_zero_forall_planeWave_eq` : the plane waves at time zero
  give the kernel of the spatial Fourier transform.
- `SpaceTime.forall_re_mul_planeWave_eq_zero_iff` : a real wave of nonzero four-momentum
  vanishes everywhere only if its amplitude is zero.
- `SpaceTime.planeWave_add` : a translation of the event multiplies the plane wave by a phase.
- `SpaceTime.planeWave_lorentzGroup_smul` : Lorentz invariance of the plane wave.
- `SpaceTime.deriv_planeWave` : the derivatives of the plane wave.
- `SpaceTime.deriv_re_mul_planeWave` : the derivatives of the real part of a plane wave times a
  complex amplitude.
- `SpaceTime.dAlembertian_planeWave` : the plane wave solves the Klein–Gordon equation with the
  mass term `⟪k, k⟫ₘ / ℏ²`.
- `SpaceTime.dAlembertian_sum_planeWave` : finite superpositions of plane waves of the same mass
  solve the same equation.
- `SpaceTime.linearIndependent_planeWave` : plane waves of different four-momenta are linearly
  independent.
- `SpaceTime.forall_sum_planeWave_smul_eq_zero_iff` : a finite superposition of plane waves with
  amplitudes in a complex vector space vanishes only if every amplitude is zero.
- `SpaceTime.forall_re_sum_mul_planeWave_eq_zero_iff` : the real part of a finite superposition
  of plane waves vanishes only if every amplitude is zero. No four-momentum of the superposition
  may be minus another one, or minus itself.

## iii. Table of contents

- A. The plane wave
- B. Translations and Lorentz transformations
- C. Derivatives and the Klein–Gordon equation
- D. Plane waves of different four-momenta are independent

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the mass shells and the remark that the Fourier transform of a wave
  function on a mass shell obeys the Klein–Gordon equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Character (mathematics), section Multiplicative character, the linear independence
  of distinct characters of a group. Plane waves are characters of the translation group.
  <https://en.wikipedia.org/wiki/Character_(mathematics)#Multiplicative_character>.
  [ref: wikipedia_character_mathematics]
* Wikipedia, Fourier transform, section Definition, the kernel `exp(-2 π i x ξ)` of the Fourier
  transform. <https://en.wikipedia.org/wiki/Fourier_transform#Definition>.
  [ref: wikipedia_fourier_transform]

-/

@[expose] public section

namespace SpaceTime

open Lorentz Lorentz.Vector
open scoped Lorentz.Vector

variable {d : ℕ}

/-!

## A. The plane wave

-/

/-- The plane wave `exp(-i ⟪k, x⟫ₘ / ℏ)` of the four-momentum `k` at the event `x`, with `ℏ` the
reduced Planck constant. It is the spacetime wave function of a particle of definite four-momentum
`k`. -/
noncomputable def planeWave (ℏ : ℝ) (k : Lorentz.Vector d) (x : SpaceTime d) : ℂ :=
  Complex.exp (-(⟪k, x⟫ₘ / ℏ : ℝ) * Complex.I)

variable (ℏ : ℝ)

/-- The plane wave is the exponential of `-i` times the Minkowski product of the four-momentum
with the event, divided by the reduced Planck constant `ℏ`. -/
lemma planeWave_def (k : Lorentz.Vector d) (x : SpaceTime d) :
    planeWave ℏ k x = Complex.exp (-(⟪k, x⟫ₘ / ℏ : ℝ) * Complex.I) := rfl

/-- The plane wave of the opposite four-momentum `-k` is the complex conjugate of the plane wave of
`k`, at every event `x`. So the real part of a plane wave of `k` is a superposition of the plane
waves of `k` and `-k`. -/
lemma planeWave_neg (k : Lorentz.Vector d) (x : SpaceTime d) :
    planeWave ℏ (-k) x = starRingEnd ℂ (planeWave ℏ k x) := by
  rw [planeWave_def, planeWave_def, ← Complex.exp_conj, map_neg, _root_.neg_apply, map_mul,
    Complex.conj_I, map_neg, Complex.conj_ofReal, neg_div, Complex.ofReal_neg, neg_neg, neg_mul_neg]

/-- The plane wave of the four-momentum `k` at the reflected event `-x` is the complex conjugate of
the plane wave at `x`. -/
lemma planeWave_apply_neg (k : Lorentz.Vector d) (x : SpaceTime d) :
    planeWave ℏ k (-x) = starRingEnd ℂ (planeWave ℏ k x) := by
  rw [← planeWave_neg, planeWave_def, planeWave_def, map_neg, map_neg, _root_.neg_apply]

/-- A plane wave is a pure phase: its modulus is one at every event `x`, for every four-momentum
`k`. -/
@[simp]
lemma norm_planeWave (k : Lorentz.Vector d) (x : SpaceTime d) : ‖planeWave ℏ k x‖ = 1 := by
  rw [planeWave_def, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- At a fixed event `x`, the plane wave depends continuously on the four-momentum. So plane
waves can be superposed by integrating over momenta. -/
lemma continuous_planeWave_momentum (x : SpaceTime d) :
    Continuous fun k : Lorentz.Vector d => planeWave ℏ k x := by
  simp only [planeWave_def]
  fun_prop

/-- At an event `x` of time component zero, the plane wave of the four-momentum `k` is the
spatial wave `exp(i k⃗ · x⃗ / ℏ)`. Here `k⃗` is the spatial momentum, `x⃗` the position and `ℏ` the
reduced Planck constant. So the plane waves at one instant are the Fourier modes in space. -/
lemma planeWave_of_timeComponent_eq_zero (k : Lorentz.Vector d) {x : SpaceTime d}
    (hx : x.timeComponent = 0) :
    planeWave ℏ k x =
      Complex.exp ((inner ℝ k.spatialPart x.spatialPart / ℏ : ℝ) * Complex.I) := by
  rw [planeWave_def, minkowskiProduct_eq_timeComponent_spatialPart, hx, mul_zero, zero_sub,
    neg_div, Complex.ofReal_neg, neg_neg]

/-- The plane waves at time zero give the kernel of the spatial Fourier transform. Let `w` be a
spatial vector. The reduced Planck constant `ℏ` must be nonzero. Take the event of time component
zero at the position `-(2 π ℏ) w`. There the plane wave of every four-momentum `k` is
`exp(-2 π I k⃗ · w)`. Here `k⃗` is the spatial momentum and `I` the imaginary unit. So the field of
a superposition of plane waves at time zero is a Fourier transform in the spatial momentum. -/
lemma exists_timeComponent_eq_zero_forall_planeWave_eq (hℏ : ℏ ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ x : SpaceTime d, x.timeComponent = 0 ∧ ∀ k : Lorentz.Vector d,
      planeWave ℏ k x = Complex.exp (↑(-2 * Real.pi * inner ℝ k.spatialPart w) * Complex.I) := by
  refine ⟨⟨Sum.elim 0 fun i => -(2 * Real.pi * ℏ) * w i⟩, rfl, fun k => ?_⟩
  have hs : (Lorentz.Vector.spatialPart ⟨Sum.elim 0 fun i => -(2 * Real.pi * ℏ) * w i⟩ :
      EuclideanSpace ℝ (Fin d)) = (-(2 * Real.pi * ℏ)) • w := by
    ext i
    simp
  rw [planeWave_of_timeComponent_eq_zero ℏ k rfl, hs, inner_smul_right]
  congr 3
  field_simp

/-- The real wave `Re(a exp(-i ⟪k, x⟫ₘ / ℏ))`, with a complex amplitude `a`, vanishes at every
event `x` only if the amplitude is zero. This needs a nonzero four-momentum `k` and a nonzero
reduced Planck constant `ℏ`. Then the phase of the plane wave takes every value, so both the real
and the imaginary part of `a` show up in the real wave. For `k = 0` the plane wave is `1`, and a
purely imaginary amplitude gives the zero real wave. -/
lemma forall_re_mul_planeWave_eq_zero_iff (hℏ : ℏ ≠ 0) {k : Lorentz.Vector d} (hk : k ≠ 0)
    (a : ℂ) : (∀ x, (a * planeWave ℏ k x).re = 0) ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h x => by simp [h]⟩
  obtain ⟨q, hq⟩ : ∃ q : Lorentz.Vector d, ⟪k, q⟫ₘ ≠ 0 := by
    by_contra hne
    exact hk ((minkowskiProduct_eq_zero_forall_iff k).mp (by simpa using hne))
  have h₀ := h 0
  have h₁ := h ((ℏ * (Real.pi / 2) / ⟪k, q⟫ₘ) • q)
  simp only [planeWave_def, map_zero, zero_div, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at h₀
  have e : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [planeWave_def, map_smul, smul_eq_mul, div_mul_cancel₀ _ hq, mul_div_cancel_left₀ _ hℏ,
    e] at h₁
  simp only [mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg] at h₁
  exact Complex.ext h₀ h₁

/-!

## B. Translations and Lorentz transformations

-/

/-- Moving the event by the spacetime translation `a` multiplies the plane wave of the
four-momentum `k` by the constant phase `planeWave ℏ k a`. So a plane wave is an eigenfunction of
every spacetime translation. -/
lemma planeWave_add (k : Lorentz.Vector d) (x a : SpaceTime d) :
    planeWave ℏ k (x + a) = planeWave ℏ k x * planeWave ℏ k a := by
  simp only [planeWave_def, ← Complex.exp_add, map_add, add_div, neg_add, Complex.ofReal_add,
    add_mul]

/-- Moving the event back by the spacetime translation `a` divides the plane wave of the
four-momentum `k` by the phase `planeWave ℏ k a`. -/
lemma planeWave_sub (k : Lorentz.Vector d) (x a : SpaceTime d) :
    planeWave ℏ k (x - a) = planeWave ℏ k x * (planeWave ℏ k a)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (show planeWave ℏ k a ≠ 0 from Complex.exp_ne_zero _),
    ← planeWave_add, sub_add_cancel]

/-- Lorentz invariance of the plane wave: transforming both the four-momentum and the event by
the same Lorentz transformation `Λ` does not change it. This is the Lorentz invariance of the
Minkowski product. -/
@[simp]
lemma planeWave_lorentzGroup_smul (Λ : LorentzGroup d) (k : Lorentz.Vector d) (x : SpaceTime d) :
    planeWave ℏ (Λ • k) (Λ • x) = planeWave ℏ k x := by
  rw [planeWave_def, planeWave_def, minkowskiProduct_invariant]

/-!

## C. Derivatives and the Klein–Gordon equation

-/

/-- The plane wave is differentiable, with derivative `-i/ℏ` times the plane wave times the
Minkowski product with the four-momentum. -/
lemma hasFDerivAt_planeWave (k : Lorentz.Vector d) (x : SpaceTime d) :
    HasFDerivAt (planeWave ℏ k)
      (planeWave ℏ k x • (-(Complex.I / ℏ)) • (Complex.ofRealCLM.comp (minkowskiProduct k)))
      x := by
  have hL : ∀ y : SpaceTime d, -(⟪k, y⟫ₘ / ℏ : ℝ) * Complex.I =
      ((-(Complex.I / ℏ)) • (Complex.ofRealCLM.comp (minkowskiProduct k))) y := by
    intro y
    simp only [Complex.ofReal_div, neg_mul, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, neg_inj]
    ring
  have h := ((-(Complex.I / ℏ)) • (Complex.ofRealCLM.comp
    (minkowskiProduct (d := d) k))).hasFDerivAt (x := x) |>.cexp
  simp only [← hL] at h
  exact h

/-- The plane wave is differentiable at every event. -/
lemma differentiable_planeWave (k : Lorentz.Vector d) : Differentiable ℝ (planeWave ℏ k) :=
  fun x => (hasFDerivAt_planeWave ℏ k x).differentiableAt

/-- The derivative of the plane wave along the coordinate `μ` is `-i/ℏ` times the covariant
component `minkowskiMatrix μ μ * k μ` of its four-momentum `k`, times the plane wave. So a plane
wave is an eigenfunction of each momentum operator `i ℏ ∂_ μ`, with eigenvalue the covariant
component of its four-momentum. -/
lemma deriv_planeWave (μ : Fin 1 ⊕ Fin d) (k : Lorentz.Vector d) :
    ∂_ μ (planeWave ℏ k) =
      (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * k μ : ℝ)) • planeWave ℏ k := by
  funext x
  rw [deriv_eq, (hasFDerivAt_planeWave ℏ k x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, minkowskiProduct_basis_right,
    Complex.ofRealCLM_apply, Complex.ofReal_mul, smul_eq_mul, neg_mul, mul_neg, Pi.smul_apply,
    neg_inj]
  ring

/-- The second derivative of the plane wave of the four-momentum `k` along the coordinate `μ` is
`-(k μ / ℏ)²` times the plane wave, where `k μ` is the `μ` component of the four-momentum. -/
lemma deriv_deriv_planeWave (μ : Fin 1 ⊕ Fin d) (k : Lorentz.Vector d) :
    ∂_ μ (∂_ μ (planeWave ℏ k)) = (-((k μ / ℏ) ^ 2 : ℝ) : ℂ) • planeWave ℏ k := by
  rw [deriv_planeWave, deriv_const_smul _ _ (differentiable_planeWave ℏ k), deriv_planeWave,
    smul_smul]
  have hη : (minkowskiMatrix μ μ : ℂ) * minkowskiMatrix μ μ = 1 := by
    exact_mod_cast minkowskiMatrix.η_apply_mul_η_apply_diag μ
  congr 1
  push_cast
  linear_combination (-(k μ : ℂ) ^ 2 / ℏ ^ 2) * hη + ((minkowskiMatrix μ μ : ℂ) ^ 2 *
    (k μ : ℂ) ^ 2 / ℏ ^ 2) * Complex.I_sq

/-- The derivative of the real part of a complex amplitude `a` times a plane wave,
`Re(a exp(-i ⟪k, x⟫ₘ / ℏ))`. Here `x` is the event, `k` the four-momentum and `ℏ` the reduced
Planck constant. Such real parts are the components of real classical waves. Along the coordinate
`μ` the derivative has the same form. Only `a` is multiplied by `-i/ℏ` times the covariant
component `minkowskiMatrix μ μ * k μ` of the four-momentum. -/
lemma deriv_re_mul_planeWave (μ : Fin 1 ⊕ Fin d) (a : ℂ) (k : Lorentz.Vector d) :
    ∂_ μ (fun x => (a * planeWave ℏ k x).re) = fun x =>
      (-(Complex.I / ℏ) * (minkowskiMatrix μ μ * k μ : ℝ) * a * planeWave ℏ k x).re := by
  have h : (fun x => (a * planeWave ℏ k x).re) = Complex.reCLM ∘ (a • planeWave ℏ k) := rfl
  rw [h, deriv_clm_comp _ _ ((differentiable_planeWave ℏ k).const_smul a),
    deriv_const_smul _ _ (differentiable_planeWave ℏ k), deriv_planeWave]
  funext x
  simp only [Function.comp_apply, Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- The plane wave is a smooth field on spacetime. -/
lemma contDiff_planeWave (k : Lorentz.Vector d) : ContDiff ℝ ⊤ (planeWave ℏ k) := by
  rw [show planeWave ℏ k = fun x => Complex.exp (-(⟪k, x⟫ₘ / ℏ : ℝ) * Complex.I) from
    funext (planeWave_def ℏ k)]
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

/-- The plane wave solves the Klein–Gordon equation. The d'Alembertian sends the plane wave of
the four-momentum `k` to `-⟪k, k⟫ₘ / ℏ²` times the plane wave. For a four-momentum on a mass
shell, `⟪k, k⟫ₘ` is the square of the product of the mass and the speed of light. -/
lemma dAlembertian_planeWave (k : Lorentz.Vector d) :
    dAlembertian (planeWave ℏ k) = (-(⟪k, k⟫ₘ / ℏ ^ 2)) • planeWave ℏ k := by
  funext x
  simp only [dAlembertian_apply, deriv_deriv_planeWave, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, ← mul_assoc, ← Finset.sum_mul, minkowskiProduct_toCoord_minkowskiMatrix,
    Finset.sum_div, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  ring

/-- A finite superposition of plane waves solves the Klein–Gordon equation, if all its
four-momenta have the same square. The amplitudes are `a i` and the four-momenta `k i`, with
`⟪k i, k i⟫ₘ = M`. The d'Alembertian sends the superposition to `-M / ℏ²` times itself. -/
lemma dAlembertian_sum_planeWave {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (k : ι → Lorentz.Vector d) {M : ℝ} (hk : ∀ i ∈ s, ⟪k i, k i⟫ₘ = M) :
    dAlembertian (∑ i ∈ s, a i • planeWave ℏ (k i)) =
      (-(M / ℏ ^ 2)) • ∑ i ∈ s, a i • planeWave ℏ (k i) := by
  have hc (i : ι) : ContDiff ℝ 2 (planeWave ℏ (k i)) :=
    (contDiff_planeWave ℏ (k i)).of_le le_top
  rw [dAlembertian_finset_sum (f := fun i => a i • planeWave ℏ (k i)) s
    fun i _ => (hc i).const_smul (a i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dAlembertian_const_smul (a i) (hc i), dAlembertian_planeWave, hk i hi, smul_comm]

/-!

## D. Plane waves of different four-momenta are independent

-/

/-- The plane wave determines its four-momentum, for a nonzero reduced Planck constant `ℏ`. At
the origin, each derivative of the plane wave is `-i/ℏ` times a covariant component of the
four-momentum, by `deriv_planeWave`. -/
lemma planeWave_injective (hℏ : ℏ ≠ 0) : Function.Injective (planeWave (d := d) ℏ) := by
  intro k k' h
  ext μ
  have h₁ := congrFun (deriv_planeWave ℏ μ k) 0
  rw [h, deriv_planeWave] at h₁
  have h₀ : planeWave ℏ k' 0 = 1 := by simp [planeWave_def]
  have hη : minkowskiMatrix μ μ ≠ 0 := by
    intro h0
    simpa [h0] using minkowskiMatrix.η_apply_mul_η_apply_diag μ
  have hI : -(Complex.I / ℏ) ≠ 0 := by simp [hℏ, Complex.I_ne_zero]
  simp only [Pi.smul_apply, smul_eq_mul, h₀, mul_one] at h₁
  exact (mul_left_cancel₀ hη (by exact_mod_cast mul_left_cancel₀ hI h₁)).symm

/-- Plane waves of different four-momenta are linearly independent, for a nonzero reduced Planck
constant `ℏ`. So a finite superposition of plane waves vanishes everywhere only if every amplitude
is zero. A translation of the event multiplies each plane wave by a phase, by `planeWave_add`. So
the plane waves are characters of the translation group. Distinct characters are linearly
independent, by Mathlib's `linearIndependent_monoidHom`. -/
lemma linearIndependent_planeWave (hℏ : ℏ ≠ 0) :
    LinearIndependent ℂ (planeWave (d := d) ℏ) := by
  let χ : Lorentz.Vector d → Multiplicative (SpaceTime d) →* ℂ := fun k =>
    { toFun := fun x => planeWave ℏ k x.toAdd
      map_one' := by simp [planeWave_def]
      map_mul' := fun x y => planeWave_add ℏ k x.toAdd y.toAdd }
  have hχ : Function.Injective χ := fun k k' h =>
    planeWave_injective ℏ hℏ (funext fun x => DFunLike.congr_fun h (Multiplicative.ofAdd x))
  exact ((linearIndependent_monoidHom _ ℂ).comp χ hχ).map'
    (LinearMap.funLeft ℂ ℂ Multiplicative.ofAdd)
    (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _
      Multiplicative.ofAdd.surjective))

/-- A finite superposition of plane waves of different four-momenta `k i` vanishes at every event
only if every amplitude `v i` is zero. Here `ℏ` is the nonzero reduced Planck constant. The
amplitudes lie in any complex vector space, for example the Dirac spinors. Applying a linear
functional `f` to the amplitudes gives a vanishing scalar superposition with amplitudes `f (v i)`.
By `linearIndependent_planeWave` these are all zero, so each `v i` is zero. -/
lemma forall_sum_planeWave_smul_eq_zero_iff (hℏ : ℏ ≠ 0) {ι V : Type*} [AddCommGroup V]
    [Module ℂ V] (s : Finset ι) {k : ι → Lorentz.Vector d} (hk : Function.Injective k)
    (v : ι → V) : (∀ x, ∑ i ∈ s, planeWave ℏ (k i) x • v i = 0) ↔ ∀ i ∈ s, v i = 0 := by
  refine ⟨fun h i hi => ?_,
    fun h x => Finset.sum_eq_zero fun i hi => by rw [h i hi, _root_.smul_zero]⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (v i)).mp fun f => ?_
  have hf : ∑ j ∈ s, f (v j) • planeWave ℏ (k j) = 0 := by
    funext x
    simpa [Finset.sum_apply, mul_comm] using congrArg f (h x)
  exact linearIndependent_iff'.mp ((linearIndependent_planeWave ℏ hℏ).comp k hk) s _ hf i hi

/-- A real superposition of plane waves, the real part of `∑ i ∈ s, a i * planeWave ℏ (k i) x`,
vanishes at every event `x` only if every complex amplitude `a i` is zero. This needs a nonzero
reduced Planck constant `ℏ`. It also needs different four-momenta `k i`. No four-momentum `k i`
may be minus any `k j`, the same `k i` included. So in particular none is zero.
The real part is half the sum with its complex conjugate. The conjugate of the plane wave of
`k i` is the plane wave of `-k i` (`planeWave_neg`), with the conjugate amplitude. All the
four-momenta `k i` and `-k j` are different. So the amplitudes vanish by
`forall_sum_planeWave_smul_eq_zero_iff`. For example, positive-energy four-momenta satisfy the
condition. -/
lemma forall_re_sum_mul_planeWave_eq_zero_iff (hℏ : ℏ ≠ 0) {ι : Type*} (s : Finset ι)
    {k : ι → Lorentz.Vector d} (hk : Function.Injective k) (hneg : ∀ i j, k i ≠ -k j)
    (a : ι → ℂ) : (∀ x, (∑ i ∈ s, a i * planeWave ℏ (k i) x).re = 0) ↔ ∀ i ∈ s, a i = 0 := by
  refine ⟨fun h => ?_, fun h x => by rw [Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul],
    Complex.zero_re]⟩
  have h' := (forall_sum_planeWave_smul_eq_zero_iff ℏ hℏ (s.disjSum s)
    (hk.sumElim (neg_injective.comp hk) hneg) (Sum.elim a fun i => starRingEnd ℂ (a i))).mp
    fun x => by
      rw [Finset.sum_disjSum]
      calc _ = (∑ i ∈ s, a i * planeWave ℏ (k i) x) +
            starRingEnd ℂ (∑ i ∈ s, a i * planeWave ℏ (k i) x) := by
            simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, smul_eq_mul, planeWave_neg,
              map_sum, map_mul, mul_comm]
        _ = 0 := by rw [Complex.add_conj, h x, mul_zero, Complex.ofReal_zero]
  exact fun i hi => h' (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi)

end SpaceTime
