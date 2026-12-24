/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# The plane-wave expansion of a photon wave function

## i. Overview

A one-particle state of a photon of definite helicity is a complex wave function `ψ` on the orbit
of a reference four-momentum. Here the reference is `masslessMomentum c E 2`. This is the
four-momentum of a photon of energy `E` moving along the z axis. Here `c` is the speed of light.
The orbit is the positive-energy light cone. The universal cover of the proper orthochronous
Poincaré group, `Lorentz.ISL2C`, acts on such wave functions by the induced representation
`Lorentz.ISL2C.inducedRepresentation`. Its little group acts by the helicity representation
`Lorentz.Vector.helicityRepresentation`.

To see the photon in spacetime, each value `ψ k` is turned into a classical plane wave of the
electromagnetic potential with four-momentum `k`. Write `e_x` and `e_y` for the spatial basis
vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)`. Write `i` for the imaginary unit
`Complex.I`. At the reference momentum, the polarization is the circular polarization
`e_x + i s e_y`, with class `Lorentz.Vector.circularPolarization c E s`. The sign `s = ± 1` is the
helicity sign. A rotation by the angle `θ` about the z axis multiplies this polarization by the
phase `exp(-i s θ)`. In the usual convention a state of helicity `λ` is multiplied by
`exp(-i λ θ)`, so this polarization has helicity `s`. The helicity representation
`Lorentz.Vector.helicityRepresentation` with label `n` multiplies by `exp(i n θ / 2)`. So its
label is minus twice the helicity. The circular polarization therefore carries the helicity
representation with label `n = -2 s`.

The standard Lorentz transformation `L k` takes the reference momentum to `k`. It carries `e_x`
and `e_y` to the polarizations `L k e_x` and `L k e_y` at `k`. The real potential of the complex
polarization `L k (e_x + i s e_y)` with amplitude `ψ k` is the sum of two harmonic waves,
`ElectromagneticPotential.harmonicWave`:

  `harmonicWave ℏ k (ψ k) (L k e_x) + harmonicWave ℏ k (i s ψ k) (L k e_y)`.

Here `L k e_x` is the Lorentz transformation of `L k` applied to `e_x`. `ℏ` is the reduced Planck
constant. The superposition of these waves over the orbit is the plane-wave expansion
`ElectromagneticPotential.planeWaveExpansion ℏ L s ψ`.

We prove the following facts about it:

- it obeys the superposition principle, for wave functions that are nonzero at only finitely many
  momenta;
- real multiples of any wave function give the same multiples of the potential. The potential is
  real, so it is only real-linear in the wave function;
- each component of the potential is the real part of a superposition of plane waves. The
  amplitude at `k` is `ψ k` times the component of the complex polarization `L k (e_x + i s e_y)`;
- for a wave function concentrated at the reference momentum, with the standard transformation
  there the identity, it is the circularly polarized wave along the z axis;
- it is a smooth potential, for a wave function that is nonzero at only finitely many momenta;
- it solves Maxwell's equations in vacuum, for such a wave function, because the polarizations
  `L k e_x` and `L k e_y` satisfy the Lorenz condition at `k`
  (`Lorentz.ISL2C.StandardLorentzTransformation.minkowskiProduct_toLorentzGroup_smul`);
- it is compatible with translations: translating the wave function by `a` through the induced
  representation translates the potential by `a`;
- its field strength is Poincaré covariant, when the wave function transforms by the induced
  representation of the helicity representation with label `-2 s`;
- for a positive energy `E`, it determines the wave function, if the wave function is nonzero at
  only finitely many momenta. The real part of the plane wave of `k` also contains the plane
  wave of `-k`. The momenta of the orbit have positive energy, so `-k` is never on the orbit, and
  the two parts cannot cancel;
- for a positive energy `E`, even its field strength determines such a wave function. Each
  polarization `L k e_x` has Minkowski square `-1`, so it is not a pure gauge mode, and its wave
  has a nonzero field strength. So two wave functions whose expansions differ by a gauge
  transformation are equal.

So the plane-wave expansion turns photon wave functions into solutions of Maxwell's equations. This
is the photon analogue of the spin-zero expansion `Lorentz.ISL2C.planeWaveExpansion` and the
spin-1/2 expansion `Fermion.Dirac.planeWaveExpansion`. Their Lorentz covariance is exact. For the
photon, a Lorentz transformation acts on the polarizations at each momentum by the Wigner
element, an element of the little group. This multiplies the circular polarization by a power of
the helicity phase, which the helicity representation accounts for. The helicity phase
(`Lorentz.Vector.helicityPhase`) of a little-group element is the unit complex number `w` such that
the element is a null rotation times the axial rotation of `w`. The axial rotation turns the x-y
plane by the angle of `w ^ 2` about the direction of motion. The Wigner element also adds
multiples of the four-momentum to the polarizations, that is, gauge modes. So the potential is
covariant only up to a gauge transformation, and its field strength is covariant.

The superposition is the finite sum `∑ᶠ`, which is zero by convention when the wave function is
nonzero at infinitely many momenta. The general superposition is an integral with the
Lorentz-invariant measure on the light cone, a later step.

## ii. Key results

- `ElectromagneticPotential.planeWaveExpansion` : the plane-wave expansion of a photon wave
  function of definite helicity.
- `ElectromagneticPotential.planeWaveExpansion_add` : the superposition principle.
- `ElectromagneticPotential.planeWaveExpansion_apply_apply` : each component of the expansion is
  the real part of a superposition of plane waves.
- `ElectromagneticPotential.planeWaveExpansion_eq_harmonicWave_add_of_forall_ne_eq_zero` : at
  the reference momentum, the expansion is the circularly polarized wave along the z axis.
- `ElectromagneticPotential.contDiff_planeWaveExpansion` : the expansion is a smooth potential.
- `ElectromagneticPotential.isExtrema_planeWaveExpansion` : the expansion solves Maxwell's
  equations in vacuum.
- `ElectromagneticPotential.planeWaveExpansion_inducedRepresentation_ofTranslation_apply` :
  translations of the wave function translate the potential.
- `ElectromagneticPotential.toFieldStrength_planeWaveExpansion_inducedRepresentation_ofSL2C` :
  Lorentz covariance of the field strength.
- `ElectromagneticPotential.toFieldStrength_planeWaveExpansion_inducedRepresentation` :
  Poincaré covariance of the field strength.
- `ElectromagneticPotential.planeWaveExpansion_eq_zero_iff` : the expansion vanishes only for the
  zero wave function.
- `ElectromagneticPotential.planeWaveExpansion_inj` : the expansion determines the wave function.
- `ElectromagneticPotential.toFieldStrength_eval_planeWaveExpansion` : each component of the
  field strength is the real part of a superposition of plane waves.
- `ElectromagneticPotential.toFieldStrength_planeWaveExpansion_inj` : the field strength of the
  expansion determines the wave function.
- `ElectromagneticPotential.eq_of_planeWaveExpansion_eq_gaugeTransform` : wave functions whose
  expansions differ by a gauge transformation are equal.

## iii. Table of contents

- A. The plane-wave expansion
- B. The wave at the reference momentum
- C. Maxwell's equations
- D. Translations
- E. Lorentz and Poincaré transformations
- F. The wave function is determined by its potential
- G. The wave function is determined by its field strength

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the massless vector field: its polarizations satisfy the Lorenz
  condition and are defined up to the gauge modes `ϕ ∼ ϕ + p ϵ`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia, Electromagnetic wave equation, section Covariant form of the homogeneous wave
  equation, the wave equation for the four-potential in the Lorenz gauge.
  <https://en.wikipedia.org/wiki/Electromagnetic_wave_equation#Covariant_form_of_the_homogeneous_wave_equation>.
  [ref: wikipedia_electromagnetic_wave_equation]
* Wikipedia, Electromagnetic tensor, section Definition, the field strength as the
  antisymmetrized derivative of the four-potential.
  <https://en.wikipedia.org/wiki/Electromagnetic_tensor#Definition>.
  [ref: wikipedia_electromagnetic_tensor]
* Wikipedia, Gauge fixing, section Gauge freedom, the fields are unchanged by gauge
  transformations of the potential.
  <https://en.wikipedia.org/wiki/Gauge_fixing#Gauge_freedom>. [ref: wikipedia_gauge_fixing]

-/

@[expose] public section

namespace Electromagnetism.ElectromagneticPotential

open SpaceTime Lorentz Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The plane-wave expansion

-/

/-- The plane-wave expansion of the photon wave function `ψ` with helicity sign `s = ± 1`. The
wave function lives on the orbit of the reference momentum `masslessMomentum c E 2`. This is the
four-momentum of a photon of energy `E` moving along the z axis. Here `c` is the speed of light.
Write `e_x` and `e_y` for the spatial basis vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)`.
Write `i` for the imaginary unit `Complex.I`. The standard Lorentz transformation `L k` takes the
reference momentum to `k`. It carries the circular polarization `e_x + i s e_y` at the reference
momentum to a polarization at `k`. The term of `k` is the real potential of this complex
polarization with amplitude `ψ k`. It is the sum of two harmonic waves. The sum runs over the
momenta where `ψ` is not zero. It is zero by convention if there are infinitely many. Here `ℏ` is
the reduced Planck constant. -/
noncomputable def planeWaveExpansion (ℏ : ℝ)
    (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    ElectromagneticPotential 3 :=
  ∑ᶠ k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)),
    (harmonicWave ℏ (k : Lorentz.Vector 3) (ψ k) (toLorentzGroup (L k) • basis (Sum.inr 0)) +
      harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ k)
        (toLorentzGroup (L k) • basis (Sum.inr 1)))

variable (ℏ : ℝ) (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
  (s : ℤˣ)

/-- The plane-wave expansion is the superposition over the orbit of the real potentials of the
circular polarizations carried to each momentum by the standard Lorentz transformation. -/
lemma planeWaveExpansion_def
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    planeWaveExpansion ℏ L s ψ =
      ∑ᶠ k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)),
        (harmonicWave ℏ (k : Lorentz.Vector 3) (ψ k) (toLorentzGroup (L k) • basis (Sum.inr 0)) +
          harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ k)
            (toLorentzGroup (L k) • basis (Sum.inr 1))) := rfl

/-- If the wave function vanishes outside a finite set `t` of momenta, the plane-wave expansion is
the sum over `t`. -/
lemma planeWaveExpansion_eq_sum
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    {t : Finset (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
    (ht : Function.support ψ ⊆ t) :
    planeWaveExpansion ℏ L s ψ = ∑ k ∈ t,
      (harmonicWave ℏ (k : Lorentz.Vector 3) (ψ k) (toLorentzGroup (L k) • basis (Sum.inr 0)) +
        harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ k)
          (toLorentzGroup (L k) • basis (Sum.inr 1))) := by
  refine finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.mpr fun k hk => ?_)
  rw [Function.notMem_support.mp fun h => hk (ht h), mul_zero, harmonicWave_zero,
    harmonicWave_zero, add_zero]

/-- The superposition principle: the plane-wave expansion of the sum of two photon wave functions
is the sum of their expansions, for wave functions that are nonzero at only finitely many
momenta. -/
lemma planeWaveExpansion_add
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s (ψ + φ) = planeWaveExpansion ℏ L s ψ + planeWaveExpansion ℏ L s φ := by
  have hfin : ∀ χ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ,
      (Function.support χ).Finite → (Function.support fun k : MulAction.orbit (restricted 3)
        (masslessMomentum c E (2 : Fin 3)) =>
          harmonicWave ℏ (k : Lorentz.Vector 3) (χ k) (toLorentzGroup (L k) • basis (Sum.inr 0)) +
            harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * χ k)
              (toLorentzGroup (L k) • basis (Sum.inr 1))).Finite :=
    fun χ hχ => hχ.subset fun k hk h => Function.mem_support.mp hk (by
      simp only [h, mul_zero, harmonicWave_zero, add_zero])
  simp only [planeWaveExpansion_def, Pi.add_apply, mul_add, harmonicWave_add]
  rw [← finsum_add_distrib (hfin ψ hψ) (hfin φ hφ)]
  exact finsum_congr fun k => add_add_add_comm _ _ _ _

/-- Multiplying the photon wave function by the real number `r` multiplies its plane-wave
expansion by `r`. The expansion is a real potential, so it is only real-linear in the wave
function. Multiplying the wave function by `i` shifts the phase of each wave by a quarter period
instead. -/
lemma planeWaveExpansion_smul (r : ℝ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    planeWaveExpansion ℏ L s (r • ψ) = r • planeWaveExpansion ℏ L s ψ := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, planeWaveExpansion_def, planeWaveExpansion_def]
    refine (finsum_eq_zero_of_forall_eq_zero fun k => ?_).trans (by ext x μ; simp)
    rw [Pi.zero_apply, mul_zero, harmonicWave_zero, harmonicWave_zero, add_zero]
  let e : ElectromagneticPotential 3 ≃+ ElectromagneticPotential 3 :=
    { toFun A := r • A
      invFun A := r⁻¹ • A
      left_inv A := by ext x μ; simp [smul_smul, inv_mul_cancel₀ hr]
      right_inv A := by ext x μ; simp [smul_smul, mul_inv_cancel₀ hr]
      map_add' A B := by ext x μ; simp }
  rw [planeWaveExpansion_def, planeWaveExpansion_def]
  refine (finsum_congr fun k => ?_).trans (AddEquiv.map_finsum e _).symm
  rw [Pi.smul_apply, Complex.real_smul, mul_left_comm, harmonicWave_ofReal_mul,
    harmonicWave_ofReal_mul]
  ext x μ
  simp [e]

/-- The plane-wave expansion of the difference of two photon wave functions is the difference of
their expansions, for wave functions that are nonzero at only finitely many momenta. -/
lemma planeWaveExpansion_sub
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s (ψ - φ) = planeWaveExpansion ℏ L s ψ - planeWaveExpansion ℏ L s φ := by
  rw [sub_eq_add_neg ψ, ← neg_one_smul ℝ φ,
    planeWaveExpansion_add ℏ L s _ _ hψ (hφ.subset (Function.support_const_smul_subset _ _)),
    planeWaveExpansion_smul, sub_eq_add_neg]
  congr 1
  ext x μ
  simp

/-- The component `μ` of the plane-wave expansion at the event `x` is the real part of a
superposition of plane waves. Here the wave function vanishes outside a finite set `t` of
momenta. Write `e_x` and `e_y` for the spatial basis vectors `basis (Sum.inr 0)` and
`basis (Sum.inr 1)`. Write `i` for the imaginary unit `Complex.I`. The amplitude at the momentum
`k` is `ψ k` times the component `μ` of the complex polarization `L k (e_x + i s e_y)`. Here `L k`
is the standard Lorentz transformation, and `s = ± 1` the helicity sign. -/
lemma planeWaveExpansion_apply_apply
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    {t : Finset (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
    (ht : Function.support ψ ⊆ t) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveExpansion ℏ L s ψ x μ = (∑ k ∈ t, ψ k *
      ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
        (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ) *
      planeWave ℏ (k : Lorentz.Vector 3) x).re := by
  rw [planeWaveExpansion_eq_sum ℏ L s ψ ht, sum_apply, ← coordCLM_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordCLM_apply, add_apply, apply_add, harmonicWave_apply_apply, harmonicWave_apply_apply,
    ← Complex.add_re]
  congr 1
  ring

/-!

## B. The wave at the reference momentum

-/

/-- Let the wave function vanish at every momentum except the reference momentum
`masslessMomentum c E 2`. This is the four-momentum of a photon of energy `E` moving along the z
axis. Here `c` is the speed of light. Let the standard Lorentz transformation at the reference
momentum be the identity. Then the plane-wave expansion is the single circularly polarized wave of
momentum `masslessMomentum c E 2`. Its polarization is `e_x + i s e_y`. Its amplitude is the value
of the wave function at the reference momentum. Here `s = ± 1` is the helicity sign. The vectors
`e_x` and `e_y` are the spatial basis vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)`. `i` is
the imaginary unit `Complex.I`. -/
lemma planeWaveExpansion_eq_harmonicWave_add_of_forall_ne_eq_zero
    (hL : L (masslessMomentum c E (2 : Fin 3)) = 1)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : ∀ k, k ≠ ⟨_, MulAction.mem_orbit_self _⟩ → ψ k = 0) :
    planeWaveExpansion ℏ L s ψ =
      harmonicWave ℏ (masslessMomentum c E (2 : Fin 3)) (ψ ⟨_, MulAction.mem_orbit_self _⟩)
          (basis (Sum.inr 0)) +
        harmonicWave ℏ (masslessMomentum c E (2 : Fin 3))
          ((s : ℤ) * Complex.I * ψ ⟨_, MulAction.mem_orbit_self _⟩) (basis (Sum.inr 1)) := by
  rw [planeWaveExpansion_eq_sum ℏ L s ψ (t := {⟨_, MulAction.mem_orbit_self _⟩})
    (fun k hk => Finset.mem_singleton.mpr (by_contra fun h => hk (hψ k h))),
    Finset.sum_singleton, hL, map_one, one_smul, one_smul]

/-!

## C. Maxwell's equations

-/

/-- The plane-wave expansion is a smooth potential, for a wave function that is nonzero at only
finitely many momenta. -/
lemma contDiff_planeWaveExpansion (n : WithTop ℕ∞)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) :
    ContDiff ℝ n (planeWaveExpansion ℏ L s ψ) := by
  rw [planeWaveExpansion_eq_sum ℏ L s ψ (t := hψ.toFinset) (by rw [Set.Finite.coe_toFinset])]
  simp only [Finset.sum_add_distrib]
  exact (contDiff_sum_harmonicWave ℏ n _ _ _ _).add (contDiff_sum_harmonicWave ℏ n _ _ _ _)

/-- The plane-wave expansion solves Maxwell's equations in vacuum, for a wave function that is
nonzero at only finitely many momenta. Each momentum `k` of the orbit is null. The polarizations
carried to `k` by the standard Lorentz transformation satisfy the Lorenz condition at `k`, by
`minkowskiProduct_toLorentzGroup_smul`. So each term solves Maxwell's equations. The finite
superposition then solves them too, by `isExtrema_sum_harmonicWave`. Here `𝓕` is the free
space. -/
lemma isExtrema_planeWaveExpansion (𝓕 : FreeSpace)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) :
    IsExtrema 𝓕 (planeWaveExpansion ℏ L s ψ) 0 := by
  have hk (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
      ⟪(k : Lorentz.Vector 3), (k : Lorentz.Vector 3)⟫ₘ = 0 := by
    rw [minkowskiProduct_self_eq_of_mem_orbit k.2, minkowskiProduct_masslessMomentum_self]
  have hε (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) (i : Fin 2) :
      ⟪(k : Lorentz.Vector 3), toLorentzGroup (L k) • basis (Sum.inr i.castSucc)⟫ₘ = 0 := by
    rw [L.minkowskiProduct_toLorentzGroup_smul k.2]
    exact minkowskiProduct_masslessMomentum_basis_inr_of_ne (by fin_cases i <;> decide)
  have h := isExtrema_sum_harmonicWave ℏ 𝓕 (hψ.toFinset ×ˢ Finset.univ)
    (fun x => (x.1 : Lorentz.Vector 3)) (fun x => ![ψ x.1, (s : ℤ) * Complex.I * ψ x.1] x.2)
    (fun x => toLorentzGroup (L x.1) • basis (Sum.inr x.2.castSucc)) (fun x _ => hk x.1)
    (fun x _ => hε x.1 x.2)
  rw [Finset.sum_product] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
    Fin.castSucc_one] at h
  rwa [planeWaveExpansion_eq_sum ℏ L s ψ (t := hψ.toFinset) (by rw [Set.Finite.coe_toFinset])]

/-!

## D. Translations

-/

/-- Translations of the photon wave function translate its plane-wave expansion, for a wave
function that is nonzero at only finitely many momenta. The translation by `a` acts on the wave
function through the induced representation. Here `D` is any representation of the little group,
for example the helicity representation with label `-2 s`. The sign `s = ± 1` is the helicity sign.
The translation multiplies the wave function at `k` by the phase `exp(i ⟪k, a⟫ₘ / ℏ)`. Here `ℏ` is
the reduced Planck constant. The new expansion at the event `x` is the old one at `x - a`. -/
lemma planeWaveExpansion_inducedRepresentation_ofTranslation_apply
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ) x =
      planeWaveExpansion ℏ L s ψ (x - a) := by
  rw [planeWaveExpansion_eq_sum ℏ L s _ (t := hψ.toFinset)
      (by rw [ISL2C.support_inducedRepresentation_ofTranslation, Set.Finite.coe_toFinset]),
    planeWaveExpansion_eq_sum ℏ L s ψ (t := hψ.toFinset) (by rw [Set.Finite.coe_toFinset]),
    sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ISL2C.inducedRepresentation_ofTranslation_apply, smul_eq_mul,
    ← ISL2C.translationPhase_ofTranslation, ISL2C.coe_translationPhase_ofTranslation, add_apply,
    add_apply, harmonicWave_apply_sub, harmonicWave_apply_sub, mul_left_comm]

/-- Translations of the photon wave function translate the field strength of its plane-wave
expansion, for a wave function that is nonzero at only finitely many momenta. The translation by
`a` acts on the wave function through the induced representation of any representation `D` of the
little group. The field strength of the new expansion at the event `x` is the old one at
`x - a`. This is the field-strength form of
`planeWaveExpansion_inducedRepresentation_ofTranslation_apply`. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation_ofTranslation
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s
        (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ)).toFieldStrength x =
      (planeWaveExpansion ℏ L s ψ).toFieldStrength (x - a) := by
  rw [planeWaveExpansion_eq_sum ℏ L s _ (t := hψ.toFinset)
      (by rw [ISL2C.support_inducedRepresentation_ofTranslation, Set.Finite.coe_toFinset]),
    planeWaveExpansion_eq_sum ℏ L s ψ (t := hψ.toFinset) (by rw [Set.Finite.coe_toFinset]),
    toFieldStrength_sum _ _ (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _),
    toFieldStrength_sum _ _ (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toFieldStrength_add _ _ _ (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _),
    toFieldStrength_add _ _ _ (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _),
    toFieldStrength_harmonicWave_apply_sub, toFieldStrength_harmonicWave_apply_sub,
    ISL2C.inducedRepresentation_ofTranslation_apply, smul_eq_mul,
    ← ISL2C.translationPhase_ofTranslation, ISL2C.coe_translationPhase_ofTranslation, mul_left_comm]

/-!

## E. Lorentz and Poincaré transformations

The field strength, unlike the potential, is covariant. A general Poincaré transformation is a
translation after a pure Lorentz transformation, so the two parts are handled separately.

-/

/-- Lorentz covariance of the field strength of the plane-wave expansion, for a wave function
that is nonzero at only finitely many momenta. The Lorentz transformation given by the
`SL(2, ℂ)` matrix `A` acts on the wave function through the induced representation of the helicity
representation with label `-2 s`. Here `s = ± 1` is the helicity sign. The field strength of the
new expansion at the event `x` is the old field strength at `(toLorentzGroup A)⁻¹ • x`,
transformed as a tensor by `toLorentzGroup A`. The potential itself is covariant only up to a
gauge transformation. The Lorentz transformation acts on each polarization by the Wigner element,
an element of the little group. This multiplies the circular polarization by the power `-2 s` of
the helicity phase, as the helicity representation does. The helicity phase of a little-group
element is the unit complex number `w` such that the element is a null rotation times the axial
rotation of `w`. The axial rotation turns the x-y plane by the angle of `w ^ 2`. The Wigner element
also adds a multiple of the four-momentum, a gauge mode with no field strength. This step for a
single momentum is `toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul`. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation_ofSL2C (hE : E ≠ 0)
    (A : SL(2, ℂ)) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ)).toFieldStrength x =
      toLorentzGroup A •
        (planeWaveExpansion ℏ L s ψ).toFieldStrength ((toLorentzGroup A)⁻¹ • x) := by
  classical
  let e : Equiv.Perm (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :=
    MulAction.toPerm (toRestrictedLorentzGroup A)
  have he (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
      ((e k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
        Lorentz.Vector 3) = toLorentzGroup A • (k : Lorentz.Vector 3) := by
    rw [MulAction.toPerm_apply, MulAction.orbit.coe_smul, Subgroup.smul_def,
      coe_toRestrictedLorentzGroup]
  have ht : Function.support (ISL2C.inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ) ⊆
      hψ.toFinset.map e.toEmbedding := by
    rw [ISL2C.support_inducedRepresentation, Finset.coe_map, Equiv.coe_toEmbedding,
      Set.Finite.coe_toFinset]
    exact fun k hk => ⟨_, hk, by rw [MulAction.toPerm_apply, ISL2C.lorentz_inv,
      ISL2C.lorentz_ofSL2C, map_inv, smul_inv_smul]⟩
  rw [← toFieldStrength_equivariant _ _
      ((contDiff_planeWaveExpansion ℏ L s 1 ψ hψ).differentiable one_ne_zero),
    planeWaveExpansion_eq_sum ℏ L s _ ht,
    planeWaveExpansion_eq_sum ℏ L s ψ (t := hψ.toFinset) (by rw [Set.Finite.coe_toFinset]),
    Finset.sum_map, Finset.smul_sum]
  simp only [lorentzGroup_smul_harmonicWave_add_harmonicWave]
  rw [toFieldStrength_sum _ _ (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _),
    toFieldStrength_sum _ _ (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hW := L.wignerElement_mem_comap_stabilizer (ISL2C.ofSL2C A) k.2
  have hL (v : Lorentz.Vector 3) := ISL2C.toLorentzGroup_lorentz_smul_toLorentzGroup_smul L
    (ISL2C.ofSL2C A) k v
  rw [ISL2C.momentumAction_smul, ISL2C.lorentz_ofSL2C, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, ← he] at hL
  have hk : toRestrictedLorentzGroup A⁻¹ • e k = k := by
    rw [map_inv, MulAction.toPerm_apply, inv_smul_smul]
  have hk' : toRestrictedLorentzGroup A⁻¹ •
      ((e k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
        Lorentz.Vector 3) = k := congrArg Subtype.val hk
  simp only [Equiv.coe_toEmbedding, ISL2C.inducedRepresentation_ofSL2C_apply, hk, hk',
    helicityRepresentation_apply]
  rw [hL, hL, ← he, toFieldStrength_harmonicWave_add_harmonicWave_toLorentzGroup_smul ℏ hE _
    ⟨_, hW⟩ (L.toLorentzGroup_smul_eq (e k).2)]

/-- Poincaré covariance of the field strength of the plane-wave expansion, for a wave function
that is nonzero at only finitely many momenta. The Poincaré transformation `g` acts on the wave
function through the induced representation of the helicity representation with label `-2 s`.
Here `s = ± 1` is the helicity sign. The field strength of the new expansion at the event `x` is
the old field strength at `g⁻¹ • x`, transformed as a tensor by the Lorentz part of `g`. So the
photon wave functions of helicity `s` give electromagnetic field strengths that transform as tensor
fields under the Poincaré group.
The transformation is a translation after a pure Lorentz transformation, and each part is handled
on its own. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation (hE : E ≠ 0) (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) g ψ)).toFieldStrength x =
      toLorentzGroup g.lorentz • (planeWaveExpansion ℏ L s ψ).toFieldStrength (g⁻¹ • x) := by
  conv_lhs => rw [← ISL2C.ofTranslation_mul_ofSL2C g, map_mul, mul_apply_eq_comp]
  rw [toFieldStrength_planeWaveExpansion_inducedRepresentation_ofTranslation _ _ _ _ _ _
      (ISL2C.finite_support_inducedRepresentation ℏ L _ _ hψ),
    toFieldStrength_planeWaveExpansion_inducedRepresentation_ofSL2C _ _ _ hE _ _ hψ,
    ISL2C.smul_def, ISL2C.lorentz_inv, ISL2C.translation_inv, map_inv, smul_sub, sub_eq_add_neg]

/-!

## F. The wave function is determined by its potential

-/

/-- The plane-wave expansion of a photon wave function `ψ` vanishes only if `ψ` is zero. This
holds for wave functions that are nonzero at only finitely many momenta. It needs a positive energy
`E` of the reference momentum and a nonzero reduced Planck constant `ℏ`.

Write `e_x` and `e_y` for the spatial basis vectors `basis (Sum.inr 0)` and
`basis (Sum.inr 1)`. Write `i` for the imaginary unit. Here `L k` is the standard Lorentz
transformation to the momentum `k`, and `s = ± 1` the helicity sign. Each component `μ` of the
potential is the real part of a superposition of plane waves
(`planeWaveExpansion_apply_apply`). The amplitude at `k` is `ψ k` times the component `μ` of the
complex polarization `L k (e_x + i s e_y)`. The momenta of the orbit have positive energy. So no
momentum of the orbit is minus another one, or minus itself
(`Lorentz.Vector.ne_neg_of_mem_orbit_masslessMomentum`). So each amplitude vanishes, by
`forall_re_sum_mul_planeWave_eq_zero_iff`. The vector `L k e_x` is a nonzero real four-vector.
So for some component `μ` the complex polarization has a nonzero real part. So `ψ k = 0`. -/
lemma planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) : planeWaveExpansion ℏ L s ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => ?_⟩
  · obtain ⟨μ, hμ⟩ : ∃ μ, (toLorentzGroup (L k) • basis (Sum.inr (0 : Fin 3))) μ ≠ 0 := by
      by_contra! h0
      have h1 := congrArg (· (Sum.inr (0 : Fin 3))) (MulAction.injective (toLorentzGroup (L k))
        ((ext_of_apply h0).trans (Lorentz.Vector.smul_zero _).symm))
      simp [basis_apply] at h1
    have hc := (forall_re_sum_mul_planeWave_eq_zero_iff ℏ hℏ hψ.toFinset Subtype.val_injective
      (fun k k' => ne_neg_of_mem_orbit_masslessMomentum hE (2 : Fin 3) k.2 k'.2)
      fun k => ψ k * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
        (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ)).mp fun x => by
      rw [← planeWaveExpansion_apply_apply ℏ L s ψ (by rw [Set.Finite.coe_toFinset]), h,
        zero_apply, Lorentz.Vector.zero_apply]
    by_cases hk : k ∈ hψ.toFinset
    · refine (mul_eq_zero.mp (hc k hk)).resolve_right fun h0 => hμ ?_
      simpa using congrArg Complex.re h0
    · simpa using hk
  · ext x μ
    simp [planeWaveExpansion_def, h, harmonicWave_zero]

/-- A photon wave function is determined by its plane-wave expansion. Two wave functions with the
same expansion are equal. This holds for wave functions that are nonzero at only finitely many
momenta, a positive energy `E` of the reference momentum and a nonzero reduced Planck constant
`ℏ`. So the one-particle states of definite helicity embed into the real solutions of Maxwell's
equations in vacuum. -/
lemma planeWaveExpansion_inj (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s ψ = planeWaveExpansion ℏ L s φ ↔ ψ = φ := by
  rw [← sub_eq_zero, ← planeWaveExpansion_sub ℏ L s ψ φ hψ hφ]
  exact (planeWaveExpansion_eq_zero_iff ℏ L s hℏ hE (ψ - φ)
    ((hψ.union hφ).subset (Function.support_sub ψ φ))).trans sub_eq_zero

/-!

## G. The wave function is determined by its field strength

The potential is not observable: a gauge transformation changes it without changing the physics.
The field strength is gauge invariant. Here we show that it still determines the wave function.

-/

open TensorSpecies.Tensor (toScalar)

/-- The component `μ ν` of the field strength of the plane-wave expansion at the event `x` is the
real part of a superposition of plane waves. Here the photon wave function `ψ` vanishes outside a
finite set `t` of momenta. Write `e_x` and `e_y` for the spatial basis vectors
`basis (Sum.inr 0)` and `basis (Sum.inr 1)`. Write `i` for the imaginary unit `Complex.I`.
Write `ε` for the complex polarization `L k (e_x + i s e_y)` at the momentum `k`. Here `L k` is
the standard Lorentz transformation, and `s = ± 1` the helicity sign. The amplitude at `k` is
`-(i/ℏ) ψ k` times `k μ * ε ν - k ν * ε μ`. Here `ℏ` is the reduced Planck constant. -/
lemma toFieldStrength_eval_planeWaveExpansion
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    {t : Finset (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
    (ht : Function.support ψ ⊆ t) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {(planeWaveExpansion ℏ L s ψ).toFieldStrength x | [μ] [ν]}ᵀ =
      (∑ k ∈ t, -(Complex.I / ℏ) * ψ k *
        ((k : Lorentz.Vector 3) μ * ((toLorentzGroup (L k) • basis (Sum.inr 0)) ν +
            (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) ν) -
          (k : Lorentz.Vector 3) ν * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
            (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ)) *
        planeWave ℏ (k : Lorentz.Vector 3) x).re := by
  rw [planeWaveExpansion_eq_sum ℏ L s ψ ht, toFieldStrength_eval_sum _ _
    (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _), Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toFieldStrength_eval_add _ _ _ (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _), toFieldStrength_eval_harmonicWave,
    toFieldStrength_eval_harmonicWave, ← Complex.re_mul_ofReal, ← Complex.re_mul_ofReal,
    ← Complex.add_re]
  congr 1
  push_cast
  ring

/-- The field strength of the plane-wave expansion of a photon wave function `ψ` vanishes only if
`ψ` is zero. This holds for wave functions that are nonzero at only finitely many
momenta. It needs a positive energy `E` of the reference momentum and a nonzero reduced Planck
constant `ℏ`.

Each component of the field strength is the real part of a superposition of plane waves
(`toFieldStrength_eval_planeWaveExpansion`). No momentum of the orbit is minus another one, or
minus itself (`Lorentz.Vector.ne_neg_of_mem_orbit_masslessMomentum`). So each amplitude vanishes,
by `forall_re_sum_mul_planeWave_eq_zero_iff`. Write `e_x` for the spatial basis vector
`basis (Sum.inr 0)`. Write `L k` for the standard Lorentz transformation to the momentum `k`. The
polarization `L k e_x` is not a pure gauge mode at `k`
(`Lorentz.ISL2C.StandardLorentzTransformation.exists_apply_mul_toLorentzGroup_smul_ne`). So for
some components `μ ν` the amplitude has a nonzero factor besides `ψ k`. So `ψ k = 0`. -/
lemma toFieldStrength_planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) :
    (planeWaveExpansion ℏ L s ψ).toFieldStrength = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => ?_⟩
  · obtain ⟨μ, ν, hμν⟩ := L.exists_apply_mul_toLorentzGroup_smul_ne
      (masslessMomentum_ne_zero hE.ne' (2 : Fin 3)) (minkowskiProduct_masslessMomentum_self _)
      (minkowskiProduct_masslessMomentum_basis_inr_of_ne (by decide : (0 : Fin 3) ≠ 2))
      (by simp [basis_apply]) k.2
    have hc := (forall_re_sum_mul_planeWave_eq_zero_iff ℏ hℏ hψ.toFinset Subtype.val_injective
      (fun k k' => ne_neg_of_mem_orbit_masslessMomentum hE (2 : Fin 3) k.2 k'.2)
      fun k => -(Complex.I / ℏ) * ψ k *
        ((k : Lorentz.Vector 3) μ * ((toLorentzGroup (L k) • basis (Sum.inr 0)) ν +
            (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) ν) -
          (k : Lorentz.Vector 3) ν * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
            (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ))).mp fun x => by
      rw [← toFieldStrength_eval_planeWaveExpansion ℏ L s ψ (by rw [Set.Finite.coe_toFinset]), h,
        Pi.zero_apply]
      simp only [map_zero]
    by_cases hk : k ∈ hψ.toFinset
    · refine (mul_eq_zero.mp ((mul_eq_zero.mp (hc k hk)).resolve_right fun h0 => hμν ?_)
        ).resolve_left (by simp [hℏ])
      have h1 := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.zero_re] at h1
      linarith
    · simpa using hk
  · funext x
    rw [h, (planeWaveExpansion_eq_zero_iff ℏ L s hℏ hE 0 (by simp)).mpr rfl, toFieldStrength_zero,
      Pi.zero_apply]

/-- A photon wave function is determined by the field strength of its plane-wave expansion. Two
wave functions whose expansions have the same field strength are equal. This holds for wave
functions that are nonzero at only finitely many momenta, a positive energy `E` of the reference
momentum and a nonzero reduced Planck constant `ℏ`. The field strength is gauge invariant, so the
one-particle states of definite helicity embed into the physical, gauge-invariant solutions of
Maxwell's equations in vacuum. -/
lemma toFieldStrength_planeWaveExpansion_inj (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    (planeWaveExpansion ℏ L s ψ).toFieldStrength = (planeWaveExpansion ℏ L s φ).toFieldStrength ↔
      ψ = φ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hψφ : (Function.support (ψ - φ)).Finite := (hψ.union hφ).subset (Function.support_sub ψ φ)
  have hadd (x : SpaceTime 3) : (planeWaveExpansion ℏ L s ψ).toFieldStrength x =
      (planeWaveExpansion ℏ L s (ψ - φ)).toFieldStrength x +
        (planeWaveExpansion ℏ L s φ).toFieldStrength x := by
    rw [← toFieldStrength_add _ _ x
      ((contDiff_planeWaveExpansion ℏ L s 1 _ hψφ).differentiable one_ne_zero)
      ((contDiff_planeWaveExpansion ℏ L s 1 _ hφ).differentiable one_ne_zero),
      ← planeWaveExpansion_add ℏ L s _ _ hψφ hφ, sub_add_cancel]
  rw [← sub_eq_zero, ← toFieldStrength_planeWaveExpansion_eq_zero_iff ℏ L s hℏ hE _ hψφ]
  funext x
  rw [Pi.zero_apply, ← add_eq_right (b := (planeWaveExpansion ℏ L s φ).toFieldStrength x),
    ← hadd, h]

/-- Two photon wave functions whose plane-wave expansions differ by a gauge transformation are
equal. Here the gauge function `χ` is twice continuously differentiable. The wave functions are
nonzero at only finitely many momenta. The energy `E` of the reference momentum is positive, and
the reduced Planck constant `ℏ` is nonzero. A gauge transformation does not change the field
strength (`toFieldStrength_gaugeTransform`), so this follows from
`toFieldStrength_planeWaveExpansion_inj`. -/
lemma eq_of_planeWaveExpansion_eq_gaugeTransform (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite)
    {χ : SpaceTime 3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (h : planeWaveExpansion ℏ L s ψ = gaugeTransform χ (planeWaveExpansion ℏ L s φ)) : ψ = φ := by
  refine (toFieldStrength_planeWaveExpansion_inj ℏ L s hℏ hE ψ φ hψ hφ).mp (funext fun x => ?_)
  rw [h, toFieldStrength_gaugeTransform _ _
    ((contDiff_planeWaveExpansion ℏ L s 1 φ hφ).differentiable one_ne_zero) hχ]

end Electromagnetism.ElectromagneticPotential
