/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Electromagnetism.Kinematics.FieldStrength
public import PhyslibFrontier.Relativity.Poincare.MomentumSpacePotential.Basic
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveExpansion
/-!

# The plane-wave expansion of a photon wave function

## i. Overview

A photon of definite helicity has a complex wave function `ψ` on the orbit of the reference
momentum `masslessMomentum c E 2`, the positive-energy light cone. This is the momentum of a photon
of energy `E` moving along the z axis, with `c` the speed of light. The momentum-space potential
`Lorentz.ISL2C.momentumSpacePotential L s ψ k` is the wave function times the complex polarization
at the momentum `k`. Here `s = ± 1` is the helicity sign, and `L k` is the standard Lorentz
transformation to `k`.

The plane-wave expansion is the real electromagnetic potential of this photon in spacetime. It is
the real part of the superposition of the plane waves `exp(-i ⟪k, x⟫ₘ / ℏ)`, weighted by the
momentum-space potential. Here `ℏ` is the reduced Planck constant. Each momentum contributes a
circularly polarized wave.

The superposition here is a finite sum, for wave functions that are nonzero at only finitely many
momenta. The integral over all momenta is `ElectromagneticPotential.planeWaveIntegral`.

The expansion solves Maxwell's equations in vacuum. A Lorentz transformation changes the potential
as a four-vector only up to a gauge transformation, but the field strength transforms as a tensor.
The field strength still determines the wave function. So distinct one-particle states give distinct
electromagnetic fields.

## ii. Key results

- `ElectromagneticPotential.planeWaveExpansion` : the plane-wave expansion of a photon wave
  function of definite helicity.
- `ElectromagneticPotential.planeWaveExpansion_eq_sum` : it is a sum of circularly polarized
  harmonic waves.
- `ElectromagneticPotential.isExtrema_planeWaveExpansion` : it solves Maxwell's equations in
  vacuum.
- `ElectromagneticPotential.planeWaveExpansion_inducedRepresentation_ofTranslation_apply` :
  translating the wave function translates the potential.
- `ElectromagneticPotential.toFieldStrength_planeWaveExpansion_inducedRepresentation` :
  Poincaré covariance of the field strength.
- `ElectromagneticPotential.planeWaveExpansion_inj` : the potential determines the wave function.
- `ElectromagneticPotential.toFieldStrength_planeWaveExpansion_inj` : the field strength determines
  the wave function.
- `ElectromagneticPotential.eq_of_planeWaveExpansion_eq_gaugeTransform` : gauge-equivalent
  potentials come from the same wave function.

## iii. Table of contents

- A. The plane-wave expansion
- B. The wave at the reference momentum
- C. Maxwell's equations
- D. Translations
- E. Lorentz and Poincaré transformations
- F. The potential determines the wave function
- G. The field strength determines the wave function

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the massless vector field. Its polarizations satisfy the Lorenz
  condition. A polarization is defined up to adding a multiple of the momentum `k`, a gauge mode.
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
open TensorSpecies.Tensor (toScalar)
open Lorentz.ISL2C (momentumSpacePotential momentumSpacePotential_def momentumSpacePotential_add
  momentumSpacePotential_smul momentumSpacePotential_sub support_momentumSpacePotential_subset
  support_mul_momentumSpacePotential_sub_mul_subset
  forall_momentumSpacePotential_eq_zero_iff forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff)
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The plane-wave expansion

-/

/-- The plane-wave expansion of the photon wave function `ψ` with helicity sign `s = ± 1`. Each
component of this potential is the real part of the superposition of plane waves weighted by that
component of the momentum-space potential. Here `L` gives the standard Lorentz transformations and
`ℏ` is the reduced Planck constant. -/
noncomputable def planeWaveExpansion (ℏ : ℝ)
    (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ) :
    ElectromagneticPotential 3 where
  val x := ⟨fun μ => (ISL2C.planeWaveExpansion ℏ
    (fun k => momentumSpacePotential L s ψ k μ) x).re⟩

variable (ℏ : ℝ) (L : ISL2C.StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
  (s : ℤˣ) {ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ}

/-- Each component of the plane-wave expansion is the real part of the superposition of plane waves
weighted by that component of the momentum-space potential. -/
lemma planeWaveExpansion_apply_apply (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveExpansion ℏ L s ψ x μ =
      (ISL2C.planeWaveExpansion ℏ (fun k => momentumSpacePotential L s ψ k μ) x).re := rfl

/-- The plane-wave expansion is the sum of one circularly polarized wave for each momentum, for a
wave function that vanishes outside a finite set `t` of momenta. -/
lemma planeWaveExpansion_eq_sum
    {t : Finset (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))}
    (ht : Function.support ψ ⊆ t) :
    planeWaveExpansion ℏ L s ψ = ∑ k ∈ t,
      (harmonicWave ℏ (k : Lorentz.Vector 3) (ψ k) (toLorentzGroup (L k) • basis (Sum.inr 0)) +
        harmonicWave ℏ (k : Lorentz.Vector 3) ((s : ℤ) * Complex.I * ψ k)
          (toLorentzGroup (L k) • basis (Sum.inr 1))) := by
  ext x μ
  rw [planeWaveExpansion_apply_apply, ISL2C.planeWaveExpansion_eq_sum ℏ _
    ((support_momentumSpacePotential_subset L s ψ μ).trans ht), Complex.re_sum, sum_apply,
    ← coordCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordCLM_apply, add_apply, apply_add, harmonicWave_apply_apply, harmonicWave_apply_apply,
    ← Complex.add_re, momentumSpacePotential_def]
  ring_nf

/-- The superposition principle for photon wave functions that are nonzero at only finitely many
momenta. -/
lemma planeWaveExpansion_add (hψ : (Function.support ψ).Finite)
    (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s (ψ + φ) = planeWaveExpansion ℏ L s ψ + planeWaveExpansion ℏ L s φ := by
  ext x μ
  rw [add_apply, apply_add, planeWaveExpansion_apply_apply, planeWaveExpansion_apply_apply,
    planeWaveExpansion_apply_apply, ← Complex.add_re]
  simp only [momentumSpacePotential_add]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveExpansion_add ℏ _ _
    (hψ.subset (support_momentumSpacePotential_subset L s ψ μ))
    (hφ.subset (support_momentumSpacePotential_subset L s φ μ))) x)

/-- Multiplying the photon wave function by a real number multiplies its potential by the same
number. The potential is real, so it is only real-linear in the wave function. -/
lemma planeWaveExpansion_smul (r : ℝ) :
    planeWaveExpansion ℏ L s (r • ψ) = r • planeWaveExpansion ℏ L s ψ := by
  ext x μ
  rw [smul_apply, apply_smul, planeWaveExpansion_apply_apply, planeWaveExpansion_apply_apply,
    ← Complex.re_ofReal_mul, ← Complex.coe_smul]
  simp only [momentumSpacePotential_smul]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveExpansion_smul ℏ (r : ℂ)
    (fun k => momentumSpacePotential L s ψ k μ)) x)

/-- The potential of the difference of two photon wave functions is the difference of their
potentials, for wave functions that are nonzero at only finitely many momenta. -/
lemma planeWaveExpansion_sub (hψ : (Function.support ψ).Finite)
    (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s (ψ - φ) = planeWaveExpansion ℏ L s ψ - planeWaveExpansion ℏ L s φ := by
  ext x μ
  rw [sub_apply, apply_sub, planeWaveExpansion_apply_apply, planeWaveExpansion_apply_apply,
    planeWaveExpansion_apply_apply, ← Complex.sub_re]
  simp only [momentumSpacePotential_sub]
  exact congrArg Complex.re (congrFun (ISL2C.planeWaveExpansion_sub ℏ _ _
    (hψ.subset (support_momentumSpacePotential_subset L s ψ μ))
    (hφ.subset (support_momentumSpacePotential_subset L s φ μ))) x)

/-!

## B. The wave at the reference momentum

-/

/-- A photon with only the reference momentum, along the z axis, is a single circularly polarized
wave. The standard Lorentz transformation at the reference momentum must be the identity. -/
lemma planeWaveExpansion_eq_harmonicWave_add_of_forall_ne_eq_zero
    (hL : L (masslessMomentum c E (2 : Fin 3)) = 1)
    (hψ : ∀ k, k ≠ ⟨_, MulAction.mem_orbit_self _⟩ → ψ k = 0) :
    planeWaveExpansion ℏ L s ψ =
      harmonicWave ℏ (masslessMomentum c E (2 : Fin 3)) (ψ ⟨_, MulAction.mem_orbit_self _⟩)
          (basis (Sum.inr 0)) +
        harmonicWave ℏ (masslessMomentum c E (2 : Fin 3))
          ((s : ℤ) * Complex.I * ψ ⟨_, MulAction.mem_orbit_self _⟩) (basis (Sum.inr 1)) := by
  rw [planeWaveExpansion_eq_sum ℏ L s (t := {⟨_, MulAction.mem_orbit_self _⟩})
    (fun k hk => Finset.mem_singleton.mpr (by_contra fun h => hk (hψ k h))),
    Finset.sum_singleton, hL, map_one, one_smul, one_smul]

/-!

## C. Maxwell's equations

-/

/-- The plane-wave expansion is a smooth potential, for a wave function that is nonzero at only
finitely many momenta. -/
lemma contDiff_planeWaveExpansion (n : WithTop ℕ∞) (hψ : (Function.support ψ).Finite) :
    ContDiff ℝ n (planeWaveExpansion ℏ L s ψ) := by
  rw [planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge]
  simp only [Finset.sum_add_distrib]
  exact (contDiff_sum_harmonicWave ℏ n _ _ _ _).add (contDiff_sum_harmonicWave ℏ n _ _ _ _)

/-- The plane-wave expansion solves Maxwell's equations in vacuum in the free space `𝓕`, for a wave
function that is nonzero at only finitely many momenta. -/
lemma isExtrema_planeWaveExpansion (𝓕 : FreeSpace) (hψ : (Function.support ψ).Finite) :
    IsExtrema 𝓕 (planeWaveExpansion ℏ L s ψ) 0 := by
  have hε (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) (i : Fin 2) :
      ⟪(k : Lorentz.Vector 3), toLorentzGroup (L k) • basis (Sum.inr i.castSucc)⟫ₘ = 0 := by
    rw [L.minkowskiProduct_toLorentzGroup_smul k.2]
    exact minkowskiProduct_masslessMomentum_basis_inr_of_ne (by fin_cases i <;> decide)
  have h := isExtrema_sum_harmonicWave ℏ 𝓕 (hψ.toFinset ×ˢ Finset.univ)
    (fun x => (x.1 : Lorentz.Vector 3)) (fun x => ![ψ x.1, (s : ℤ) * Complex.I * ψ x.1] x.2)
    (fun x => toLorentzGroup (L x.1) • basis (Sum.inr x.2.castSucc))
    (fun x _ => minkowskiProduct_self_eq_zero_of_mem_orbit_masslessMomentum x.1.2)
    (fun x _ => hε x.1 x.2)
  rw [Finset.sum_product] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
    Fin.castSucc_one] at h
  rwa [planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge]

/-!

## D. Translations

-/

/-- Translating the photon wave function by the spacetime displacement `a` translates its potential
by `a`. The little group may act by any representation `D`. -/
lemma planeWaveExpansion_inducedRepresentation_ofTranslation_apply
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ) x =
      planeWaveExpansion ℏ L s ψ (x - a) := by
  rw [planeWaveExpansion_eq_sum ℏ L s (t := hψ.toFinset)
      (by rw [ISL2C.support_inducedRepresentation_ofTranslation, Set.Finite.coe_toFinset]),
    planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ISL2C.inducedRepresentation_ofTranslation_apply, smul_eq_mul,
    ← ISL2C.translationPhase_ofTranslation, ISL2C.coe_translationPhase_ofTranslation, add_apply,
    add_apply, harmonicWave_apply_sub, harmonicWave_apply_sub, mul_left_comm]

/-- Translating the photon wave function by the spacetime displacement `a` translates its field
strength by `a`. The little group may act by any representation `D`. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation_ofTranslation
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ)
    (a : SpaceTime 3) (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s
        (ISL2C.inducedRepresentation ℏ L D (ISL2C.ofTranslation a) ψ)).toFieldStrength x =
      (planeWaveExpansion ℏ L s ψ).toFieldStrength (x - a) := by
  rw [planeWaveExpansion_eq_sum ℏ L s (t := hψ.toFinset)
      (by rw [ISL2C.support_inducedRepresentation_ofTranslation, Set.Finite.coe_toFinset]),
    planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge,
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

/-- Lorentz covariance of the field strength. When the `SL(2, ℂ)` matrix `A` transforms the photon
wave function by the helicity representation of label `-2 s`, the field strength transforms as a
tensor field. Here `s = ± 1` is the helicity sign. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation_ofSL2C (hE : E ≠ 0)
    (A : SL(2, ℂ)) (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ)).toFieldStrength x =
      toLorentzGroup A •
        (planeWaveExpansion ℏ L s ψ).toFieldStrength ((toLorentzGroup A)⁻¹ • x) := by
  have ht : Function.support (ISL2C.inducedRepresentation ℏ L
      (helicityRepresentation c hE (-2 * (s : ℤ))) (ISL2C.ofSL2C A) ψ) ⊆
      hψ.toFinset.map (MulAction.toPerm (toRestrictedLorentzGroup A)).toEmbedding := by
    rw [ISL2C.support_inducedRepresentation, Finset.coe_map, Equiv.coe_toEmbedding,
      Set.Finite.coe_toFinset]
    exact fun k hk => ⟨_, hk, by rw [MulAction.toPerm_apply, ISL2C.lorentz_inv,
      ISL2C.lorentz_ofSL2C, map_inv, smul_inv_smul]⟩
  rw [← toFieldStrength_equivariant _ _
      ((contDiff_planeWaveExpansion ℏ L s 1 hψ).differentiable one_ne_zero),
    planeWaveExpansion_eq_sum ℏ L s ht, planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge,
    Finset.sum_map, Finset.smul_sum,
    toFieldStrength_sum _ _ (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _),
    toFieldStrength_sum _ _ (fun k _ => by
      rw [lorentzGroup_smul_harmonicWave_add_harmonicWave]
      exact differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _)]
  exact Finset.sum_congr rfl fun k _ => congrFun
    (toFieldStrength_harmonicWave_add_harmonicWave_inducedRepresentation_ofSL2C ℏ hE L s ψ A k) x

/-- Poincaré covariance of the field strength. When the Poincaré transformation `g` acts on the
photon wave function by the helicity representation of label `-2 s`, the field strength transforms
as a tensor field. Here `s = ± 1` is the helicity sign. -/
lemma toFieldStrength_planeWaveExpansion_inducedRepresentation (hE : E ≠ 0) (g : ISL2C)
    (hψ : (Function.support ψ).Finite) (x : SpaceTime 3) :
    (planeWaveExpansion ℏ L s (ISL2C.inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) g ψ)).toFieldStrength x =
      toLorentzGroup g.lorentz • (planeWaveExpansion ℏ L s ψ).toFieldStrength (g⁻¹ • x) := by
  conv_lhs => rw [← ISL2C.ofTranslation_mul_ofSL2C g, map_mul, mul_apply_eq_comp]
  rw [toFieldStrength_planeWaveExpansion_inducedRepresentation_ofTranslation _ _ _ _ _
      (ISL2C.finite_support_inducedRepresentation ℏ L _ _ hψ),
    toFieldStrength_planeWaveExpansion_inducedRepresentation_ofSL2C _ _ _ hE _ hψ,
    ISL2C.smul_def, ISL2C.lorentz_inv, ISL2C.translation_inv, map_inv, smul_sub, sub_eq_add_neg]

/-!

## F. The potential determines the wave function

The photon has positive energy `E`, so no momentum of the orbit is minus another. The waves of
different momenta then cannot cancel in the real potential.

-/

variable {ℏ}

/-- The potential of a photon vanishes only if its wave function is zero. -/
lemma planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (hψ : (Function.support ψ).Finite) : planeWaveExpansion ℏ L s ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun k => ?_, ?_⟩
  · refine (forall_momentumSpacePotential_eq_zero_iff L s ψ k).1 fun μ => ?_
    refine congrFun ((ISL2C.forall_re_planeWaveExpansion_eq_zero_iff hℏ
      (minkowskiProduct_masslessMomentum_self _).ge
      (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))
      (hψ.subset (support_momentumSpacePotential_subset L s ψ μ))).1 fun x => ?_) k
    rw [← planeWaveExpansion_apply_apply, h, zero_apply, Lorentz.Vector.zero_apply]
  · rintro rfl
    rw [planeWaveExpansion_eq_sum ℏ L s (t := ∅) (by simp), Finset.sum_empty]

/-- Two photon wave functions with the same potential are equal. -/
lemma planeWaveExpansion_inj (hℏ : ℏ ≠ 0) (hE : 0 < E) (hψ : (Function.support ψ).Finite)
    (hφ : (Function.support φ).Finite) :
    planeWaveExpansion ℏ L s ψ = planeWaveExpansion ℏ L s φ ↔ ψ = φ := by
  rw [← sub_eq_zero, ← planeWaveExpansion_sub ℏ L s hψ hφ]
  exact (planeWaveExpansion_eq_zero_iff L s hℏ hE
    ((hψ.union hφ).subset (Function.support_sub ψ φ))).trans sub_eq_zero

/-!

## G. The field strength determines the wave function

The potential is not observable, since a gauge transformation changes it. The field strength is
gauge invariant, and it still determines the wave function.

-/

variable (ℏ) in
/-- Each component of the field strength is the real part of the superposition of plane waves
weighted by `-I/ℏ` times that component of the momentum-space field strength. Here `I` is the
imaginary unit and `ℏ` the reduced Planck constant. At the momentum `k` and for the spacetime
indices `μ` and `ν`, the momentum-space field strength is `k μ` times the component `ν` of the
momentum-space potential minus `k ν` times its component `μ`. -/
lemma toFieldStrength_eval_planeWaveExpansion (hψ : (Function.support ψ).Finite)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {(planeWaveExpansion ℏ L s ψ).toFieldStrength x | [μ] [ν]}ᵀ =
      (ISL2C.planeWaveExpansion ℏ (fun k => -(Complex.I / ℏ) *
        ((k : Lorentz.Vector 3) μ * momentumSpacePotential L s ψ k ν -
          (k : Lorentz.Vector 3) ν * momentumSpacePotential L s ψ k μ)) x).re := by
  rw [planeWaveExpansion_eq_sum ℏ L s hψ.coe_toFinset.ge, toFieldStrength_eval_sum _ _
      (fun k _ => differentiable_harmonicWave_add_harmonicWave ℏ _ _ _ _ _),
    ISL2C.planeWaveExpansion_eq_sum ℏ _ (s := hψ.toFinset)
      ((support_mul_momentumSpacePotential_sub_mul_subset L s _ ψ μ ν).trans
        hψ.coe_toFinset.ge), Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toFieldStrength_eval_add _ _ _ (differentiable_harmonicWave ℏ _ _ _)
      (differentiable_harmonicWave ℏ _ _ _), toFieldStrength_eval_harmonicWave,
    toFieldStrength_eval_harmonicWave, ← Complex.re_mul_ofReal, ← Complex.re_mul_ofReal,
    ← Complex.add_re, momentumSpacePotential_def, momentumSpacePotential_def]
  congr 1
  push_cast
  ring

/-- The field strength of a photon vanishes only if its wave function is zero. -/
lemma toFieldStrength_planeWaveExpansion_eq_zero_iff (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (hψ : (Function.support ψ).Finite) :
    (planeWaveExpansion ℏ L s ψ).toFieldStrength = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => funext fun x => ?_⟩
  · refine (forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff L s hE.ne' ψ k).1 fun μ ν => ?_
    have hμν := (ISL2C.forall_re_planeWaveExpansion_eq_zero_iff hℏ
      (minkowskiProduct_masslessMomentum_self _).ge
      (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))
      (hψ.subset
        (support_mul_momentumSpacePotential_sub_mul_subset L s (-(Complex.I / ℏ)) ψ μ ν))).1
      fun x => by
        rw [← toFieldStrength_eval_planeWaveExpansion ℏ L s hψ x μ ν, h, Pi.zero_apply]
        simp only [map_zero]
    exact (mul_eq_zero.1 (congrFun hμν k)).resolve_left (by simp [hℏ])
  · rw [(planeWaveExpansion_eq_zero_iff L s hℏ hE hψ).2 h, toFieldStrength_zero, Pi.zero_apply]

/-- Two photon wave functions with the same field strength are equal. -/
lemma toFieldStrength_planeWaveExpansion_inj (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite) :
    (planeWaveExpansion ℏ L s ψ).toFieldStrength = (planeWaveExpansion ℏ L s φ).toFieldStrength ↔
      ψ = φ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hψφ : (Function.support (ψ - φ)).Finite := (hψ.union hφ).subset (Function.support_sub ψ φ)
  rw [← sub_eq_zero, ← toFieldStrength_planeWaveExpansion_eq_zero_iff L s hℏ hE hψφ]
  funext x
  rw [Pi.zero_apply, ← add_eq_right (b := (planeWaveExpansion ℏ L s φ).toFieldStrength x),
    ← toFieldStrength_add _ _ x
      ((contDiff_planeWaveExpansion ℏ L s 1 hψφ).differentiable one_ne_zero)
      ((contDiff_planeWaveExpansion ℏ L s 1 hφ).differentiable one_ne_zero),
    ← planeWaveExpansion_add ℏ L s hψφ hφ, sub_add_cancel, h]

/-- Two photon wave functions whose potentials differ by a gauge transformation, with gauge function
`χ`, are equal. -/
lemma eq_of_planeWaveExpansion_eq_gaugeTransform (hℏ : ℏ ≠ 0) (hE : 0 < E)
    (hψ : (Function.support ψ).Finite) (hφ : (Function.support φ).Finite)
    {χ : SpaceTime 3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (h : planeWaveExpansion ℏ L s ψ = gaugeTransform χ (planeWaveExpansion ℏ L s φ)) : ψ = φ := by
  refine (toFieldStrength_planeWaveExpansion_inj L s hℏ hE hψ hφ).mp (funext fun x => ?_)
  rw [h, toFieldStrength_gaugeTransform _ _
    ((contDiff_planeWaveExpansion ℏ L s 1 hφ).differentiable one_ne_zero) hχ]

end Electromagnetism.ElectromagneticPotential
