/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneEquiv
/-!

# Massive spin one one-particle states on polarization vectors

## i. Overview

A massive particle of spin one, such as the `W` and `Z` bosons, has a complex polarization vector
in `ℂ³` at each four-momentum on the positive-energy mass shell. Here `ℂ³` is
`EuclideanSpace ℂ (Fin 3)`. Its wave functions are square integrable for the invariant measure
`d³p / (2 p⁰)`. The standard boosts `Lorentz.ISL2C.standardBoost` carry the rest momentum to each
point of this shell. The little group of the rest momentum acts on the polarization vectors by the
rotation of its Lorentz transformation. This is `Lorentz.Vector.spinOneRepresentation`. Inducing
it gives the unitary representation of the Poincaré cover on the one-particle Hilbert space of a
massive vector particle.

A Poincaré transformation moves each momentum and turns the polarization vector by the rotation of
the Wigner element. A translation only multiplies the wave function by a plane-wave phase. For a
pure rotation the Wigner element is the rotation itself
(`Lorentz.ISL2C.wignerElement_standardBoost`). So a rotation turns the polarization of a moving
particle exactly as it turns the polarization of the particle at rest. The rotation by `θ` about a
unit vector turns each polarization vector by Rodrigues' formula, at the rotated momentum. The
lift of a rotation by `2 π` is the matrix `-1`. It moves no momentum and turns no polarization
vector. So a rotation by `2 π` leaves every state unchanged, as it must for a boson.

The same particle is described by the spin `1` action
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 2`. There the spin states at each
momentum are the amplitudes of spin component `1`, `0` and `-1` along the z axis. The unitary
change to the spherical basis `Lorentz.Vector.spinOneEquiv` relates the two spin spaces. Applied at
each momentum by `Lorentz.ISL2C.inducedUnitaryRepresentationCongr`, it carries one action to the
other. So both describe the same one-particle Hilbert space, with the same transition amplitudes.

The standard boosts depend continuously on the momentum. So a small Poincaré transformation changes
each state only a little, and the representation is strongly continuous.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne` : the action of the Poincaré cover on
  massive states of spin one with polarization vectors.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOne_eq_smul` : the action formula, with the
  rotation matrix of the Wigner element.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem` : a rotation in `SU(2)`
  turns the polarization of a moving particle as it turns that of the particle at rest.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation` : a rotation
  about any axis turns the polarization by Rodrigues' formula.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofSL2C_rotationAxis_two_pi` and
  `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation_two_pi` : a rotation
  by `2 π`, about a coordinate axis or about any axis, acts trivially.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationSpinOne` : invariance of transition
  amplitudes.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr` : the
  action on polarization vectors is the spin `1` action on spin states.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpinOne_ofTranslation_mul_ofSL2C` :
  strong continuity.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpinOne_apply` :
  joint continuity in the element of the Poincaré cover and the state.

## iii. Table of contents

- A. The spin-one representation on the massive positive-energy mass shell
- B. Rotations
- C. Unitarity
- D. Polarization vectors and spin states
- E. Strong continuity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.5, the massive one-particle states
  and the Wigner rotation. [ref: weinberg1995_qft1]
* Wikipedia, Spherical basis, section "Basis definition", the spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

/-!

## A. The spin-one representation on the massive positive-energy mass shell

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary action of the Poincaré cover for a particle of positive mass `m` and spin one,
with complex polarization vectors as spin states. Here `c` is the speed of light and `ℏ` is the
reduced Planck constant. -/
def inducedUnitaryRepresentationSpinOne :
    Representation ℂ ISL2C (Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :=
  inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinOneRepresentation c hm.ne') (continuous_spinOneRepresentation_apply hm.ne')
    (norm_spinOneRepresentation_apply hm.ne') μₘ

/-- At almost every momentum the action agrees with induction from the spin-one representation
of the rest momentum's little group. -/
lemma coeFn_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm g f =ᵐ[μₘ]
      inducedRepresentation ℏ (standardBoost c hm) (spinOneRepresentation c hm.ne') g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- At the momentum `k` the new polarization vector is the old one at the inverse-transformed
momentum, rotated by the Wigner rotation and multiplied by the translation phase. -/
lemma coeFn_inducedUnitaryRepresentationSpinOne_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
          (Matrix.of fun i j => ((toLorentzGroup (wignerElement (standardBoost c hm) g
            (toRestrictedLorentzGroup g⁻¹.lorentz • k))).1 (Sum.inr i) (Sum.inr j) : ℂ))
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f] with k hk
  rw [hk, inducedRepresentation_apply, spinOneRepresentation_apply]

/-- A translation by `a` multiplies the wave function at the momentum `k` by its plane-wave phase
and leaves the polarization unchanged. -/
lemma coeFn_inducedUnitaryRepresentationSpinOne_ofTranslation (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) f =ᵐ[μₘ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Rotations

-/

/-- A lifted rotation `R` in the little group of the rest momentum turns the polarization of a
moving particle as `spinOneRepresentation` turns that of the particle at rest. -/
lemma coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) f =ᵐ[μₘ]
      fun k => spinOneRepresentation c hm.ne' ⟨R, hR⟩ (f (toRestrictedLorentzGroup R⁻¹ • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) f] with k hk
  rw [hk, inducedRepresentation_standardBoost_ofSL2C_apply_of_mem hm ℏ _ hR]

/-- A rotation by `2 π` about any coordinate axis leaves every massive state of spin one
unchanged, as for a boson. -/
lemma inducedUnitaryRepresentationSpinOne_ofSL2C_rotationAxis_two_pi (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C (rotationAxis i (2 * Real.pi))) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem ℏ c hm
    (rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' i _) f] with k hk
  rw [hk, map_inv, toRestrictedLorentzGroup_rotationAxis_two_pi, inv_one, one_smul,
    spinOneRepresentation_rotationAxis_two_pi hm.ne']

open Matrix in
/-- A rotation about any axis turns the polarization of a massive particle of spin one by
Rodrigues' formula. Let `u` be a unit vector, and `u'` the same vector with complex components.
Let `R` be the lifted rotation by the angle `θ` about `u`. Let `w` be the polarization of the
state at the four-momentum `toRestrictedLorentzGroup R⁻¹ • k`. At almost every `k`, the new
polarization is `cos θ • w + sin θ • (u' ⨯₃ w) + ((1 - cos θ) * (u' ⬝ᵥ w)) • u'`. -/
lemma coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C (axisAngleRotation u hu θ)) f =ᵐ[μₘ]
      fun k => WithLp.toLp 2
        ((Real.cos θ : ℂ) • (f (toRestrictedLorentzGroup (axisAngleRotation u hu θ)⁻¹ • k)).ofLp +
        (Real.sin θ : ℂ) • ((fun i => (u i : ℂ)) ⨯₃
          (f (toRestrictedLorentzGroup (axisAngleRotation u hu θ)⁻¹ • k)).ofLp) +
        (((1 - Real.cos θ : ℝ) : ℂ) * ((fun i => (u i : ℂ)) ⬝ᵥ
          (f (toRestrictedLorentzGroup (axisAngleRotation u hu θ)⁻¹ • k)).ofLp)) •
            fun i => (u i : ℂ)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem ℏ c hm
    ((mem_comap_stabilizer_restMomentum_iff (c := c) hm.ne' _).mpr
      (axisAngleRotation_mem_specialUnitaryGroup u hu θ)) f] with k hk
  rw [hk, spinOneRepresentation_axisAngleRotation hm.ne']

/-- A rotation by `2 π` about any axis leaves every massive state of spin one unchanged. Here the
axis is a unit vector `u`. -/
lemma inducedUnitaryRepresentationSpinOne_ofSL2C_axisAngleRotation_two_pi (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOne ℏ c hm
      (ofSL2C (axisAngleRotation u hu (2 * Real.pi))) f = f := by
  rw [axisAngleRotation_two_pi, ← rotationAxis_two_pi 2,
    inducedUnitaryRepresentationSpinOne_ofSL2C_rotationAxis_two_pi]

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a massive state of spin one. -/
lemma norm_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    ‖inducedUnitaryRepresentationSpinOne ℏ c hm g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between massive states of spin one are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f f' : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationSpinOne ℏ c hm g f)
      (inducedUnitaryRepresentationSpinOne ℏ c hm g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

/-!

## D. Polarization vectors and spin states

-/

/-- Changing polarization vectors to spin states at each momentum turns the spin-one action into
the spin `1` action `inducedUnitaryRepresentationSpin` with `n = 2`. -/
lemma inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm 2 g
        (inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          (spinOneEquiv c hm.ne') (norm_spinOneEquiv_apply hm.ne')
          (continuous_spinOneRepresentation_apply hm.ne') (norm_spinOneRepresentation_apply hm.ne')
          continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ f) =
      inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
        (spinOneEquiv c hm.ne') (norm_spinOneEquiv_apply hm.ne')
        (continuous_spinOneRepresentation_apply hm.ne') (norm_spinOneRepresentation_apply hm.ne')
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ
        (inducedUnitaryRepresentationSpinOne ℏ c hm g f) :=
  (inducedUnitaryRepresentationCongr_inducedUnitaryRepresentation _ _ _ _ _ _ _ _ _ _ g f).symm

/-!

## E. Strong continuity

-/

/-- A massive state of spin one changes continuously with the lift `A` in `SL(2, ℂ)` of a Lorentz
transformation. -/
lemma continuous_inducedUnitaryRepresentationSpinOne_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    Continuous fun A : SL(2, ℂ) => inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C A) f :=
  continuous_inducedUnitaryRepresentation_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm)) f

/-- A massive state of spin one transformed by `ofTranslation x.1 * ofSL2C x.2` depends
continuously on the translation four-vector `x.1` and the lift `x.2` of a Lorentz transformation
together. -/
lemma continuous_inducedUnitaryRepresentationSpinOne_ofTranslation_mul_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation x.1 * ofSL2C x.2) f :=
  continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm)) f

/-- A massive state of spin one transformed by an element of the Poincaré cover depends
continuously on the element and the state together. -/
lemma continuous_inducedUnitaryRepresentationSpinOne_apply :
    Continuous fun x : ISL2C × Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ =>
      inducedUnitaryRepresentationSpinOne ℏ c hm x.1 x.2 :=
  continuous_inducedUnitaryRepresentation_apply _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm))

end Lorentz.ISL2C
