/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Indicator
public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Intertwining
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import PhyslibFrontier.Relativity.Poincare.MassiveLightFrontBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
/-!

# Massive spin `j` one-particle states with light-front spin

## i. Overview

A massive particle of spin `j = n / 2` has `2 j + 1 = n + 1` spin states at each four-momentum on
the positive-energy mass shell. Its spin states are the vectors of `ℂⁿ⁺¹`, which is
`EuclideanSpace ℂ (Fin (n + 1))`. The spin of a moving particle is defined by the standard Lorentz
transformation that brings it from rest. In `InducedUnitaryRepresentationSpin.lean` these are the
pure boosts `Lorentz.ISL2C.standardBoost`, which give the canonical spin. In this module they are
the light-front boosts `Lorentz.ISL2C.massiveLightFrontBoost`, which give the light-front spin. The
little group of the rest momentum acts by the same spin `n / 2` representation
`Lorentz.Vector.spinRepresentation`. Inducing it gives a unitary representation of the Poincaré
cover on the one-particle Hilbert space of spin `j`.

A Poincaré transformation moves each momentum and turns the spin by its Wigner element. This is
the little-group element that the transformation induces at a momentum. With light-front spin,
rotations about the z axis and boosts along it act very simply. Their lifts are upper triangular in
`SL(2, ℂ)`, and so is every light-front boost. So their Wigner element is the same at every
momentum. Every light-front boost, for example a boost along the z axis, only moves the momenta and
leaves every spin state unchanged.
A rotation by the angle `θ` about the z axis turns the spin state at every momentum by the same
lifted rotation. In particular a rotation by `2 π` multiplies every state by `(-1) ^ n`.

The light-front boosts depend continuously on the four-momentum along the whole massive orbit. So
the representation is strongly continuous, as for canonical spin.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpin` : the action of the Poincaré cover on
  massive states of spin `n / 2` with light-front spin.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_smul` : the action formula,
  with the matrix of the Wigner element in the basis of spin states.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_rotationAxis` : an upper
  triangular Lorentz part turns the spin at every momentum by the same rotation about the z axis.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_translationPhase_smul` : a
  light-front boost only moves the momenta.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpin_ofSL2C_boostAxis_two` : a boost
  along the z axis only moves the momenta.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two` : a
  rotation about the z axis turns the spin at every momentum as at rest.
- `Lorentz.ISL2C.inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two_pi` : a
  rotation by `2 π` acts by `(-1) ^ n`.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationLightFrontSpin` : invariance of transition
  amplitudes.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationLightFrontSpin_ofTranslation_mul_ofSL2C` :
  strong continuity.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationLightFrontSpin_apply` :
  joint continuity in the element of the Poincaré cover and the state.

## iii. Table of contents

- A. The light-front spin `j` representation
- B. Transformations along the z axis
- C. Unitarity
- D. Strong continuity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (64),
  the light-front boost of a massive particle in `SL(2, ℂ)`.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E64>. Section 5.3, after equation (123), the
  light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) (n : ℕ)

/-!

## A. The light-front spin `j` representation

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary action of the Poincaré cover for a particle of positive mass `m` and spin `n / 2`,
with the light-front boosts as the standard Lorentz transformations. Here `c` is the speed of
light and `ℏ` is the reduced Planck constant. -/
def inducedUnitaryRepresentationLightFrontSpin :
    Representation ℂ ISL2C (Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :=
  inducedUnitaryRepresentation ℏ (massiveLightFrontBoost c hm)
    (measurable_coe_massiveLightFrontBoost hm) (spinRepresentation c m n)
    continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ

/-- At almost every momentum the action agrees with induction from the spin `n / 2`
representation of the rest momentum's little group, with the light-front boosts as the standard
Lorentz transformations. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f =ᵐ[μₘ]
      inducedRepresentation ℏ (massiveLightFrontBoost c hm) (spinRepresentation c m n) g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Let `g` be a Poincaré transformation. The new spin state at the momentum `k` comes from the old
one at the momentum `toRestrictedLorentzGroup g⁻¹.lorentz • k`. The matrix of the light-front
Wigner element in the basis of spin states acts on it, and the translation phase multiplies it. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
            (homogeneousPolynomialRepresentation n
              (wignerElement (massiveLightFrontBoost c hm) g
                (toRestrictedLorentzGroup g⁻¹.lorentz • k))))
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f] with k hk
  rw [hk, inducedRepresentation_apply, spinRepresentation_apply]

/-- A translation by `a` contributes only the plane-wave phase at momentum `k`. The spin is
unchanged. Here `ℏ` is the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_ofTranslation (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofTranslation a) f =ᵐ[μₘ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Transformations along the z axis

-/

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`.
Write its bottom-right entry as a positive real number `r` times the phase `exp((θ / 2) I)`. At
every momentum `k`, the new spin state comes from the old one at the momentum
`toRestrictedLorentzGroup g⁻¹.lorentz • k`. The lifted rotation by `θ` about the z axis turns it.
The translation phase multiplies it. The rotation is the same at every momentum. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_rotationAxis {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (h11 : g.lorentz.1 1 1 = r * Complex.exp ((θ / 2 : ℝ) * Complex.I))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        spinRepresentation c m n ⟨rotationAxis 2 θ,
          rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' 2 θ⟩
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f] with k hk
  rw [hk, inducedRepresentation_apply]
  congr 2
  refine congrArg _ (Subtype.ext ?_)
  refine wignerElement_massiveLightFrontBoost_eq_rotationAxis hm h10 hr θ h11 ?_
  rw [massShell_eq_orbit_restMomentum hm]
  exact (toRestrictedLorentzGroup g⁻¹.lorentz • k).2

/-- Let `g` be a Poincaré transformation whose Lorentz part is a light-front boost. That is an upper
triangular `SL(2, ℂ)` matrix whose bottom-right entry is a positive real number `r`. At every
momentum `k`, the new spin state is the old one at the momentum
`toRestrictedLorentzGroup g⁻¹.lorentz • k`, multiplied by the translation phase. So light-front
boosts only move the momenta and leave the light-front spin unchanged. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_translationPhase_smul {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (h11 : g.lorentz.1 1 1 = r)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        f (toRestrictedLorentzGroup g⁻¹.lorentz • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_rotationAxis ℏ c hm n
    h10 hr 0 (by rw [h11]; simp) f] with k hk
  rw [hk, spinRepresentation_rotationAxis hm.ne', Complex.ofReal_zero, zero_mul, neg_zero,
    zero_smul, NormedSpace.exp_zero, map_one, one_apply_eq_self]

/-- A boost along the z axis only moves the momenta. Its lift is Physlib's `SL2C.boostAxis 2 t`
with `0 < t`. At every momentum `k` the new spin state is the old one at the momentum
`toRestrictedLorentzGroup (boostAxis 2 t)⁻¹ • k`. So boosts along the z axis leave the light-front
spin unchanged. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_ofSL2C_boostAxis_two {t : ℝ} (ht : 0 < t)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofSL2C (SL2C.boostAxis 2 t ht.ne')) f
      =ᵐ[μₘ] fun k => f (toRestrictedLorentzGroup (SL2C.boostAxis 2 t ht.ne')⁻¹ • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_translationPhase_smul ℏ c hm
    n (g := ofSL2C (SL2C.boostAxis 2 t ht.ne')) (by simp) (inv_pos.mpr ht) (by simp) f]
    with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_smul, lorentz_inv, lorentz_ofSL2C]

/-- A rotation by the angle `θ` about the z axis turns the spin state at every momentum by the
spin `n / 2` representation of the lifted rotation, exactly as at rest. At every momentum `k` the
new spin state comes from the old one at the momentum
`toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k`. -/
lemma coeFn_inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two (θ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofSL2C (rotationAxis 2 θ)) f =ᵐ[μₘ]
      fun k => spinRepresentation c m n ⟨rotationAxis 2 θ,
        rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' 2 θ⟩
        (f (toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin_eq_rotationAxis ℏ c hm n
    (g := ofSL2C (rotationAxis 2 θ)) (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_zero])
    one_pos θ (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_one, Complex.ofReal_one, one_mul])
    f] with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_smul, lorentz_inv, lorentz_ofSL2C]

/-- A rotation by `2 π` about any coordinate axis multiplies every state of spin `n / 2` by
`(-1) ^ n`. The lifted rotation is the matrix `-1`, which moves no momentum. So states of integer
spin come back to themselves after a full turn, and states of half-integer spin change sign. -/
lemma inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two_pi (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofSL2C (rotationAxis i (2 * Real.pi))) f =
      (-1 : ℂ) ^ n • f := by
  rw [rotationAxis_two_pi, ← rotationAxis_two_pi 2]
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two ℏ c hm
    n (2 * Real.pi) f, Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k hk hk'
  rw [hk, hk', map_inv, toRestrictedLorentzGroup_rotationAxis_two_pi, inv_one, one_smul,
    spinRepresentation_rotationAxis_two_pi hm.ne', Pi.smul_apply]

/-- Equivalent light-front spin spaces of spins `n / 2` and `n' / 2` have the same sign
`(-1) ^ n = (-1) ^ n'` under the lifted rotation by `2 π`. Both spaces have the same positive
mass `m`. -/
lemma neg_one_pow_eq_of_inducedUnitaryRepresentationLightFrontSpin_equiv {n' : ℕ}
    (e : (inducedUnitaryRepresentationLightFrontSpin ℏ c hm n).Equiv
      (inducedUnitaryRepresentationLightFrontSpin ℏ c hm n')) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ n' :=
  e.eq_of_forall_apply_eq_smul
    (inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two_pi ℏ c hm n 2)
    (inducedUnitaryRepresentationLightFrontSpin_ofSL2C_rotationAxis_two_pi ℏ c hm n' 2)

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a massive state of spin `n / 2` with
light-front spin. -/
lemma norm_inducedUnitaryRepresentationLightFrontSpin (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ‖inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between massive states of spin `n / 2` with light-front spin are
Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationLightFrontSpin (g : ISL2C)
    (f f' : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f)
      (inducedUnitaryRepresentationLightFrontSpin ℏ c hm n g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

/-!

## D. Strong continuity

-/

/-- A massive state of spin `n / 2` with light-front spin changes continuously with the lift `A`
in `SL(2, ℂ)` of a Lorentz transformation. -/
lemma continuous_inducedUnitaryRepresentationLightFrontSpin_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    Continuous fun A : SL(2, ℂ) =>
      inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofSL2C A) f :=
  continuous_inducedUnitaryRepresentation_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_massiveLightFrontBoost hm)) f

/-- A massive state of spin `n / 2` with light-front spin, transformed by
`ofTranslation x.1 * ofSL2C x.2`, depends continuously on the translation four-vector `x.1` and
the lift `x.2` of a Lorentz transformation together. -/
lemma continuous_inducedUnitaryRepresentationLightFrontSpin_ofTranslation_mul_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentationLightFrontSpin ℏ c hm n (ofTranslation x.1 * ofSL2C x.2) f :=
  continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_massiveLightFrontBoost hm)) f

/-- A massive state of spin `n / 2` with light-front spin, transformed by an element of the
Poincaré cover, depends continuously on the element and the state together. -/
lemma continuous_inducedUnitaryRepresentationLightFrontSpin_apply :
    Continuous fun x : ISL2C × Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ =>
      inducedUnitaryRepresentationLightFrontSpin ℏ c hm n x.1 x.2 :=
  continuous_inducedUnitaryRepresentation_apply _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_massiveLightFrontBoost hm))

end Lorentz.ISL2C
