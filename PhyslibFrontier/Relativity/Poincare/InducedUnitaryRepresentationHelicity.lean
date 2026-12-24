/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import PhyslibFrontier.Relativity.Poincare.LightFrontBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# Massless one-particle states of definite helicity

## i. Overview

A massless particle of definite helicity has one complex amplitude at each momentum on the
positive-energy light cone. Its squared modulus is integrated against `d³p / (2 p⁰)`.
We use the light-front boosts as the standard Lorentz transformations. They carry the reference
momentum on the positive z axis to each momentum on the positive-energy light cone.
The little group then acts through the helicity phase raised to an integer power `n`.
A state of helicity `λ` picks up the phase `exp(-i λ θ)` under a rotation by the angle `θ` about
its direction of motion. So the power `n` gives helicity `-n / 2`, and the photon sectors have
`n = ±2`.

Rotations about the z axis and boosts along it act very simply with this choice. Their lifts are
upper triangular in `SL(2, ℂ)`, and so is every light-front boost. So their Wigner element is the
same axial rotation at almost every momentum. A rotation by the angle `θ` about the z axis moves
the momenta and multiplies every amplitude by the same phase `exp(i n θ / 2)`. In particular a
rotation by `2 π` multiplies every state by `(-1) ^ n`. So half-integer helicities need the double
cover, as for spin one-half. A boost along the z axis only moves the momenta.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationHelicity` : the Poincaré cover acting on these states.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationHelicity` : the action at almost every momentum.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationHelicity_eq_zpow_mul` : an upper triangular
  Lorentz part multiplies every amplitude by the same power of a phase.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two` : a rotation
  about the z axis multiplies every amplitude by `exp(i n θ / 2)`.
- `Lorentz.ISL2C.inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two_two_pi` : a rotation
  by `2 π` acts by `(-1) ^ n`.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationHelicity_ofSL2C_boostAxis_two` : a boost along
  the z axis only moves the momenta.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationHelicity` : invariance of transition amplitudes.

## iii. Table of contents

- A. The helicity representation on the light cone
- B. Transformations along the z axis
- C. Unitarity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 5.3, after
  equation (123), the light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (n : ℤ)

/-!

## A. The helicity representation on the light cone

-/

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- The unitary representation of the Poincaré cover for a massless particle of helicity `-n / 2`.
The reference momentum points along the positive z axis and has energy `E`. Here `c` is the speed
of light and `ℏ` is the reduced Planck constant. -/
def inducedUnitaryRepresentationHelicity : Representation ℂ ISL2C (Lp ℂ 2 μ₀) :=
  inducedUnitaryRepresentation ℏ (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE)
    (helicityRepresentation c hE.ne' n) (continuous_helicityRepresentation_apply hE.ne' n)
    (norm_helicityRepresentation_apply hE.ne' n) μ₀

/-- At almost every momentum the transformed amplitude is given by the induced action of the
helicity representation with the light-front boosts as the standard Lorentz transformations. -/
lemma coeFn_inducedUnitaryRepresentationHelicity (g : ISL2C) (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n g f =ᵐ[μ₀]
      inducedRepresentation ℏ (lightFrontBoost c hE) (helicityRepresentation c hE.ne' n) g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- The amplitude at the inverse-transformed momentum acquires two phases. One comes from the
translation. The other is the bottom right entry of the Wigner element raised to the integer
power `n` for helicity `-n / 2`. -/
lemma coeFn_inducedUnitaryRepresentationHelicity_eq_mul (g : ISL2C) (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n g f =ᵐ[μ₀] fun k =>
      let p := toRestrictedLorentzGroup g⁻¹.lorentz • k
      (translationPhase ℏ g p : ℂ) *
        ((wignerElement (lightFrontBoost c hE) g p).1 1 1 ^ n * f p) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationHelicity ℏ c hE n g f] with k hk
  rw [hk, inducedRepresentation_apply, helicityRepresentation_apply, helicityPhase_apply,
    smul_eq_mul]
  rfl

/-- A translation by `a` contributes only the plane-wave phase at momentum `k`, independent of
helicity. Here `ℏ` is the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationHelicity_ofTranslation (a : SpaceTime 3) (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n (ofTranslation a) f =ᵐ[μ₀]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Transformations along the z axis

-/

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`.
Write its bottom-right entry as a positive real number `r` times a phase `w`. At almost every
momentum `k`, the new amplitude is the old one at the momentum
`toRestrictedLorentzGroup g⁻¹.lorentz • k`. It is multiplied by the translation phase and by
`w ^ n`, for helicity `-n / 2`. The phase is the same at every momentum, because the Wigner element
is the axial rotation of `w` wherever the light-front momentum is positive
(`Lorentz.ISL2C.wignerElement_lightFrontBoost_eq_axialRotation`). The remaining momenta carry no
measure. -/
lemma coeFn_inducedUnitaryRepresentationHelicity_eq_zpow_mul {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (w : Circle) (h11 : g.lorentz.1 1 1 = r * w)
    (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n g f =ᵐ[μ₀] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) *
        ((w : ℂ) ^ n * f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  have hae : ∀ᵐ k ∂μ₀, 0 < ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
      MulAction.orbit (LorentzGroup.restricted 3) (masslessMomentum c E (2 : Fin 3))) : Vector 3)
        (Sum.inl 0) + ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
      MulAction.orbit (LorentzGroup.restricted 3) (masslessMomentum c E (2 : Fin 3))) : Vector 3)
        (Sum.inr 2) :=
    (measurePreserving_smul (toRestrictedLorentzGroup g⁻¹.lorentz) μ₀).quasiMeasurePreserving.ae
      (ae_masslessOrbitMeasure_add_pos _ _ 2)
  filter_upwards [coeFn_inducedUnitaryRepresentationHelicity_eq_mul ℏ c hE n g f, hae]
    with k hk hk'
  have hp : ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
      MulAction.orbit (LorentzGroup.restricted 3) (masslessMomentum c E (2 : Fin 3))) : Vector 3) ∈
      massShell c 0 := by
    rw [massShell_zero_eq_orbit_masslessMomentum hE]
    exact (toRestrictedLorentzGroup g⁻¹.lorentz • k).2
  dsimp only at hk
  rw [hk, wignerElement_lightFrontBoost_eq_axialRotation hE h10 hr w h11 hp hk',
    axialRotation_val]
  rfl

/-- A rotation by the angle `θ` about the z axis multiplies the amplitude by `exp(i n θ / 2)`, for
helicity `-n / 2`. The momentum is rotated, and the amplitude at almost every momentum `k` comes
from the momentum `toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k`. The phase is the same at
every momentum, not only along the z axis. -/
lemma coeFn_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two (θ : ℝ)
    (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n (ofSL2C (rotationAxis 2 θ)) f =ᵐ[μ₀] fun k =>
      Complex.exp ((n / 2 * θ : ℝ) * Complex.I) *
        f (toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationHelicity_eq_zpow_mul ℏ c hE n
    (g := ofSL2C (rotationAxis 2 θ)) (r := 1)
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_zero]) one_pos (Circle.exp (θ / 2))
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_one, Complex.ofReal_one, one_mul,
      Circle.coe_exp]) f]
    with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_mul, lorentz_inv, lorentz_ofSL2C,
    ← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
  congr 3
  push_cast
  ring

/-- A rotation by `2 π` about the z axis multiplies every state of helicity `-n / 2` by `(-1) ^ n`.
The lifted rotation is the matrix `-1`, which moves no momentum. So states of half-integer
helicity change sign under a full turn, and states of integer helicity, such as photons, do not. -/
lemma inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two_two_pi (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n (ofSL2C (rotationAxis 2 (2 * Real.pi))) f =
      (-1 : ℂ) ^ n • f := by
  have h1 : toRestrictedLorentzGroup (rotationAxis 2 (2 * Real.pi))⁻¹ = 1 := by
    rw [rotationAxis_two_pi]
    exact Subtype.ext ((toLorentzGroup_eq_one_iff _).mpr (Or.inr (by simp)))
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationHelicity_ofSL2C_rotationAxis_two ℏ c hE n
    (2 * Real.pi) f, Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k hk hk'
  rw [hk, hk', h1, one_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [show ((n / 2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = n * (Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-- A boost along the z axis, lifted to Physlib's `SL2C.boostAxis 2 t` with `t > 0`, only moves the
momenta. At almost every momentum `k` the new amplitude is the old one at the momentum
`toRestrictedLorentzGroup (boostAxis 2 t)⁻¹ • k`, with no phase. -/
lemma coeFn_inducedUnitaryRepresentationHelicity_ofSL2C_boostAxis_two {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 μ₀) :
    inducedUnitaryRepresentationHelicity ℏ c hE n (ofSL2C (SL2C.boostAxis 2 t ht.ne')) f =ᵐ[μ₀]
      fun k => f (toRestrictedLorentzGroup (SL2C.boostAxis 2 t ht.ne')⁻¹ • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationHelicity_eq_zpow_mul ℏ c hE n
    (g := ofSL2C (SL2C.boostAxis 2 t ht.ne')) (by simp) (inv_pos.mpr ht) 1 (by simp) f] with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_zpow, one_mul, one_mul, lorentz_inv,
    lorentz_ofSL2C]

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a massless state of definite helicity. -/
lemma norm_inducedUnitaryRepresentationHelicity (g : ISL2C) (f : Lp ℂ 2 μ₀) :
    ‖inducedUnitaryRepresentationHelicity ℏ c hE n g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes within a helicity sector are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationHelicity (g : ISL2C) (f f' : Lp ℂ 2 μ₀) :
    inner ℂ (inducedUnitaryRepresentationHelicity ℏ c hE n g f)
      (inducedUnitaryRepresentationHelicity ℏ c hE n g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

end Lorentz.ISL2C
