/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import PhyslibFrontier.Relativity.Poincare.LightFrontBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.ContinuousSpinL2Rep
/-!

# Massless one-particle states of continuous spin

## i. Overview

A continuous-spin particle is massless, but its little group acts on an infinite-dimensional space
of internal states. An internal state is a square-integrable function on a circle of radius `μ` in
the plane transverse to the motion (`Lorentz.Vector.continuousSpinL2Representation`). The circle
carries a finite measure `ν` that is unchanged by rotations, such as Mathlib's Haar measure. The
integer label `n` decides whether the lifted rotation by `2 π` acts by `1` or by `-1`.

A one-particle state assigns an internal state to each momentum on the positive-energy light cone.
Its squared norm is integrated against `d³p / (2 p⁰)`. So the one-particle Hilbert space is
`Lp (Lp ℂ 2 ν) 2 μ₀`, where `μ₀` is the invariant measure on the light cone. As for the
helicity states, we use the light-front boosts as the standard Lorentz transformations. Wigner's
induction then gives a unitary representation of the Poincaré cover on this space
(`Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpin`). Inducing needs the internal action
to be continuous in the little-group element and the internal state together
(`Lorentz.Vector.continuous_continuousSpinL2Representation_apply`).

Rotations about the z axis and boosts along it act as for the helicity states. Their lifts and
the light-front boosts are upper triangular in `SL(2, ℂ)`. So their Wigner element is the same
axial rotation at almost every momentum. A rotation by the angle `θ` about the z axis moves the
momenta, and rotates the internal circle of every momentum by `θ`. A rotation by `2 π` multiplies
every state by `(-1) ^ n`. So equivalent one-particle spaces have labels of the same parity. A
boost along the z axis only moves the momenta.

The light-front boosts depend continuously on the momentum at almost every momentum. So a small
Poincaré transformation changes each state only a little, and the representation is strongly
continuous.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpin` : the Poincaré cover acting on the
  continuous-spin one-particle states.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationContinuousSpin` : the action at almost every
  momentum.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationContinuousSpin_eq_smul` : an upper triangular
  Lorentz part acts on the internal states of all momenta by the same axial rotation.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two` : a
  rotation about the z axis rotates the internal circle by the same angle.
- `Lorentz.ISL2C.inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two_two_pi` : a
  rotation by `2 π` acts by `(-1) ^ n`, with `n` the integer label.
- `Lorentz.ISL2C.neg_one_zpow_eq_of_inducedUnitaryRepresentationContinuousSpin_equiv` : equivalent
  one-particle spaces have the same sign under a full turn.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationContinuousSpin_ofSL2C_boostAxis_two` : a boost
  along the z axis only moves the momenta.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationContinuousSpin` : invariance of transition
  amplitudes.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationContinuousSpin_ofTranslation_mul_ofSL2C` :
  strong continuity.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationContinuousSpin_apply` :
  joint continuity in the element of the Poincaré cover and the state.

## iii. Table of contents

- A. The continuous-spin representation on the light cone
- B. Transformations along the z axis
- C. Unitarity
- D. Strong continuity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, the circle of radius `μ` for infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 5.3, after
  equation (123), the light-front boosts form a group and their Wigner rotations are the identity.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S5.E123>. [ref: polyzou2012_spin]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the unitary representations of the
  inhomogeneous Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, p. 198. When the translations of the Euclidean group do not act
  trivially, the massless representations of positive energy are labelled by a positive number.
  It plays the role of the radius `μ` of this module. For each value there is one single-valued
  and one double-valued representation.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/198>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (μ : ℝ) (n : ℤ) (ν : Measure Circle)
  [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]

/-!

## A. The continuous-spin representation on the light cone

-/

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- The unitary representation of the Poincaré cover for a massless particle of continuous spin.
The reference momentum points along the positive z axis and has energy `E`. Here `c` is the speed
of light and `ℏ` is the reduced Planck constant. The internal states live on a circle of radius
`μ`, with a finite rotation-invariant measure `ν`. The integer `n` decides whether the lifted
rotation by `2 π` acts by `1` or by `-1`. -/
def inducedUnitaryRepresentationContinuousSpin :
    Representation ℂ ISL2C (Lp (Lp ℂ 2 ν) 2 μ₀) :=
  inducedUnitaryRepresentation ℏ (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE)
    (continuousSpinL2Representation c hE.ne' μ n ν)
    (continuous_continuousSpinL2Representation_apply hE.ne' μ n)
    (norm_continuousSpinL2Representation hE.ne' μ n) μ₀

/-- At almost every momentum the transformed internal state is given by the induced action of the
continuous-spin representation, with the light-front boosts as the standard Lorentz
transformations. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpin (g : ISL2C) (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f =ᵐ[μ₀]
      inducedRepresentation ℏ (lightFrontBoost c hE) (continuousSpinL2Representation c hE.ne' μ n ν)
        g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- A translation by `a` multiplies the internal state at almost every momentum `k` by the
plane-wave phase `exp(i ⟪k, a⟫ₘ / ℏ)`, with `ℏ` the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpin_ofTranslation (a : SpaceTime 3)
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν (ofTranslation a) f =ᵐ[μ₀]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Transformations along the z axis

-/

/-- Let `g` be a Poincaré transformation whose Lorentz part is upper triangular in `SL(2, ℂ)`. Its
bottom-right entry is `r * w`, for a positive real number `r` and a phase `w`. Then `g` turns the
internal state at almost every momentum by the same axial rotation of phase `w`. The momenta are
moved by the Lorentz part. The translation of `g` multiplies each state by its plane-wave phase. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpin_eq_smul {g : ISL2C}
    (h10 : g.lorentz.1 1 0 = 0) {r : ℝ} (hr : 0 < r) (w : Circle) (h11 : g.lorentz.1 1 1 = r * w)
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f =ᵐ[μ₀] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        continuousSpinL2Representation c hE.ne' μ n ν (axialRotation c hE.ne' w)
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f,
    ae_wignerElement_lightFrontBoost_inv_smul_eq_axialRotation (c := c) hE h10 hr w h11]
    with k hk hW
  rw [hk, inducedRepresentation_apply]
  congr 2
  exact congrArg _ (Subtype.ext hW)

/-- A rotation by the angle `θ` about the z axis rotates the internal circle of every momentum by
`θ`. It acts there by the axial rotation of phase `exp(i θ / 2)`. The internal state at almost
every momentum `k` comes from the momentum `toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k`. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two (θ : ℝ)
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν (ofSL2C (rotationAxis 2 θ)) f =ᵐ[μ₀]
      fun k => continuousSpinL2Representation c hE.ne' μ n ν
        (axialRotation c hE.ne' (Circle.exp (θ / 2)))
          (f (toRestrictedLorentzGroup (rotationAxis 2 θ)⁻¹ • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationContinuousSpin_eq_smul ℏ c hE μ n ν
    (g := ofSL2C (rotationAxis 2 θ)) (r := 1)
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_zero]) one_pos (Circle.exp (θ / 2))
    (by rw [lorentz_ofSL2C, coe_rotationAxis_two_one_one, Complex.ofReal_one, one_mul,
      Circle.coe_exp]) f]
    with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_smul, lorentz_inv, lorentz_ofSL2C]

/-- A rotation by `2 π` about the z axis multiplies every continuous-spin state by `(-1) ^ n`, where
`n` is the integer label of the representation. The lifted rotation is the matrix `-1`, which moves
no momentum. So the states change sign under a full turn for an odd label, and not for an even
label. -/
lemma inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two_two_pi
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν
      (ofSL2C (rotationAxis 2 (2 * Real.pi))) f = (-1 : ℂ) ^ n • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationContinuousSpin_eq_smul ℏ c hE μ n ν
    (g := ofSL2C (rotationAxis 2 (2 * Real.pi))) (r := 1) (by simp [rotationAxis_two_pi]) one_pos
    (-1) (by simp [rotationAxis_two_pi]) f, Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k hk hk'
  rw [hk, hk', lorentz_inv, lorentz_ofSL2C, map_inv, toRestrictedLorentzGroup_rotationAxis_two_pi,
    inv_one, translationPhase_ofSL2C, Circle.coe_one, Pi.smul_apply]
  simp only [one_smul]
  exact continuousSpinL2Representation_axialRotation_neg_one hE.ne' μ n (f k)

/-- Equivalent continuous-spin one-particle spaces with integer labels `n` and `m` have the same
sign under the lifted rotation by `2 π` about the z axis. The measure `ν` on the internal circle
must be nonzero, so that there are nonzero states. -/
lemma neg_one_zpow_eq_of_inducedUnitaryRepresentationContinuousSpin_equiv [NeZero ν] {m : ℤ}
    (e : (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν).Equiv
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ m ν)) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ m :=
  e.eq_of_forall_apply_eq_smul
    (inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two_two_pi ℏ c hE μ n ν)
    (inducedUnitaryRepresentationContinuousSpin_ofSL2C_rotationAxis_two_two_pi ℏ c hE μ m ν)

/-- A boost along the z axis only moves the momenta. It is lifted to Physlib's diagonal matrix
`SL2C.boostAxis 2 t = diag(t, t⁻¹)` with `t > 0`. The rapidity of the boost has size `2 |log t|`.
At almost every momentum `k` the new internal state is the old one at the momentum
`toRestrictedLorentzGroup (boostAxis 2 t)⁻¹ • k`. -/
lemma coeFn_inducedUnitaryRepresentationContinuousSpin_ofSL2C_boostAxis_two {t : ℝ} (ht : 0 < t)
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν (ofSL2C (SL2C.boostAxis 2 t ht.ne'))
      f =ᵐ[μ₀] fun k => f (toRestrictedLorentzGroup (SL2C.boostAxis 2 t ht.ne')⁻¹ • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationContinuousSpin_eq_smul ℏ c hE μ n ν
    (g := ofSL2C (SL2C.boostAxis 2 t ht.ne')) (by simp) (inv_pos.mpr ht) 1 (by simp) f] with k hk
  rw [hk, translationPhase_ofSL2C, Circle.coe_one, one_smul, lorentz_inv, lorentz_ofSL2C,
    map_one (axialRotation c hE.ne'), map_one, one_apply_eq_self]

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a continuous-spin state. -/
lemma norm_inducedUnitaryRepresentationContinuousSpin (g : ISL2C) (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    ‖inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between continuous-spin states are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationContinuousSpin (g : ISL2C) (f f' : Lp (Lp ℂ 2 ν) 2 μ₀) :
    inner ℂ (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f)
      (inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

/-!

## D. Strong continuity

-/

/-- A continuous-spin state changes continuously with the lift `A` in `SL(2, ℂ)` of a Lorentz
transformation. -/
lemma continuous_inducedUnitaryRepresentationContinuousSpin_ofSL2C (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    Continuous fun A : SL(2, ℂ) =>
      inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν (ofSL2C A) f :=
  continuous_inducedUnitaryRepresentation_ofSL2C _ _ _ _ _ _ _
    (ae_continuousAt_coe_lightFrontBoost hE) f

/-- A continuous-spin state transformed by `ofTranslation x.1 * ofSL2C x.2` depends continuously on
the translation four-vector `x.1` and the lift `x.2` of a Lorentz transformation together. -/
lemma continuous_inducedUnitaryRepresentationContinuousSpin_ofTranslation_mul_ofSL2C
    (f : Lp (Lp ℂ 2 ν) 2 μ₀) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν (ofTranslation x.1 * ofSL2C x.2) f :=
  continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C _ _ _ _ _ _ _
    (ae_continuousAt_coe_lightFrontBoost hE) f

/-- A continuous-spin state transformed by an element of the Poincaré cover depends continuously
on the element and the state together. -/
lemma continuous_inducedUnitaryRepresentationContinuousSpin_apply :
    Continuous fun x : ISL2C × Lp (Lp ℂ 2 ν) 2 μ₀ =>
      inducedUnitaryRepresentationContinuousSpin ℏ c hE μ n ν x.1 x.2 :=
  continuous_inducedUnitaryRepresentation_apply _ _ _ _ _ _ _
    (ae_continuousAt_coe_lightFrontBoost hE)

end Lorentz.ISL2C
