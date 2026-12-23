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
Our convention labels helicity by `n / 2`, so the photon sectors have `n = ±2`.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationHelicity` : the Poincaré cover acting on these states.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationHelicity` : the action at almost every momentum.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationHelicity` : invariance of transition amplitudes.

## iii. Table of contents

- A. The helicity representation on the light cone

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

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

/-- The unitary representation of the Poincaré cover for a massless particle of helicity `n / 2`.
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
power `n` for helicity `n / 2`. -/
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
