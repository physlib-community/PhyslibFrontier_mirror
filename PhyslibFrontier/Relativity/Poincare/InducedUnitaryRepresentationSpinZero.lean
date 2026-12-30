/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitMeasure
/-!

# Massive spin-zero one-particle states

## i. Overview

A massive scalar particle has one complex amplitude at each momentum on the positive-energy
mass shell. We integrate its squared modulus against the invariant measure `d³p / (2 p⁰)`.
The standard boosts carry the rest momentum to each point of this shell. Since the little group
acts trivially, the Wigner rotation drops out. A Lorentz transformation therefore just relabels
momenta, while a translation multiplies the wave function by a phase. Both depend continuously on
the transformation. A small Poincaré transformation changes each state only a little. So the
representation is strongly continuous, as Wigner's classification of the unitary representations
assumes.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero` : the action of the Poincaré cover.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinZero_eq_smul` : the scalar action formula.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationSpinZero` : invariance of transition amplitudes.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpinZero_ofTranslation_mul_ofSL2C` :
  strong continuity.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpinZero_apply` :
  joint continuity in the element of the Poincaré cover and the state.

## iii. Table of contents

- A. The scalar representation on the massive positive-energy mass shell
- B. Strong continuity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Unitary representation, section Formal definitions, strongly continuous
  unitary representations of a topological group.
  <https://en.wikipedia.org/wiki/Unitary_representation#Formal_definitions>.
  [ref: wikipedia_unitary_representation]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

/-!

## A. The scalar representation on the massive positive-energy mass shell

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary action of the Poincaré cover for a spin-zero particle of positive mass `m`.
Here `c` is the speed of light and `ℏ` is the reduced Planck constant. -/
def inducedUnitaryRepresentationSpinZero : Representation ℂ ISL2C (Lp ℂ 2 μₘ) :=
  inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (Representation.trivial ℂ _ ℂ) continuous_snd (fun _ _ => rfl) μₘ

/-- At almost every momentum the scalar action agrees with induction from the trivial
representation of the rest momentum's little group. -/
lemma coeFn_inducedUnitaryRepresentationSpinZero (g : ISL2C) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZero ℏ c hm g f =ᵐ[μₘ]
      inducedRepresentation ℏ (standardBoost c hm) (Representation.trivial ℂ _ ℂ) g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Only the translation phase multiplies the amplitude at the inverse-transformed momentum.
There is no spin factor. -/
lemma coeFn_inducedUnitaryRepresentationSpinZero_eq_smul (g : ISL2C) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZero ℏ c hm g f =ᵐ[μₘ] fun k =>
      let p := toRestrictedLorentzGroup g⁻¹.lorentz • k
      (translationPhase ℏ g p : ℂ) • f p := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm g f] with k hk
  rw [hk, inducedRepresentation_trivial_apply]
  rfl

/-- A pure Lorentz transformation with lift `A` only relabels momenta. At almost every
momentum `k`, the new wave function equals the old one at `toRestrictedLorentzGroup A⁻¹ • k`. -/
lemma coeFn_inducedUnitaryRepresentationSpinZero_ofSL2C (A : SL(2, ℂ)) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C A) f =ᵐ[μₘ]
      fun k => f (toRestrictedLorentzGroup A⁻¹ • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C A) f] with k hk
  rw [hk, inducedRepresentation_ofSL2C_apply]
  rfl

/-- A translation by `a` contributes only the plane-wave phase at momentum `k`.
Here `ℏ` is the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationSpinZero_ofTranslation (a : SpaceTime 3) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZero ℏ c hm (ofTranslation a) f =ᵐ[μₘ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-- Poincaré transformations preserve the norm of a massive scalar state. -/
lemma norm_inducedUnitaryRepresentationSpinZero (g : ISL2C) (f : Lp ℂ 2 μₘ) :
    ‖inducedUnitaryRepresentationSpinZero ℏ c hm g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between massive scalar states are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationSpinZero (g : ISL2C) (f f' : Lp ℂ 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationSpinZero ℏ c hm g f)
      (inducedUnitaryRepresentationSpinZero ℏ c hm g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'


/-!

## B. Strong continuity

-/

/-- A massive scalar state changes continuously with the lift `A` in `SL(2, ℂ)` of a Lorentz
transformation. -/
lemma continuous_inducedUnitaryRepresentationSpinZero_ofSL2C (f : Lp ℂ 2 μₘ) :
    Continuous fun A : SL(2, ℂ) => inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C A) f :=
  continuous_inducedUnitaryRepresentation_trivial_ofSL2C _ _ _ _ f

/-- A massive scalar state transformed by `ofTranslation x.1 * ofSL2C x.2` depends continuously on
the translation four-vector `x.1` and the lift `x.2` of a Lorentz transformation together. -/
lemma continuous_inducedUnitaryRepresentationSpinZero_ofTranslation_mul_ofSL2C
    (f : Lp ℂ 2 μₘ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentationSpinZero ℏ c hm (ofTranslation x.1 * ofSL2C x.2) f :=
  continuous_inducedUnitaryRepresentation_trivial_ofTranslation_mul_ofSL2C _ _ _ _ f

/-- A massive scalar state transformed by an element of the Poincaré cover depends continuously
on the element and the state together. -/
lemma continuous_inducedUnitaryRepresentationSpinZero_apply :
    Continuous fun x : ISL2C × Lp ℂ 2 μₘ =>
      inducedUnitaryRepresentationSpinZero ℏ c hm x.1 x.2 :=
  continuous_inducedUnitaryRepresentation_apply _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm))

end Lorentz.ISL2C
