/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import PhyslibFrontier.Relativity.Poincare.MomentumAction
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneWave
/-!

# The translation phase of the Poincaré cover

## i. Overview

A spacetime translation by `a` does not change the four-momentum of a particle. On a state of
definite four-momentum `p` it acts only by a phase, `exp(i ⟪p, a⟫ₘ / ℏ)`, where `ℏ` is the reduced
Planck constant. Physlib's Minkowski metric is mostly minus. So a time translation by a time `t`
gives the phase `exp(i E t / ℏ)` for a particle of energy `E`. A spatial translation by a
displacement `x` gives `exp(-i p⃗ · x / ℏ)` for a particle of momentum `p⃗`.

A general element `g` of the Poincaré cover `ISL(2, ℂ)` first Lorentz transforms the momentum
and then translates. On a momentum eigenstate it therefore gives the phase of its translation,
evaluated at the new momentum. In this module we define this translation phase. In Wigner's
construction of the one-particle states it multiplies the representation of the Wigner element
`Lorentz.ISL2C.wignerElement`. We prove the properties the construction needs:

- the phase obeys the same cocycle law as the Wigner element, so together they compose
  correctly;
- it is unchanged when the momentum and the translation are Lorentz transformed together;
- on the elements that fix a momentum, it is a group homomorphism to the unit circle;
- it is the phase picked up by a plane wave `SpaceTime.planeWave` moved by the transformation;
- it depends continuously on the momentum, so it can multiply square-integrable wave functions.

The reduced Planck constant `ℏ` is a parameter. This lets the results hold in any units, and in
units with `ℏ = 1`. Its value in SI units is Physlib's `Constants.ℏ`.

## ii. Key results

- `Lorentz.ISL2C.translationPhase` : the phase of a Poincaré transformation on a momentum
  eigenstate.
- `Lorentz.ISL2C.continuous_translationPhase` : the phase is continuous in the momentum.
- `Lorentz.ISL2C.translationPhase_ofTranslation_eq_timeComponent_spatialPart` : time
  translations pick out the energy and spatial translations the momentum.
- `Lorentz.ISL2C.translationPhase_mul` : the cocycle law for successive transformations.
- `Lorentz.ISL2C.translationPhase_ofSL2C_mul_mul_inv` : Lorentz covariance of the phase.
- `Lorentz.ISL2C.translationPhase_mul_of_smul_eq` : on the elements that fix a momentum, the
  phase is multiplicative.
- `Lorentz.ISL2C.coe_translationPhase_mul_planeWave` : a transformed plane wave is the plane wave
  of the new momentum times the translation phase.
- `Lorentz.ISL2C.translationPhase_isDimensionallyCorrect` : the phase does not depend on units.

## iii. Table of contents

- A. The phase of a momentum eigenstate
- B. The cocycle law and Lorentz covariance
- C. Plane waves
- D. Independence of units

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, the action of translations on momentum eigenstates. Their metric is
  mostly plus, so their phase `exp(-i q · a)` is `exp(i ⟪q, a⟫ₘ)` here, in units with `ℏ = 1`.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup Lorentz.Vector

/-!

## A. The phase of a momentum eigenstate

-/

/-- The translation phase of the Poincaré transformation `g` on a state of four-momentum `p`,
with `ℏ` the reduced Planck constant. The transformation takes the momentum to
`momentumAction.smul g p`. Its translation `g.translation` then multiplies the state by the
phase `exp(i ⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ)`. It is a point on the unit circle,
so the transformation is unitary. -/
noncomputable def translationPhase (ℏ : ℝ) (g : ISL2C) (p : Vector 3) : Circle :=
  Circle.exp (⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ)

variable (ℏ : ℝ)

/-- The translation phase is the exponential of `i` times the Minkowski product of the new
momentum with the translation, divided by the reduced Planck constant `ℏ`. -/
lemma translationPhase_def (g : ISL2C) (p : Vector 3) :
    translationPhase ℏ g p = Circle.exp (⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ) := rfl

/-- The translation phase as a complex number,
`exp(i ⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ)`. -/
lemma coe_translationPhase (g : ISL2C) (p : Vector 3) :
    (translationPhase ℏ g p : ℂ) =
      Complex.exp (⟪momentumAction.smul g p, g.translation⟫ₘ / ℏ * Complex.I) := by
  rw [translationPhase_def, Circle.coe_exp, Complex.ofReal_div]

/-- A pure translation by `a` multiplies a state of four-momentum `p` by `exp(i ⟪p, a⟫ₘ / ℏ)`,
with `ℏ` the reduced Planck constant. -/
@[simp]
lemma translationPhase_ofTranslation (a : SpaceTime 3) (p : Vector 3) :
    translationPhase ℏ (ofTranslation a) p = Circle.exp (⟪p, a⟫ₘ / ℏ) := by
  rw [translationPhase_def, momentumAction_smul_ofTranslation, translation_ofTranslation]

/-- The phase of a pure translation, split into time and space. The time component of the
momentum is the energy divided by the speed of light. The time component of the translation is
the speed of light times the time shift. So their product is the energy times the time shift.
The spatial parts enter with the opposite sign, because the metric is mostly minus. -/
lemma translationPhase_ofTranslation_eq_timeComponent_spatialPart (a : SpaceTime 3)
    (p : Vector 3) :
    translationPhase ℏ (ofTranslation a) p = Circle.exp ((p.timeComponent * a.timeComponent -
      inner ℝ p.spatialPart a.spatialPart) / ℏ) := by
  rw [translationPhase_ofTranslation, minkowskiProduct_eq_timeComponent_spatialPart]

/-- A pure Lorentz transformation, with no translation, gives no phase. -/
@[simp]
lemma translationPhase_ofSL2C (A : SL(2, ℂ)) (p : Vector 3) :
    translationPhase ℏ (ofSL2C A) p = 1 := by
  rw [translationPhase_def, translation_ofSL2C, map_zero, zero_div, Circle.exp_zero]

/-- The identity transformation gives no phase. -/
@[simp]
lemma translationPhase_one (p : Vector 3) : translationPhase ℏ 1 p = 1 := by
  rw [← ofTranslation_zero, translationPhase_ofTranslation, map_zero, zero_div, Circle.exp_zero]

/-- The translation phase depends continuously on the four-momentum. So it is measurable, as
needed to transform square-integrable wave functions. -/
@[fun_prop]
lemma continuous_translationPhase (g : ISL2C) : Continuous (translationPhase ℏ g) := by
  have hg : Continuous fun p : Vector 3 => momentumAction.smul g p :=
    (actionCLM (toRestrictedLorentzGroup g.lorentz).val).continuous
  exact Circle.exp.continuous.comp
    ((minkowskiProduct.continuous₂.comp (hg.prodMk continuous_const)).div_const ℏ)

/-!

## B. The cocycle law and Lorentz covariance

-/

/-- The cocycle law: the phase of the composite transformation `g * h` on a state of momentum
`p` is the phase of `h` at `p` times the phase of `g` at the momentum produced by `h`. This is
the same law as `Lorentz.ISL2C.wignerElement_mul`, so the phase times the Wigner element
composes correctly. The translation of `g * h` is that of `g` plus the Lorentz transform of that
of `h`. The Minkowski product is Lorentz invariant, which gives the second phase. -/
lemma translationPhase_mul (g h : ISL2C) (p : Vector 3) :
    translationPhase ℏ (g * h) p =
      translationPhase ℏ g (momentumAction.smul h p) * translationPhase ℏ h p := by
  have hΛ : ⟪toRestrictedLorentzGroup g.lorentz • toRestrictedLorentzGroup h.lorentz • p,
      toLorentzGroup g.lorentz • h.translation⟫ₘ =
      ⟪toRestrictedLorentzGroup h.lorentz • p, h.translation⟫ₘ :=
    minkowskiProduct_invariant _ _ (toLorentzGroup g.lorentz)
  simp only [translationPhase_def, ← Circle.exp_add, momentumAction_smul, lorentz_mul, map_mul,
    mul_smul, translation_mul, map_add]
  rw [hΛ, add_div]

/-- Translating by `a` and then by `b` gives the product of the two phases, for a state of
four-momentum `p`. -/
lemma translationPhase_ofTranslation_add (a b : SpaceTime 3) (p : Vector 3) :
    translationPhase ℏ (ofTranslation (a + b)) p =
      translationPhase ℏ (ofTranslation a) p * translationPhase ℏ (ofTranslation b) p := by
  rw [ofTranslation_add, translationPhase_mul, momentumAction_smul_ofTranslation]

/-- Lorentz covariance of the phase. Conjugating a transformation `g` by the pure Lorentz
transformation `ofSL2C A` Lorentz transforms its translation. Evaluated at the Lorentz
transformed momentum, its phase is the phase of `g` at the original momentum. This is the
Lorentz invariance of the Minkowski product. -/
lemma translationPhase_ofSL2C_mul_mul_inv (A : SL(2, ℂ)) (g : ISL2C) (p : Vector 3) :
    translationPhase ℏ (ofSL2C A * g * (ofSL2C A)⁻¹) (momentumAction.smul (ofSL2C A) p) =
      translationPhase ℏ g p := by
  have hp : momentumAction.smul (ofSL2C A)⁻¹ (momentumAction.smul (ofSL2C A) p) = p := by
    rw [momentumAction_smul, momentumAction_smul, ← mul_smul, ← map_mul, lorentz_inv,
      lorentz_ofSL2C, inv_mul_cancel, map_one, one_smul]
  rw [translationPhase_mul, translationPhase_mul, hp, ← map_inv, translationPhase_ofSL2C,
    translationPhase_ofSL2C, one_mul, mul_one]

/-- If the transformation `h` fixes the four-momentum `p`, the phase of `g * h` at `p` is the
product of the two phases at `p`. So on the transformations that fix `p`, the phase at `p` is a
group homomorphism to the unit circle. Together with a representation of the lifted little group,
it gives the representation of these transformations in Wigner's construction. -/
lemma translationPhase_mul_of_smul_eq (p : Vector 3) {g h : ISL2C}
    (hh : momentumAction.smul h p = p) :
    translationPhase ℏ (g * h) p = translationPhase ℏ g p * translationPhase ℏ h p := by
  rw [translationPhase_mul, hh]

/-!

## C. Plane waves

-/

/-- The translation phase of the Poincaré transformation `g` at the four-momentum `p` is the
inverse of the plane wave of the new momentum `momentumAction.smul g p`, evaluated at the
translation `g.translation` of `g`. -/
lemma coe_translationPhase_eq_inv_planeWave (g : ISL2C) (p : Vector 3) :
    (translationPhase ℏ g p : ℂ) =
      (SpaceTime.planeWave ℏ (momentumAction.smul g p) g.translation)⁻¹ := by
  rw [coe_translationPhase, SpaceTime.planeWave_def, ← Complex.exp_neg, Complex.ofReal_div]
  ring_nf

/-- The phase of a pure translation by `a` at the four-momentum `p` is the inverse of the plane
wave of `p` at the event `a`. -/
lemma coe_translationPhase_ofTranslation (a : SpaceTime 3) (p : Vector 3) :
    (translationPhase ℏ (ofTranslation a) p : ℂ) = (SpaceTime.planeWave ℏ p a)⁻¹ := by
  rw [coe_translationPhase_eq_inv_planeWave, momentumAction_smul_ofTranslation,
    translation_ofTranslation]

/-- How a Poincaré transformation `g` moves a plane wave. The plane wave of the four-momentum `p`,
transported by `g`, is the function `x ↦ SpaceTime.planeWave ℏ p (g⁻¹ • x)`. It is the plane wave
of the new momentum `momentumAction.smul g p`, multiplied by the translation phase of `g` at `p`.
So the plane waves are the spacetime form of the momentum eigenstates, on which `g` acts by the
translation phase. -/
lemma coe_translationPhase_mul_planeWave (g : ISL2C) (p : Vector 3) (x : SpaceTime 3) :
    (translationPhase ℏ g p : ℂ) * SpaceTime.planeWave ℏ (momentumAction.smul g p) x =
      SpaceTime.planeWave ℏ p (g⁻¹ • x) := by
  have hx : g⁻¹ • x = toLorentzGroup g.lorentz⁻¹ • (x - g.translation) := by
    rw [smul_def, lorentz_inv, translation_inv, smul_sub, sub_eq_add_neg]
  rw [hx, ← SpaceTime.planeWave_lorentzGroup_smul ℏ (toLorentzGroup g.lorentz) p, map_inv,
    smul_inv_smul, SpaceTime.planeWave_sub, coe_translationPhase_eq_inv_planeWave, mul_comm,
    momentumAction_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup]

/-!

## D. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The translation phase does not depend on the units. The reduced Planck constant `ℏ` has the
dimension of momentum times length, so `⟪p, a⟫ₘ / ℏ` is a pure number. Here the translation is
`a` and the Lorentz part is the matrix `A`. -/
lemma translationPhase_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (a : WithDim L𝓭 (SpaceTime 3)) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val ⟨a.val, A⟩ p.val) := by
  intro u v
  funext ℏ a p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    translationPhase_def, momentumAction_smul]
  rw [show v.dimScale u (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) =
    v.dimScale u (M𝓭 * (L𝓭 * T𝓭⁻¹)) * v.dimScale u L𝓭 from map_mul _ _ _]
  have hp := (dimScale_pos v u (M𝓭 * (L𝓭 * T𝓭⁻¹))).ne'
  have ha := (dimScale_pos v u L𝓭).ne'
  simp only [NNReal.smul_def]
  have hΛ : toRestrictedLorentzGroup A • ((v.dimScale u (M𝓭 * (L𝓭 * T𝓭⁻¹)) : ℝ) • p.val) =
      (v.dimScale u (M𝓭 * (L𝓭 * T𝓭⁻¹)) : ℝ) • (toRestrictedLorentzGroup A • p.val) := by
    rw [Subgroup.smul_def, ← actionCLM_apply, map_smul, actionCLM_apply, Subgroup.smul_def]
  simp only [hΛ, map_smul, smul_apply, smul_eq_mul, NNReal.coe_mul]
  congr 1
  field_simp [NNReal.coe_ne_zero.mpr hp, NNReal.coe_ne_zero.mpr ha]

/-- The translation phase is the complex exponential of the same pure number in any units. -/
lemma coe_translationPhase_isDimensionallyCorrect (g : ISL2C) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      (translationPhase ℏ.val g p.val : ℂ) = Complex.exp
        (⟪momentumAction.smul g p.val, g.translation⟫ₘ / ℏ.val * Complex.I)) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => coe_translationPhase _ g _, fun _ => coe_translationPhase _ g _⟩

/-- The phase of a pure translation holds in any units of length, momentum and action. -/
lemma translationPhase_ofTranslation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (a : WithDim L𝓭 (SpaceTime 3)) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (ofTranslation a.val) p.val =
        Circle.exp (⟪p.val, a.val⟫ₘ / ℏ.val)) := by
  intro u v
  funext ℏ a p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => translationPhase_ofTranslation _ _ _,
    fun _ => translationPhase_ofTranslation _ _ _⟩

/-- The split of the phase of a pure translation into energy and momentum terms holds in any
units of length, momentum and action. -/
lemma translationPhase_ofTranslation_eq_timeComponent_spatialPart_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (a : WithDim L𝓭 (SpaceTime 3)) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (ofTranslation a.val) p.val =
        Circle.exp ((p.val.timeComponent * a.val.timeComponent -
          inner ℝ p.val.spatialPart a.val.spatialPart) / ℏ.val)) := by
  intro u v
  funext ℏ a p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => translationPhase_ofTranslation_eq_timeComponent_spatialPart _ _ _,
    fun _ => translationPhase_ofTranslation_eq_timeComponent_spatialPart _ _ _⟩

/-- The translation phase depends continuously on the four-momentum in any units of action. -/
lemma continuous_translationPhase_isDimensionallyCorrect (g : ISL2C) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ) =>
      Continuous (translationPhase ℏ.val g)) := by
  intro u v
  funext ℏ
  simp only [scaleUnit_apply_fun_left]
  exact propext (iff_of_true (continuous_translationPhase _ g) (continuous_translationPhase _ g))

/-- A pure Lorentz transformation gives no phase in any units of momentum and action. -/
lemma translationPhase_ofSL2C_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (ofSL2C A) p.val = 1) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, translationPhase_ofSL2C]

/-- The identity gives no phase in any units of momentum and action. -/
lemma translationPhase_one_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val 1 p.val = 1) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, translationPhase_one]

/-- The cocycle law of the phase holds in any units of momentum and action. -/
lemma translationPhase_mul_isDimensionallyCorrect (g h : ISL2C) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (g * h) p.val =
        translationPhase ℏ.val g (momentumAction.smul h p.val) *
          translationPhase ℏ.val h p.val) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => translationPhase_mul _ g h _, fun _ => translationPhase_mul _ g h _⟩

/-- Successive translations multiply their phases in any units of length, momentum and
action. -/
lemma translationPhase_ofTranslation_add_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (a b : WithDim L𝓭 (SpaceTime 3)) (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (ofTranslation (a.val + b.val)) p.val =
        translationPhase ℏ.val (ofTranslation a.val) p.val *
          translationPhase ℏ.val (ofTranslation b.val) p.val) := by
  intro u v
  funext ℏ a b p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => translationPhase_ofTranslation_add _ _ _ _,
    fun _ => translationPhase_ofTranslation_add _ _ _ _⟩

/-- Lorentz covariance of the phase holds in any units of momentum and action. -/
lemma translationPhase_ofSL2C_mul_mul_inv_isDimensionallyCorrect (A : SL(2, ℂ)) (g : ISL2C) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      translationPhase ℏ.val (ofSL2C A * g * (ofSL2C A)⁻¹)
        (momentumAction.smul (ofSL2C A) p.val) = translationPhase ℏ.val g p.val) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, translationPhase_ofSL2C_mul_mul_inv]

/-- On the transformations that fix a momentum, the phase is multiplicative in any units of
momentum and action. -/
lemma translationPhase_mul_of_smul_eq_isDimensionallyCorrect (g h : ISL2C) :
    IsDimensionallyCorrect (fun (ℏ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹) * L𝓭) ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      momentumAction.smul h p.val = p.val →
        translationPhase ℏ.val (g * h) p.val =
          translationPhase ℏ.val g p.val * translationPhase ℏ.val h p.val) := by
  intro u v
  funext ℏ p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => translationPhase_mul_of_smul_eq _ _,
    fun _ => translationPhase_mul_of_smul_eq _ _⟩

end Lorentz.ISL2C
