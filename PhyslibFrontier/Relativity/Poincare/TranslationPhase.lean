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
- it is unchanged when the momentum and the translation are reflected by parity together, and it
  is conjugated when the time component of the translation is reversed instead;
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
- `Lorentz.ISL2C.translationPhase_parity_smul` and
  `Lorentz.ISL2C.translationPhase_neg_parity_smul` : the phase under parity and under time
  reversal.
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
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, p. 185. The translations commute, so the wave functions can be
  written in terms of the momentum, on which each translation acts by a phase.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/185>.
  [ref: wigner_1939]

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

/-- The translation phase of an element of the Poincaré cover at a four-momentum depends
continuously on the element and the four-momentum together. -/
lemma continuous_translationPhase_apply :
    Continuous fun x : ISL2C × Vector 3 => translationPhase ℏ x.1 x.2 :=
  Circle.exp.continuous.comp ((minkowskiProduct.continuous₂.comp
    (continuous_momentumAction_smul.prodMk
      (continuous_translation.comp continuous_fst))).div_const ℏ)

/-- The translation phase depends continuously on the four-momentum. -/
@[fun_prop]
lemma continuous_translationPhase (g : ISL2C) : Continuous (translationPhase ℏ g) := by
  have h : Continuous fun p : Vector 3 => (g, p) := continuous_const.prodMk continuous_id
  have hc := (continuous_translationPhase_apply ℏ).comp h
  exact hc

/-!

## B. The cocycle law and Lorentz covariance

-/

/-- The cocycle law for the translation phase. The phase of the composite transformation `g * h`
on a state of momentum `p` is the phase of `h` at `p` times the phase of `g` at the momentum
produced by `h`. This is the same law as `Lorentz.ISL2C.wignerElement_mul`, so the phase times
the Wigner element composes correctly. -/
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
  rw [translationPhase_mul, translationPhase_mul, momentumAction_inv_smul_smul, ← map_inv,
    translationPhase_ofSL2C, translationPhase_ofSL2C, one_mul, mul_one]

/-- If the transformation `h` fixes the four-momentum `p`, the phase of `g * h` at `p` is the
product of the two phases at `p`. So on the transformations that fix `p`, the phase at `p` is a
group homomorphism to the unit circle. Together with a representation of the lifted little group,
it gives the representation of these transformations in the construction of Wigner (1939). -/
lemma translationPhase_mul_of_smul_eq (p : Vector 3) {g h : ISL2C}
    (hh : momentumAction.smul h p = p) :
    translationPhase ℏ (g * h) p = translationPhase ℏ g p * translationPhase ℏ h p := by
  rw [translationPhase_mul, hh]

/-- Reflecting the translation of a Poincaré transformation by parity and conjugating its Lorentz
part by parity keeps its translation phase at the parity-reflected four-momentum. -/
lemma translationPhase_parity_smul (g : ISL2C) (p : Vector 3) :
    translationPhase ℏ ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
      ((parity : LorentzGroup 3) • p) = translationPhase ℏ g p := by
  rw [translationPhase_def, translationPhase_def, momentumAction_smul_parity_smul]
  exact congrArg (fun r => Circle.exp (r / ℏ)) (minkowskiProduct_invariant _ _ _)

/-- Reversing the time component of the translation of a Poincaré transformation, and conjugating
its Lorentz part by parity, turns its translation phase at the parity-reflected four-momentum into
the complex conjugate. -/
lemma translationPhase_neg_parity_smul (g : ISL2C) (p : Vector 3) :
    translationPhase ℏ ⟨-((parity : LorentzGroup 3) • g.translation), parityConjugation g.lorentz⟩
      ((parity : LorentzGroup 3) • p) = (translationPhase ℏ g p)⁻¹ := by
  rw [translationPhase_def, translationPhase_def, momentumAction_smul_parity_smul, ← Circle.exp_neg,
    ← neg_div]
  exact congrArg (fun r => Circle.exp (r / ℏ))
    ((map_neg _ _).trans (congrArg Neg.neg (minkowskiProduct_invariant _ _ _)))

/-- For a four-momentum `k` on an orbit, the translation phase of a Poincaré transformation at the
momentum it sends to the reversal of `k` equals that of its parity reflection at the momentum it
sends to `k`. -/
lemma translationPhase_inv_lorentz_smul_momentumReversal (g : ISL2C) {q : Vector 3}
    (k : MulAction.orbit (restricted 3) q) :
    translationPhase ℏ g
        (toRestrictedLorentzGroup g⁻¹.lorentz • (momentumReversal q k : Vector 3)) =
      translationPhase ℏ ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (toRestrictedLorentzGroup (⟨(parity : LorentzGroup 3) • g.translation,
          parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • (k : Vector 3)) := by
  rw [toRestrictedLorentzGroup_inv_lorentz_smul_coe_momentumReversal g
    ((parity : LorentzGroup 3) • g.translation), ← translationPhase_parity_smul ℏ g,
    coe_momentumReversal_apply, parity_smul_parity_smul]
  rfl

/-- For a four-momentum `k` on an orbit, the translation phase of the time reversal of a Poincaré
transformation at the momentum it sends to `k` is the complex conjugate of the phase of the
original transformation at the momentum it sends to the reversal of `k`. -/
lemma translationPhase_neg_inv_lorentz_smul_momentumReversal (g : ISL2C) {q : Vector 3}
    (k : MulAction.orbit (restricted 3) q) :
    translationPhase ℏ ⟨-((parity : LorentzGroup 3) • g.translation), parityConjugation g.lorentz⟩
        (toRestrictedLorentzGroup (⟨-((parity : LorentzGroup 3) • g.translation),
          parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • (k : Vector 3)) =
      (translationPhase ℏ g
        (toRestrictedLorentzGroup g⁻¹.lorentz • (momentumReversal q k : Vector 3)))⁻¹ := by
  rw [toRestrictedLorentzGroup_inv_lorentz_smul_coe_momentumReversal g
    (-((parity : LorentzGroup 3) • g.translation)), ← translationPhase_neg_parity_smul ℏ g,
    coe_momentumReversal_apply, parity_smul_parity_smul]
  rfl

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

end Lorentz.ISL2C
