/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.Cover
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# The inhomogeneous SL(2, ℂ)

## i. Overview

A Poincaré transformation of spacetime is a Lorentz transformation followed by a translation,
`x ↦ Λ x + a`. In quantum mechanics a symmetry acts on states only up to a phase. The particles
of half-integer spin, such as the electron, carry representations of the double cover of the
restricted Poincaré group, not of the group itself. In `3 + 1` dimensions this double cover is
the inhomogeneous `SL(2, ℂ)`, written `ISL(2, ℂ)`. It is also the universal cover. Wigner's
classification of the particles is the classification of its unitary irreducible representations.

An element of `ISL(2, ℂ)` is a pair `⟨a, A⟩ : ISL2C` of a spacetime translation `a` and a matrix
`A` in `SL(2, ℂ)`. The matrix acts on spacetime through Physlib's covering map
`Lorentz.SL2C.toLorentzGroup`, written `Λ(A)` in this overview. The pair acts by
`x ↦ Λ(A) x + a`. Composing two such maps gives the group law
`⟨a, A⟩ * ⟨b, B⟩ = ⟨a + Λ(A) b, A * B⟩`. So the Lorentz part acts on the translations, and
`ISL(2, ℂ)` is the semidirect product `ℝ^{1,3} ⋊ SL(2, ℂ)`.

In this module we define `ISL(2, ℂ)`, its group law and its action on spacetime. Every element is
a translation times a pure `SL(2, ℂ)` transformation. The action preserves the Minkowski interval
and the causal order. Exactly the elements `⟨0, 1⟩` and `⟨0, -1⟩` act trivially, and every
restricted Poincaré transformation comes from an element. So `ISL(2, ℂ)` is a double cover of the
restricted Poincaré group.

The d'Alembertian `SpaceTime.dAlembertian` is invariant under this action. So composing a
solution of the Klein–Gordon equation with the action of an element gives another solution, with
the same mass. This is the spacetime side of the massive spin-zero representations.

## ii. Key results

- `Lorentz.ISL2C` : the inhomogeneous `SL(2, ℂ)`, the double cover of the restricted Poincaré
  group.
- `Lorentz.ISL2C.ofTranslation_mul_ofSL2C` : every element is a translation after a pure
  `SL(2, ℂ)` transformation.
- `Lorentz.ISL2C.ofSL2C_mul_ofTranslation_mul_inv` : conjugating a translation by a pure
  `SL(2, ℂ)` transformation Lorentz transforms it.
- `Lorentz.ISL2C.smul_def` : the action of an element on spacetime, a Lorentz transformation
  followed by a translation.
- `Lorentz.ISL2C.minkowskiProduct_smul_sub_smul` : the action preserves the Minkowski interval.
- `Lorentz.ISL2C.causallyFollows_smul_iff` : the action preserves the causal order.
- `Lorentz.ISL2C.forall_smul_eq_self_iff` : only `⟨0, 1⟩` and `⟨0, -1⟩` act trivially.
- `Lorentz.ISL2C.exists_smul_eq_lorentzGroup_smul_add` : every restricted Poincaré
  transformation comes from an element of `ISL(2, ℂ)`.
- `Lorentz.ISL2C.dAlembertian_comp_smul` : the d'Alembertian is invariant under the action.
- `Lorentz.ISL2C.dAlembertian_comp_smul_eq_smul` : the Klein–Gordon equation is invariant under
  the action.

## iii. Table of contents

- A. The group
- B. Translations and `SL(2, ℂ)` transformations
- C. The action on spacetime
- D. The double cover of the restricted Poincaré group
- E. Invariance of the d'Alembertian and the Klein–Gordon equation

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, the Poincaré group as a semidirect product.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, the universal covering of the Lorentz group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the Klein–Gordon equation for the massive spin-zero representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

open scoped Lorentz.Vector

namespace Lorentz

open MatrixGroups

/-!

## A. The group

-/

/-- The inhomogeneous `SL(2, ℂ)`, written `ISL(2, ℂ)`: the double cover, and universal cover, of
the restricted Poincaré group in `3 + 1` dimensions. An element is a spacetime translation
together with an `SL(2, ℂ)` matrix. The matrix covers the Lorentz part of the transformation. -/
@[ext]
structure ISL2C where
  /-- The spacetime translation. -/
  translation : SpaceTime 3
  /-- The `SL(2, ℂ)` matrix. It acts on spacetime by the Lorentz transformation
  `SL2C.toLorentzGroup` gives it. -/
  lorentz : SL(2, ℂ)

namespace ISL2C

open SL2C

/-- The product `g * h` applies `h` first, then `g`. Its translation is
`g.translation + toLorentzGroup g.lorentz • h.translation`, and its matrix is
`g.lorentz * h.lorentz`. -/
noncomputable instance : Mul ISL2C :=
  ⟨fun g h => ⟨g.translation + toLorentzGroup g.lorentz • h.translation, g.lorentz * h.lorentz⟩⟩

/-- The identity `⟨0, 1⟩`: no translation and no Lorentz transformation. -/
instance : One ISL2C := ⟨⟨0, 1⟩⟩

/-- The inverse `g⁻¹` undoes `g`. Its translation is
`-(toLorentzGroup g.lorentz⁻¹ • g.translation)`, and its matrix is `g.lorentz⁻¹`. -/
noncomputable instance : Inv ISL2C :=
  ⟨fun g => ⟨-(toLorentzGroup g.lorentz⁻¹ • g.translation), g.lorentz⁻¹⟩⟩

/-- The translation of `g * h` is the translation of `g` plus the translation of `h`, Lorentz
transformed by `g.lorentz`. -/
@[simp]
lemma translation_mul (g h : ISL2C) :
    (g * h).translation = g.translation + toLorentzGroup g.lorentz • h.translation := rfl

/-- The `SL(2, ℂ)` matrix of a product is the product of the matrices. -/
@[simp]
lemma lorentz_mul (g h : ISL2C) : (g * h).lorentz = g.lorentz * h.lorentz := rfl

/-- The identity has no translation. -/
@[simp]
lemma translation_one : (1 : ISL2C).translation = 0 := rfl

/-- The `SL(2, ℂ)` matrix of the identity is the identity matrix. -/
@[simp]
lemma lorentz_one : (1 : ISL2C).lorentz = 1 := rfl

/-- The inverse translation is minus the inverse Lorentz transform of the translation. -/
@[simp]
lemma translation_inv (g : ISL2C) :
    g⁻¹.translation = -(toLorentzGroup g.lorentz⁻¹ • g.translation) := rfl

/-- The `SL(2, ℂ)` matrix of an inverse is the inverse matrix. -/
@[simp]
lemma lorentz_inv (g : ISL2C) : g⁻¹.lorentz = g.lorentz⁻¹ := rfl

/-- `ISL(2, ℂ)` is a group: composing two transformations is associative, the identity `⟨0, 1⟩`
changes nothing, and every transformation can be undone. -/
noncomputable instance : Group ISL2C where
  mul_assoc g h k := by
    ext1
    · simp [mul_smul, smul_add, add_assoc]
    · simp [mul_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by
    ext1
    · simp
    · simp

/-- The projection to `SL(2, ℂ)`, which forgets the translation. -/
noncomputable def toSL2C : ISL2C →* SL(2, ℂ) where
  toFun g := g.lorentz
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The projection to `SL(2, ℂ)` gives the matrix of the element. -/
@[simp]
lemma toSL2C_apply (g : ISL2C) : toSL2C g = g.lorentz := rfl

/-!

## B. Translations and `SL(2, ℂ)` transformations

-/

/-- The pure translation of spacetime by `a`, the element `⟨a, 1⟩` with the identity matrix. -/
noncomputable def ofTranslation (a : SpaceTime 3) : ISL2C := ⟨a, 1⟩

/-- A pure translation has the translation it is built from. -/
@[simp]
lemma translation_ofTranslation (a : SpaceTime 3) : (ofTranslation a).translation = a := rfl

/-- A pure translation has the identity matrix. -/
@[simp]
lemma lorentz_ofTranslation (a : SpaceTime 3) : (ofTranslation a).lorentz = 1 := rfl

/-- Composing the translations by `a` and `b` gives the translation by `a + b`. -/
lemma ofTranslation_add (a b : SpaceTime 3) :
    ofTranslation (a + b) = ofTranslation a * ofTranslation b := by
  ext1 <;> simp

/-- Translating by zero is the identity. -/
@[simp]
lemma ofTranslation_zero : ofTranslation 0 = 1 := rfl

/-- The elements with the identity matrix are exactly the pure translations. -/
lemma toSL2C_eq_one_iff (g : ISL2C) : toSL2C g = 1 ↔ g = ofTranslation g.translation := by
  refine ⟨fun h => ?_, fun h => by rw [h, toSL2C_apply, lorentz_ofTranslation]⟩
  ext1
  · rfl
  · exact h

/-- The pure `SL(2, ℂ)` transformation `⟨0, A⟩` of the matrix `A`, with no translation. As a map
of spacetime it is the Lorentz transformation `toLorentzGroup A`. -/
noncomputable def ofSL2C : SL(2, ℂ) →* ISL2C where
  toFun A := ⟨0, A⟩
  map_one' := rfl
  map_mul' A B := by ext1 <;> simp

/-- A pure `SL(2, ℂ)` transformation has no translation. -/
@[simp]
lemma translation_ofSL2C (A : SL(2, ℂ)) : (ofSL2C A).translation = 0 := rfl

/-- A pure `SL(2, ℂ)` transformation has the matrix it is built from. -/
@[simp]
lemma lorentz_ofSL2C (A : SL(2, ℂ)) : (ofSL2C A).lorentz = A := rfl

/-- The projection to `SL(2, ℂ)` undoes the inclusion of the pure `SL(2, ℂ)` transformations. -/
@[simp]
lemma toSL2C_ofSL2C (A : SL(2, ℂ)) : toSL2C (ofSL2C A) = A := rfl

/-- Every element `g` is the pure `SL(2, ℂ)` transformation by `g.lorentz` followed by the
translation by `g.translation`. -/
lemma ofTranslation_mul_ofSL2C (g : ISL2C) :
    ofTranslation g.translation * ofSL2C g.lorentz = g := by
  ext1 <;> simp

/-- Conjugating the translation by `a` with the pure `SL(2, ℂ)` transformation `ofSL2C A` gives
the translation by `toLorentzGroup A • a`. So the Lorentz transformations act on the
translations, which makes `ISL(2, ℂ)` a semidirect product. -/
lemma ofSL2C_mul_ofTranslation_mul_inv (A : SL(2, ℂ)) (a : SpaceTime 3) :
    ofSL2C A * ofTranslation a * (ofSL2C A)⁻¹ = ofTranslation (toLorentzGroup A • a) := by
  ext1 <;> simp

/-!

## C. The action on spacetime

-/

/-- `ISL(2, ℂ)` acts on spacetime by `g • x = toLorentzGroup g.lorentz • x + g.translation`: the
Lorentz transformation of `g`, followed by its translation. -/
noncomputable instance : SMul ISL2C (SpaceTime 3) :=
  ⟨fun g x => toLorentzGroup g.lorentz • x + g.translation⟩

/-- The element `g` maps the event `x` to `toLorentzGroup g.lorentz • x + g.translation`. -/
lemma smul_def (g : ISL2C) (x : SpaceTime 3) :
    g • x = toLorentzGroup g.lorentz • x + g.translation := rfl

/-- The action on spacetime is a group action: the identity moves nothing, and acting by a
product is acting by each factor in turn. -/
noncomputable instance : MulAction ISL2C (SpaceTime 3) where
  one_smul x := by rw [smul_def, lorentz_one, map_one, one_smul, translation_one, add_zero]
  mul_smul g h x := by
    rw [smul_def, smul_def, smul_def, lorentz_mul, translation_mul, map_mul, mul_smul, smul_add,
      add_comm g.translation, add_assoc]

/-- A pure translation moves every event by the same vector. -/
@[simp]
lemma ofTranslation_smul (a x : SpaceTime 3) : ofTranslation a • x = x + a := by
  rw [smul_def, lorentz_ofTranslation, map_one, one_smul, translation_ofTranslation]

/-- A pure `SL(2, ℂ)` transformation acts on spacetime by its Lorentz transformation. -/
@[simp]
lemma ofSL2C_smul (A : SL(2, ℂ)) (x : SpaceTime 3) : ofSL2C A • x = toLorentzGroup A • x := by
  rw [smul_def, lorentz_ofSL2C, translation_ofSL2C, add_zero]

/-- The separation of two events transforms by the Lorentz part only: the translation cancels. -/
lemma smul_sub_smul (g : ISL2C) (x y : SpaceTime 3) :
    g • x - g • y = toLorentzGroup g.lorentz • (x - y) := by
  rw [smul_def, smul_def, add_sub_add_right_eq_sub, smul_sub]

/-- Every element of `ISL(2, ℂ)` preserves the Minkowski interval between two events. -/
lemma minkowskiProduct_smul_sub_smul (g : ISL2C) (x y : SpaceTime 3) :
    ⟪g • x - g • y, g • x - g • y⟫ₘ = ⟪x - y, x - y⟫ₘ := by
  rw [smul_sub_smul, Vector.minkowskiProduct_invariant]

/-- Every element of `ISL(2, ℂ)` preserves the causal order: the event `g • y` is in the causal
future of `g • x` exactly when `y` is in the causal future of `x`. The Lorentz part is
orthochronous, and translations do not change the causal order. -/
lemma causallyFollows_smul_iff (g : ISL2C) {x y : SpaceTime 3} :
    Vector.causallyFollows (g • x) (g • y) ↔ Vector.causallyFollows x y := by
  rw [smul_def, smul_def, Vector.causallyFollows_add_right_iff,
    Vector.causallyFollows_lorentzGroup_smul_iff (toLorentzGroup_isOrthochronous g.lorentz)]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The action on spacetime is independent of units: events and translations are both measured
in units of length, and the Lorentz part has no dimension. -/
lemma smul_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (a x : WithDim L𝓭 (SpaceTime 3)) =>
      (⟨(⟨a.val, A⟩ : ISL2C) • x.val⟩ : WithDim L𝓭 (SpaceTime 3))) := by
  intro u v
  funext a x
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, smul_def, NNReal.smul_def]
  rw [← Vector.actionCLM_apply, map_smul, Vector.actionCLM_apply, ← smul_add, smul_smul,
    ← NNReal.coe_mul, dimScale_mul_symm, NNReal.coe_one, one_smul]

/-!

## D. The double cover of the restricted Poincaré group

-/

/-- An element of `ISL(2, ℂ)` leaves every event in place exactly when it has no translation and
its matrix is `1` or `-1`. So two elements act on spacetime in the same way exactly when they
differ by the sign of their matrix: `ISL(2, ℂ)` covers the Poincaré transformations twice. -/
lemma forall_smul_eq_self_iff (g : ISL2C) :
    (∀ x : SpaceTime 3, g • x = x) ↔ g.translation = 0 ∧ (g.lorentz.1 = 1 ∨ g.lorentz.1 = -1) := by
  rw [← toLorentzGroup_eq_one_iff]
  constructor
  · intro h
    have ha : g.translation = 0 := by simpa [smul_def] using h 0
    refine ⟨ha, Subtype.ext ?_⟩
    ext μ ν
    have hν := congrArg (· μ) (h (Vector.basis ν))
    simp only [smul_def, ha, add_zero, Vector.smul_basis, Vector.apply_sum, Vector.apply_smul,
      Vector.basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hν
    rw [hν]
    by_cases hμν : μ = ν
    · simp [hμν]
    · simp [hμν, Ne.symm hμν]
  · rintro ⟨ha, hΛ⟩ x
    rw [smul_def, ha, hΛ, one_smul, add_zero]

/-- Every restricted Poincaré transformation `x ↦ Λ.1 • x + a` is the action of an element of
`ISL(2, ℂ)`, because `SL(2, ℂ)` covers the restricted Lorentz group. -/
lemma exists_smul_eq_lorentzGroup_smul_add (Λ : LorentzGroup.restricted 3) (a : SpaceTime 3) :
    ∃ g : ISL2C, ∀ x : SpaceTime 3, g • x = Λ.1 • x + a := by
  obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
  exact ⟨⟨a, A⟩, fun x => rfl⟩

/-!

## E. Invariance of the d'Alembertian and the Klein–Gordon equation

-/

/-- The d'Alembertian is invariant under `ISL(2, ℂ)`. Take a twice continuously differentiable
field and an element `g` of `ISL(2, ℂ)`. At an event `x`, the d'Alembertian of the field composed
with the action of `g` is the d'Alembertian of the field at the transformed event `g • x`. -/
lemma dAlembertian_comp_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : SpaceTime 3 → M} (hf : ContDiff ℝ 2 f) (g : ISL2C) (x : SpaceTime 3) :
    SpaceTime.dAlembertian (fun y => f (g • y)) x = SpaceTime.dAlembertian f (g • x) := by
  have hshift : (fun y => f (g • y)) =
      fun y => (fun z => f (z - -g.translation)) (toLorentzGroup g.lorentz • y) := by
    funext y
    simp only [smul_def, sub_neg_eq_add]
  have hf' : ContDiff ℝ 2 (fun z => f (z - -g.translation)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  rw [hshift, SpaceTime.dAlembertian_comp_lorentz_action hf', SpaceTime.dAlembertian_comp_sub]
  simp only [sub_neg_eq_add, smul_def]

/-- A twice continuously differentiable field whose d'Alembertian is the constant `a` times the
field, such as a solution of the Klein–Gordon equation, gives another such field when composed
with the action of an element `g` of `ISL(2, ℂ)`. So the Klein–Gordon equation is invariant
under `ISL(2, ℂ)`, and so under the restricted Poincaré group. -/
lemma dAlembertian_comp_smul_eq_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : SpaceTime 3 → M} (hf : ContDiff ℝ 2 f) {a : ℝ}
    (h : SpaceTime.dAlembertian f = a • f) (g : ISL2C) :
    SpaceTime.dAlembertian (fun y => f (g • y)) = a • fun y => f (g • y) := by
  funext x
  rw [dAlembertian_comp_smul hf g x, h]
  rfl

end ISL2C

end Lorentz
