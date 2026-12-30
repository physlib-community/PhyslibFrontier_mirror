/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Topology.Algebra.Group.Matrix
public import Physlib.Relativity.SL2C.Cover
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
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

We give the cover the product topology of spacetime and `SL(2, ℂ)`. Composition, inversion
and the action on events are continuous in this topology.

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
- `Lorentz.ISL2C.continuous_iff` : continuity amounts to continuity of both parts.
## iii. Table of contents

- A. The group
- B. Translations and `SL(2, ℂ)` transformations
- C. The action on spacetime
- D. The double cover of the restricted Poincaré group
- E. Invariance of the d'Alembertian and the Klein–Gordon equation
- F. Topology of the cover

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
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 5, pp. 168–184, the reduction of the representations up to a phase to
  two-valued representations of the inhomogeneous Lorentz group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/168>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the unitary representations of the
  inhomogeneous Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

open scoped Lorentz.Vector

namespace Lorentz

open MatrixGroups

/-!

## A. The group

-/

/-- The inhomogeneous `SL(2, ℂ)`, written `ISL(2, ℂ)`, is the double cover of the restricted
Poincaré group in `3 + 1` dimensions. An element is a spacetime translation together with an
`SL(2, ℂ)` matrix, which gives the Lorentz part of the transformation. -/
@[ext]
structure ISL2C where
  /-- The spacetime translation. -/
  translation : SpaceTime 3
  /-- The `SL(2, ℂ)` matrix, which acts on spacetime by the Lorentz transformation that
  `SL2C.toLorentzGroup` assigns to it. -/
  lorentz : SL(2, ℂ)

namespace ISL2C

open SL2C

/-- The product of two elements of `ISL(2, ℂ)` is the composition of their Poincaré
transformations, with the right factor applied first. -/
instance : Mul ISL2C :=
  ⟨fun g h => ⟨g.translation + toLorentzGroup g.lorentz • h.translation, g.lorentz * h.lorentz⟩⟩

/-- The identity of `ISL(2, ℂ)` has no translation and the identity matrix. -/
instance : One ISL2C := ⟨⟨0, 1⟩⟩

/-- The inverse of an element of `ISL(2, ℂ)` undoes its Poincaré transformation. -/
instance : Inv ISL2C :=
  ⟨fun g => ⟨-(toLorentzGroup g.lorentz⁻¹ • g.translation), g.lorentz⁻¹⟩⟩

/-- The translation of a product is the translation of the left factor plus the translation of
the right factor, Lorentz transformed by the left factor. -/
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

/-- The translation of an inverse is minus the translation, Lorentz transformed by the inverse
matrix. -/
@[simp]
lemma translation_inv (g : ISL2C) :
    g⁻¹.translation = -(toLorentzGroup g.lorentz⁻¹ • g.translation) := rfl

/-- The `SL(2, ℂ)` matrix of an inverse is the inverse matrix. -/
@[simp]
lemma lorentz_inv (g : ISL2C) : g⁻¹.lorentz = g.lorentz⁻¹ := rfl

/-- `ISL(2, ℂ)` is a group under the composition of Poincaré transformations. -/
instance : Group ISL2C where
  mul_assoc g h k := by ext1 <;> simp [mul_smul, smul_add, add_assoc, mul_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1 <;> simp

/-- The projection to `SL(2, ℂ)`, which forgets the translation. -/
def toSL2C : ISL2C →* SL(2, ℂ) where
  toFun g := g.lorentz
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The projection to `SL(2, ℂ)` gives the matrix of the element. -/
@[simp]
lemma toSL2C_apply (g : ISL2C) : toSL2C g = g.lorentz := rfl

/-!

## B. Translations and `SL(2, ℂ)` transformations

-/

/-- The pure translation of spacetime by a four-vector, the element of `ISL(2, ℂ)` with this
translation and the identity matrix. -/
def ofTranslation (a : SpaceTime 3) : ISL2C := ⟨a, 1⟩

/-- A pure translation has the translation it is built from. -/
@[simp]
lemma translation_ofTranslation (a : SpaceTime 3) : (ofTranslation a).translation = a := rfl

/-- A pure translation has the identity matrix. -/
@[simp]
lemma lorentz_ofTranslation (a : SpaceTime 3) : (ofTranslation a).lorentz = 1 := rfl

/-- Composing two pure translations gives the pure translation by the sum of their
four-vectors. -/
lemma ofTranslation_add (a b : SpaceTime 3) :
    ofTranslation (a + b) = ofTranslation a * ofTranslation b := by
  ext1 <;> simp

/-- Translating by zero is the identity. -/
@[simp]
lemma ofTranslation_zero : ofTranslation 0 = 1 := rfl

/-- The elements with the identity matrix are exactly the pure translations. -/
lemma toSL2C_eq_one_iff (g : ISL2C) : toSL2C g = 1 ↔ g = ofTranslation g.translation := by
  simp [ISL2C.ext_iff]

/-- The pure `SL(2, ℂ)` transformation of a matrix, the element of `ISL(2, ℂ)` with this matrix
and no translation. -/
def ofSL2C : SL(2, ℂ) →* ISL2C where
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

/-- Every element of `ISL(2, ℂ)` is the pure `SL(2, ℂ)` transformation by its matrix followed by
the pure translation by its translation. -/
lemma ofTranslation_mul_ofSL2C (g : ISL2C) :
    ofTranslation g.translation * ofSL2C g.lorentz = g := by
  ext1 <;> simp

/-- Conjugating a pure translation by a pure `SL(2, ℂ)` transformation gives the pure translation
by the Lorentz-transformed four-vector. -/
lemma ofSL2C_mul_ofTranslation_mul_inv (A : SL(2, ℂ)) (a : SpaceTime 3) :
    ofSL2C A * ofTranslation a * (ofSL2C A)⁻¹ = ofTranslation (toLorentzGroup A • a) := by
  ext1 <;> simp

/-!

## C. The action on spacetime

-/

/-- An element of `ISL(2, ℂ)` acts on spacetime by its Lorentz transformation followed by its
translation. -/
instance : SMul ISL2C (SpaceTime 3) :=
  ⟨fun g x => toLorentzGroup g.lorentz • x + g.translation⟩

/-- An element of `ISL(2, ℂ)` maps an event to its Lorentz transform plus the translation of the
element. -/
lemma smul_def (g : ISL2C) (x : SpaceTime 3) :
    g • x = toLorentzGroup g.lorentz • x + g.translation := rfl

/-- Acting on spacetime by a product of two elements of `ISL(2, ℂ)` is acting by the right
factor and then by the left factor. -/
instance : MulAction ISL2C (SpaceTime 3) where
  one_smul x := by rw [smul_def, lorentz_one, map_one, one_smul, translation_one, add_zero]
  mul_smul g h x := by
    rw [smul_def, smul_def, smul_def, lorentz_mul, translation_mul, map_mul, mul_smul, smul_add,
      add_comm g.translation, add_assoc]

/-- A pure translation moves every event by the same four-vector. -/
@[simp]
lemma ofTranslation_smul (a x : SpaceTime 3) : ofTranslation a • x = x + a := by
  rw [smul_def, lorentz_ofTranslation, map_one, one_smul, translation_ofTranslation]

/-- A pure `SL(2, ℂ)` transformation acts on spacetime by its Lorentz transformation. -/
@[simp]
lemma ofSL2C_smul (A : SL(2, ℂ)) (x : SpaceTime 3) : ofSL2C A • x = toLorentzGroup A • x := by
  rw [smul_def, lorentz_ofSL2C, translation_ofSL2C, add_zero]

/-- The separation of two events transforms by the Lorentz part of an element of `ISL(2, ℂ)`
alone. -/
lemma smul_sub_smul (g : ISL2C) (x y : SpaceTime 3) :
    g • x - g • y = toLorentzGroup g.lorentz • (x - y) := by
  rw [smul_def, smul_def, add_sub_add_right_eq_sub, smul_sub]

/-- Every element of `ISL(2, ℂ)` preserves the Minkowski interval between two events. -/
lemma minkowskiProduct_smul_sub_smul (g : ISL2C) (x y : SpaceTime 3) :
    ⟪g • x - g • y, g • x - g • y⟫ₘ = ⟪x - y, x - y⟫ₘ := by
  rw [smul_sub_smul, Vector.minkowskiProduct_invariant]

/-- Every element of `ISL(2, ℂ)` preserves the causal order between two events. -/
lemma causallyFollows_smul_iff (g : ISL2C) {x y : SpaceTime 3} :
    Vector.causallyFollows (g • x) (g • y) ↔ Vector.causallyFollows x y := by
  rw [smul_def, smul_def, Vector.causallyFollows_add_right_iff,
    Vector.causallyFollows_lorentzGroup_smul_iff (toLorentzGroup_isOrthochronous g.lorentz)]

open Dimension UnitDependent LTMCTUnitChoices in
/-- The action on spacetime does not depend on the choice of units, when events and translations
are both measured in units of length. -/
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
its matrix is `1` or `-1`. -/
lemma forall_smul_eq_self_iff (g : ISL2C) :
    (∀ x : SpaceTime 3, g • x = x) ↔ g.translation = 0 ∧ (g.lorentz.1 = 1 ∨ g.lorentz.1 = -1) := by
  rw [← toLorentzGroup_eq_one_iff]
  refine ⟨fun h => ?_, fun ⟨ha, hΛ⟩ x => by rw [smul_def, ha, hΛ, one_smul, add_zero]⟩
  have ha : g.translation = 0 := by simpa [smul_def] using h 0
  refine ⟨ha, FaithfulSMul.eq_of_smul_eq_smul fun x : SpaceTime 3 => ?_⟩
  simpa only [smul_def, ha, add_zero, one_smul] using h x

/-- Every restricted Poincaré transformation, a restricted Lorentz transformation followed by a
translation, is the action of an element of `ISL(2, ℂ)`. -/
lemma exists_smul_eq_lorentzGroup_smul_add (Λ : LorentzGroup.restricted 3) (a : SpaceTime 3) :
    ∃ g : ISL2C, ∀ x : SpaceTime 3, g • x = Λ.1 • x + a := by
  obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
  exact ⟨⟨a, A⟩, smul_def _⟩

/-!

## E. Invariance of the d'Alembertian and the Klein–Gordon equation

-/

/-- The d'Alembertian of a twice continuously differentiable field composed with the action of an
element of `ISL(2, ℂ)` is the d'Alembertian of the field at the transformed event. -/
lemma dAlembertian_comp_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : SpaceTime 3 → M} (hf : ContDiff ℝ 2 f) (g : ISL2C) (x : SpaceTime 3) :
    SpaceTime.dAlembertian (fun y => f (g • y)) x = SpaceTime.dAlembertian f (g • x) := by
  have hf' : ContDiff ℝ 2 fun z => f (z + g.translation) :=
    hf.comp (contDiff_id.add contDiff_const)
  simp only [smul_def]
  rw [SpaceTime.dAlembertian_comp_lorentz_action hf', SpaceTime.dAlembertian_comp_add]

/-- Composing a solution of the Klein–Gordon equation with the action of an element of
`ISL(2, ℂ)` gives another solution with the same mass. Here a solution is a twice continuously
differentiable field whose d'Alembertian is a constant multiple of the field. -/
lemma dAlembertian_comp_smul_eq_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : SpaceTime 3 → M} (hf : ContDiff ℝ 2 f) {a : ℝ}
    (h : SpaceTime.dAlembertian f = a • f) (g : ISL2C) :
    SpaceTime.dAlembertian (fun y => f (g • y)) = a • fun y => f (g • y) := by
  funext x
  rw [dAlembertian_comp_smul hf g x, h, Pi.smul_apply, Pi.smul_apply]

/-!

## F. Topology of the cover

-/

/-- The product topology of spacetime and `SL(2, ℂ)` on the Poincaré cover. -/
instance : TopologicalSpace ISL2C :=
  TopologicalSpace.induced (fun g : ISL2C => (g.translation, g.lorentz)) inferInstance

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ISL2C} :
    Continuous f ↔ (Continuous fun x => (f x).translation) ∧
      Continuous fun x => (f x).lorentz := by
  rw [continuous_induced_rng, continuous_prodMk]
  rfl

@[fun_prop]
lemma continuous_translation : Continuous translation := (continuous_iff.mp continuous_id).1

@[fun_prop]
lemma continuous_lorentz : Continuous lorentz := (continuous_iff.mp continuous_id).2

@[fun_prop]
lemma continuous_toSL2C : Continuous toSL2C := continuous_lorentz

@[fun_prop]
lemma continuous_ofTranslation : Continuous ofTranslation :=
  continuous_iff.mpr ⟨continuous_id, continuous_const⟩

@[fun_prop]
lemma continuous_ofSL2C : Continuous ofSL2C :=
  continuous_iff.mpr ⟨continuous_const, continuous_id⟩

/-- Splitting an element into its translation and its `SL(2, ℂ)` matrix identifies the Poincaré
cover with the product of spacetime and `SL(2, ℂ)`. -/
lemma isHomeomorph_translation_lorentz :
    IsHomeomorph (fun g : ISL2C => (g.translation, g.lorentz)) := by
  let e : ISL2C ≃ₜ SpaceTime 3 × SL(2, ℂ) :=
    { toFun := fun g => (g.translation, g.lorentz)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_translation.prodMk continuous_lorentz
      continuous_invFun := continuous_iff.mpr ⟨continuous_fst, continuous_snd⟩ }
  exact e.isHomeomorph

instance : T2Space ISL2C := isHomeomorph_translation_lorentz.isEmbedding.t2Space

instance : SecondCountableTopology ISL2C :=
  isHomeomorph_translation_lorentz.isEmbedding.secondCountableTopology

instance : LocallyCompactSpace ISL2C :=
  isHomeomorph_translation_lorentz.homeomorph.isClosedEmbedding.locallyCompactSpace

attribute [local fun_prop] continuous_toLorentzGroup

/-- Composition and inversion of lifted Poincaré transformations are continuous. -/
instance : IsTopologicalGroup ISL2C where
  continuous_mul := by
    rw [continuous_iff]
    simp only [translation_mul, lorentz_mul]
    constructor <;> fun_prop
  continuous_inv := by
    rw [continuous_iff]
    simp only [translation_inv, lorentz_inv]
    constructor <;> fun_prop

/-- The image of a spacetime event under an element of the Poincaré cover `ISL(2, ℂ)` depends
continuously on the element and the event. -/
instance : ContinuousSMul ISL2C (SpaceTime 3) where
  continuous_smul := by
    simp only [smul_def]
    fun_prop

end ISL2C

end Lorentz
