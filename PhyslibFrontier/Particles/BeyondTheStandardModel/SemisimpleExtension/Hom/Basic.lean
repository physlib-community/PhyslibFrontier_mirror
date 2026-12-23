/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Basic
/-!

# Morphisms of semisimple extensions of the Standard Model gauge algebra

## i. Overview

Following Allanach, Gripaios and Tooby-Smith, a morphism from one semisimple extension `G'` of
the Standard Model gauge algebra to another, `G`, is a pair `(j, i)`:

- `j : G' → G` is an embedding of Lie algebras that carries the Standard Model in `G'` to the
  Standard Model in `G`;
- `i` is the conjugation `X ↦ U X U†` of `su(n)` by a unitary matrix `U`, with `β ∘ j = i ∘ β'`.

The conjugation `i` is a unitary change of basis of the fermion fields, so it does not change the
physics. The paper takes `i` to be an inner automorphism of `su(n)`; these are exactly the
conjugations by unitary matrices.

Morphisms have identities and composites, and these obey the laws of a category. The cubic
anomaly is unchanged by the change of basis, so a subalgebra of an anomaly-free extension is
anomaly free. Equivalences, the morphisms whose embedding is onto, are in
`SemisimpleExtension.Hom.IsEquivalence`.

## ii. Key results

- `SemisimpleExtension.Hom` : a morphism `(j, i)` of semisimple extensions.
- `SemisimpleExtension.Hom.id` : the identity morphism.
- `SemisimpleExtension.Hom.comp` : the composite of morphisms.
- `SemisimpleExtension.Hom.id_comp`, `SemisimpleExtension.Hom.comp_id`,
  `SemisimpleExtension.Hom.comp_assoc` : the laws of a category.
- `SemisimpleExtension.Hom.isAnomalyFree` : a subalgebra of an anomaly-free extension is anomaly
  free.

## iii. Table of contents

- A. Morphisms
- B. Identities and composites
- C. Anomaly freedom along morphisms

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, Eq. (2), where morphisms of extensions are defined,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel Matrix

namespace SemisimpleExtension

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {G : Type*} [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]
  {G' : Type*} [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G']
  {G'' : Type*} [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
  {G''' : Type*} [LieRing G'''] [LieAlgebra ℝ G'''] [LieAlgebra.IsSemisimple ℝ G''']

/-!

## A. Morphisms

-/

/-- A morphism `(j, i)` from the semisimple extension `E'` to the semisimple extension `E`. Here
  `j` embeds the gauge algebra of `E'` in that of `E`, fixing the Standard Model, and `i` is the
  unitary change of fermion basis `X ↦ U X U†` that matches the two actions on the fermions. Two
  morphisms are equal when they have the same embedding and the same unitary matrix. -/
@[ext]
structure Hom (E' : SemisimpleExtension γ G') (E : SemisimpleExtension γ G) where
  /-- The embedding `j` of the gauge algebra of `E'` in that of `E`. -/
  toLieHom : G' →ₗ⁅ℝ⁆ G
  injective : Function.Injective toLieHom
  /-- The embedding fixes the Standard Model gauge algebra: `j ∘ α' = α`. -/
  comp_embedding : toLieHom.comp E'.embedding = E.embedding
  /-- The unitary matrix `U` of the change of fermion basis. -/
  unitary : unitaryGroup (Fin n) ℂ
  /-- The actions on the fermions agree up to the change of basis: `β ∘ j = i ∘ β'`. -/
  fermionRepresentation_apply (x : G') : E.fermionRepresentation.toLieHom (toLieHom x) =
    SULieAlgebra.conj unitary (E'.fermionRepresentation.toLieHom x)

namespace Hom

variable {E : SemisimpleExtension γ G} {E' : SemisimpleExtension γ G'}
  {E'' : SemisimpleExtension γ G''} {E''' : SemisimpleExtension γ G'''}

/-- The embedding `j` of a morphism carries each Standard Model generator in the source extension
  to the same Standard Model generator in the target extension. -/
@[simp]
lemma toLieHom_embedding (f : Hom E' E) (a : GaugeAlgebra) :
    f.toLieHom (E'.embedding a) = E.embedding a := by
  rw [← f.comp_embedding, LieHom.comp_apply]

/-- In terms of matrices, a generator `x` of the source extension acts in the target extension,
  through the embedding `j`, by `U T_x U†`. Here `T_x` is its matrix in the source extension, and
  `U` is the unitary of the morphism. -/
lemma representationMatrix_toLieHom (f : Hom E' E) (x : G') :
    E.fermionRepresentation.representationMatrix (f.toLieHom x) =
      f.unitary.1 * E'.fermionRepresentation.representationMatrix x * star f.unitary.1 := by
  rw [FermionRepresentation.representationMatrix, f.fermionRepresentation_apply,
    SULieAlgebra.val_conj_apply, FermionRepresentation.representationMatrix]

/-!

## B. Identities and composites

-/

/-- The identity morphism of a semisimple extension, with `j` the identity and `U = 1`. -/
noncomputable def id (E : SemisimpleExtension γ G) : Hom E E where
  toLieHom := LieHom.id
  injective := Function.injective_id
  comp_embedding := LieHom.id_comp _
  unitary := 1
  fermionRepresentation_apply x := by rw [map_one]; rfl

/-- The embedding `j` of the identity morphism is the identity. -/
@[simp]
lemma id_toLieHom (E : SemisimpleExtension γ G) : (Hom.id E).toLieHom = LieHom.id := rfl

/-- The unitary matrix `U` of the identity morphism is the identity matrix. -/
@[simp]
lemma id_unitary (E : SemisimpleExtension γ G) : (Hom.id E).unitary = 1 := rfl

/-- The composite of the morphism `g = (k, V)` followed by the morphism `f = (j, U)`. It is the
  morphism `(j ∘ k, U V)`. -/
noncomputable def comp (f : Hom E' E) (g : Hom E'' E') : Hom E'' E where
  toLieHom := f.toLieHom.comp g.toLieHom
  injective := f.injective.comp g.injective
  comp_embedding := LieHom.ext fun a => by
    rw [LieHom.comp_apply, LieHom.comp_apply, toLieHom_embedding, toLieHom_embedding]
  unitary := f.unitary * g.unitary
  fermionRepresentation_apply x := by
    rw [LieHom.comp_apply, f.fermionRepresentation_apply, g.fermionRepresentation_apply, map_mul,
      mul_apply_eq_comp]

/-- The embedding of the composite of two morphisms is the composite of their embeddings: first
  the embedding of the second morphism, then that of the first. -/
@[simp]
lemma comp_toLieHom (f : Hom E' E) (g : Hom E'' E') :
    (f.comp g).toLieHom = f.toLieHom.comp g.toLieHom := rfl

/-- The unitary matrix of the composite of two morphisms is the product of their unitary
  matrices, that of the first morphism times that of the second. -/
@[simp]
lemma comp_unitary (f : Hom E' E) (g : Hom E'' E') :
    (f.comp g).unitary = f.unitary * g.unitary := rfl

/-- Following a morphism by the identity morphism gives back the morphism. -/
@[simp]
lemma id_comp (f : Hom E' E) : (Hom.id E).comp f = f := by
  ext1
  · rw [comp_toLieHom, id_toLieHom, LieHom.id_comp]
  · rw [comp_unitary, id_unitary, one_mul]

/-- Following the identity morphism by a morphism gives back the morphism. -/
@[simp]
lemma comp_id (f : Hom E' E) : f.comp (Hom.id E') = f := by
  ext1
  · rw [comp_toLieHom, id_toLieHom, LieHom.comp_id]
  · rw [comp_unitary, id_unitary, mul_one]

/-- Composition of morphisms is associative. -/
lemma comp_assoc (f : Hom E' E) (g : Hom E'' E') (h : Hom E''' E'') :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext1
  · exact LieHom.ext fun _ => rfl
  · rw [comp_unitary, comp_unitary, comp_unitary, comp_unitary, mul_assoc]

/-!

## C. Anomaly freedom along morphisms

Under a morphism `(j, U)`, each representation matrix `T_x` becomes `U T_x U†`. This is a unitary
change of fermion basis, which leaves the cubic anomaly unchanged.

-/

/-- A morphism of semisimple extensions does not change the cubic anomaly of three gauge
  bosons. -/
@[simp]
lemma cubicAnomaly_toLieHom (f : Hom E' E) (a b c : G') :
    E.fermionRepresentation.cubicAnomaly (f.toLieHom a) (f.toLieHom b) (f.toLieHom c) =
      E'.fermionRepresentation.cubicAnomaly a b c :=
  E.fermionRepresentation.cubicAnomaly_eq_of_representationMatrix_eq_conj
    E'.fermionRepresentation f.unitary (f.representationMatrix_toLieHom a)
    (f.representationMatrix_toLieHom b) (f.representationMatrix_toLieHom c)

/-- If there is a morphism into an anomaly-free semisimple extension, then its source extension is
  anomaly free too. -/
lemma isAnomalyFree (f : Hom E' E) (h : E.fermionRepresentation.IsAnomalyFree) :
    E'.fermionRepresentation.IsAnomalyFree := fun a b c => by
  rw [← f.cubicAnomaly_toLieHom, h]

end Hom

end SemisimpleExtension
