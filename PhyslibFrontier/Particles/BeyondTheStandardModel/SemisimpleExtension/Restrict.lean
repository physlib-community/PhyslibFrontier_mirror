/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Hom.IsEquivalence
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
/-!

# Restricting a semisimple extension to a smaller gauge algebra

## i. Overview

Let `G` be a semisimple extension of the Standard Model gauge algebra `sm`, acting on some
fermions. Suppose a semisimple gauge algebra `H` sits in between. That is, `sm` is embedded in `H`
by a map `α`, and `H` is embedded in `G` by a map `j`, such that `j ∘ α` is the embedding of `sm`
in `G`. Then `H` is a semisimple extension too. It acts on the same fermions, each generator
acting as its image in `G` does.

This is how the algebras in the catalogue of Allanach, Gripaios and Tooby-Smith sit inside one
another. For example, a unified gauge algebra that acts alike on every generation sits inside the
direct sum of one copy of it for each generation.

The smaller extension is contained in the larger one, by a morphism that needs no change of
fermion basis. So it is anomaly free when the larger one is.

A third extension can be contained in `G` through `H`. That is, its embedding in `G` is a map `k`
into `H` followed by `j`. Then it is contained in `H`, by a morphism with the embedding `k` and the
same change of fermion basis.

## ii. Key results

- `SemisimpleExtension.restrict` : a semisimple gauge algebra between the Standard Model gauge
  algebra and an extension, as an extension.
- `SemisimpleExtension.Hom.ofRestrict` : the morphism from the smaller extension to the larger.
- `SemisimpleExtension.isAnomalyFree_restrict` : the smaller extension is anomaly free when the
  larger one is.
- `SemisimpleExtension.Hom.codRestrict` : a morphism to the larger extension whose embedding goes
  through the smaller gauge algebra, as a morphism to the smaller extension.
- `SemisimpleExtension.Hom.ofRestrict_comp_codRestrict` : followed by the morphism to the larger
  extension, it gives back the original morphism.

## iii. Table of contents

- A. The smaller extension
- B. The morphism to the larger extension
- C. Morphisms to the smaller extension

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, Eq. (2), where one extension is contained in another by an embedding `j`,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel

namespace SemisimpleExtension

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {G : Type*} [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]
  {G' : Type*} [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G']
  {H : Type*} [LieRing H] [LieAlgebra ℝ H] [LieAlgebra.IsSemisimple ℝ H]

/-!

## A. The smaller extension

-/

/-- A semisimple gauge algebra `H` between the Standard Model gauge algebra and a semisimple
  extension `E`, as a semisimple extension of its own. Here `j` embeds `H` in the gauge algebra of
  `E`, and `α` embeds the Standard Model gauge algebra in `H`. Their composite `j ∘ α` must be the
  embedding of the Standard Model gauge algebra in `E`. A generator of `H` acts on the fermions as
  its image under `j` does. -/
noncomputable def restrict (E : SemisimpleExtension γ G) (j : H →ₗ⁅ℝ⁆ G)
    (hj : Function.Injective j) (α : GaugeAlgebra →ₗ⁅ℝ⁆ H) (hα : j.comp α = E.embedding) :
    SemisimpleExtension γ H where
  embedding := α
  embedding_injective := by
    have h := E.embedding_injective
    rw [← hα, LieHom.coe_comp] at h
    exact h.of_comp
  fermionRepresentation := E.fermionRepresentation.comp j
  fermionRepresentation_injective := E.fermionRepresentation_injective.comp hj
  comp_embedding := by
    rw [← E.comp_embedding, ← hα]
    rfl

variable (E : SemisimpleExtension γ G) (j : H →ₗ⁅ℝ⁆ G) (hj : Function.Injective j)
  (α : GaugeAlgebra →ₗ⁅ℝ⁆ H) (hα : j.comp α = E.embedding)

/-- The Standard Model gauge algebra is embedded in the smaller extension by the given map `α`. -/
@[simp]
lemma restrict_embedding : (E.restrict j hj α hα).embedding = α := rfl

/-- A generator of the smaller extension acts on the fermions as its image under the embedding `j`
  does in the larger extension. -/
@[simp]
lemma restrict_fermionRepresentation :
    (E.restrict j hj α hα).fermionRepresentation = E.fermionRepresentation.comp j := rfl

/-- A gauge algebra between the Standard Model gauge algebra and an anomaly-free extension is
  anomaly free. -/
lemma isAnomalyFree_restrict (hE : E.fermionRepresentation.IsAnomalyFree) :
    (E.restrict j hj α hα).fermionRepresentation.IsAnomalyFree :=
  hE.comp j

/-!

## B. The morphism to the larger extension

-/

/-- The morphism from the smaller extension `E.restrict j hj α hα` to the extension `E`. Its
  embedding `toLieHom` is the embedding `j` of the smaller gauge algebra in the larger. Its
  unitary matrix `unitary` is the identity, so no change of fermion basis is needed. -/
noncomputable def Hom.ofRestrict : Hom (E.restrict j hj α hα) E where
  toLieHom := j
  injective := hj
  comp_embedding := hα
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The embedding of the smaller extension in the larger is the given map `j`. -/
@[simp]
lemma Hom.ofRestrict_toLieHom : (Hom.ofRestrict E j hj α hα).toLieHom = j := rfl

/-- The embedding of the smaller extension in the larger needs no change of fermion basis. -/
@[simp]
lemma Hom.ofRestrict_unitary : (Hom.ofRestrict E j hj α hα).unitary = 1 := rfl

/-- The smaller extension is equivalent to the larger exactly when the embedding `j` of its gauge
  algebra is onto. -/
lemma Hom.isEquivalence_ofRestrict_iff :
    (Hom.ofRestrict E j hj α hα).IsEquivalence ↔ Function.Surjective j := Iff.rfl

/-!

## C. Morphisms to the smaller extension

-/

variable {E} {E' : SemisimpleExtension γ G'} (f : Hom E' E) (k : G' →ₗ⁅ℝ⁆ H)
  (hk : j.comp k = f.toLieHom)

/-- A morphism `f` to the larger extension `E`, as a morphism to the smaller extension
  `E.restrict j hj α hα`. The embedding of `f` must be a map `k` into the smaller gauge algebra
  followed by `j`. The new morphism has the embedding `k` and the unitary matrix of `f`. -/
noncomputable def Hom.codRestrict : Hom E' (E.restrict j hj α hα) where
  toLieHom := k
  injective := by
    have h := f.injective
    rw [← hk, LieHom.coe_comp] at h
    exact h.of_comp
  comp_embedding := LieHom.ext fun a => hj <| by
    rw [LieHom.comp_apply, ← LieHom.comp_apply j k, hk, f.toLieHom_embedding, restrict_embedding,
      ← hα, LieHom.comp_apply]
  unitary := f.unitary
  fermionRepresentation_apply x := by
    rw [← f.fermionRepresentation_apply, ← hk]
    rfl

/-- The embedding of the morphism to the smaller extension is the given map `k`. -/
@[simp]
lemma Hom.codRestrict_toLieHom : (f.codRestrict j hj α hα k hk).toLieHom = k := rfl

/-- The morphism to the smaller extension has the same change of fermion basis as the morphism to
  the larger extension. -/
@[simp]
lemma Hom.codRestrict_unitary : (f.codRestrict j hj α hα k hk).unitary = f.unitary := rfl

/-- The morphism to the smaller extension, followed by the morphism from the smaller extension to
  the larger, is the original morphism to the larger extension. -/
@[simp]
lemma Hom.ofRestrict_comp_codRestrict :
    (Hom.ofRestrict E j hj α hα).comp (f.codRestrict j hj α hα k hk) = f := by
  ext1
  · exact hk
  · rw [comp_unitary, ofRestrict_unitary, codRestrict_unitary, one_mul]

end SemisimpleExtension
