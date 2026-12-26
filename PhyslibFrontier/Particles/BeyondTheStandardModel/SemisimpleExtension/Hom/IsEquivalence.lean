/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Hom.Basic
/-!

# Equivalences of semisimple extensions of the Standard Model gauge algebra

## i. Overview

Following Allanach, Gripaios and Tooby-Smith, a morphism `(j, i)` of semisimple extensions of the
Standard Model gauge algebra is an equivalence when its embedding `j` is onto. The two extensions
are then the same gauge algebra, acting on the fermions in the same way up to a unitary change of
basis, so they describe the same physics.

Identities and composites of equivalences are equivalences, and every equivalence has an inverse.
If each of two extensions embeds in the other, they are equivalent, since their gauge algebras are
finite-dimensional.
Two equivalent extensions are either both anomaly free or both anomalous.

## ii. Key results

- `SemisimpleExtension.Hom.IsEquivalence` : a morphism whose embedding `j` is onto.
- `SemisimpleExtension.Hom.not_isEquivalence_of_apply_ne` : a morphism is not an equivalence when
  two components agree on every generator in its image but differ on some generator of the larger
  gauge algebra.
- `SemisimpleExtension.Hom.isEquivalence_of_hom` : if each of two extensions embeds in the
  other, they are equivalent.
- `SemisimpleExtension.Hom.symm` : the inverse of an equivalence.
- `SemisimpleExtension.Hom.IsEquivalence.isAnomalyFree_iff` : equivalent extensions are both
  anomaly free or both anomalous.

## iii. Table of contents

- A. Equivalences
- B. The inverse of an equivalence
- C. Anomaly freedom of equivalent extensions

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, where equivalences of extensions are defined,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel Matrix

namespace SemisimpleExtension

namespace Hom

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {G : Type*} [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]
  {G' : Type*} [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G']
  {G'' : Type*} [LieRing G''] [LieAlgebra ℝ G''] [LieAlgebra.IsSemisimple ℝ G'']
  {E : SemisimpleExtension γ G} {E' : SemisimpleExtension γ G'}
  {E'' : SemisimpleExtension γ G''}

/-!

## A. Equivalences

-/

/-- A morphism of semisimple extensions is an equivalence when its embedding `j` is onto. The two
  extensions are then the same gauge algebra, acting on the fermions in the same way up to a
  unitary change of basis. -/
def IsEquivalence (f : Hom E' E) : Prop := Function.Surjective f.toLieHom

/-- A morphism is an equivalence exactly when its embedding `j` is onto. -/
lemma isEquivalence_iff (f : Hom E' E) : f.IsEquivalence ↔ Function.Surjective f.toLieHom :=
  Iff.rfl

/-- The identity morphism is an equivalence. -/
lemma isEquivalence_id (E : SemisimpleExtension γ G) : (Hom.id E).IsEquivalence := by
  rw [isEquivalence_iff, id_toLieHom, LieHom.coe_id]
  exact Function.surjective_id

/-- The composite of two equivalences is an equivalence. -/
lemma IsEquivalence.comp {f : Hom E' E} {g : Hom E'' E'} (hf : f.IsEquivalence)
    (hg : g.IsEquivalence) : (f.comp g).IsEquivalence := by
  rw [isEquivalence_iff, comp_toLieHom, LieHom.coe_comp]
  exact Function.Surjective.comp ((isEquivalence_iff f).mp hf) ((isEquivalence_iff g).mp hg)

/-- A morphism is not an equivalence when two components `p` and `q` of a generator are equal for
  every generator in its image, but differ for some generator `y` of the larger gauge algebra. For
  example, `p` and `q` can be the parts of a generator that act on two different generations of
  fermions. -/
lemma not_isEquivalence_of_apply_ne {K : Type*} (f : Hom E' E) (p q : G → K)
    (hpq : ∀ x, p (f.toLieHom x) = q (f.toLieHom x)) {y : G} (hy : p y ≠ q y) :
    ¬ f.IsEquivalence := by
  intro hf
  obtain ⟨x, rfl⟩ := f.isEquivalence_iff.mp hf y
  exact hy (hpq x)

/-- If each of two semisimple extensions embeds in the other, every morphism between them is an
  equivalence, since their gauge algebras are finite-dimensional. So inclusion of extensions, up
  to equivalence, is a partial order. -/
lemma isEquivalence_of_hom (f : Hom E' E) (g : Hom E E') : f.IsEquivalence := by
  have := E.finiteDimensional
  have hinj : Function.Injective ((f.comp g).toLieHom : G →ₗ[ℝ] G) := (f.comp g).injective
  exact Function.Surjective.of_comp (LinearMap.injective_iff_surjective.mp hinj)

/-!

## B. The inverse of an equivalence

-/

/-- The inverse of an equivalence `f = (j, U)`, where `hf` says that `f` is an equivalence. It is
  the morphism `(j⁻¹, U⁻¹)` in the opposite direction, where `U⁻¹ = U†`. -/
noncomputable def symm (f : Hom E' E) (hf : f.IsEquivalence) : Hom E E' where
  toLieHom := (LieEquiv.ofBijective f.toLieHom ⟨f.injective, hf⟩).symm.toLieHom
  injective := (LieEquiv.ofBijective f.toLieHom ⟨f.injective, hf⟩).symm.injective
  comp_embedding := LieHom.ext fun a => by
    rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_eq]
    exact (f.toLieHom_embedding a).symm
  unitary := f.unitary⁻¹
  fermionRepresentation_apply y := by
    set e := LieEquiv.ofBijective f.toLieHom ⟨f.injective, hf⟩
    have hy : f.toLieHom (e.symm y) = y := e.apply_symm_apply y
    conv_rhs => rw [← hy, f.fermionRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one]
    rfl

/-- Following the inverse of an equivalence by the equivalence gives back each generator. -/
@[simp]
lemma toLieHom_symm_toLieHom (f : Hom E' E) (hf : f.IsEquivalence) (y : G) :
    f.toLieHom ((f.symm hf).toLieHom y) = y :=
  (LieEquiv.ofBijective f.toLieHom ⟨f.injective, hf⟩).apply_symm_apply y

/-- Following an equivalence by its inverse gives back each generator. -/
@[simp]
lemma symm_toLieHom_toLieHom (f : Hom E' E) (hf : f.IsEquivalence) (x : G') :
    (f.symm hf).toLieHom (f.toLieHom x) = x :=
  f.injective (f.toLieHom_symm_toLieHom hf _)

/-- The inverse of an equivalence is an equivalence. -/
lemma IsEquivalence.symm {f : Hom E' E} (hf : f.IsEquivalence) : (f.symm hf).IsEquivalence :=
  ((f.symm hf).isEquivalence_iff).mpr fun x => ⟨f.toLieHom x, f.symm_toLieHom_toLieHom hf x⟩

/-!

## C. Anomaly freedom of equivalent extensions

-/

/-- Two equivalent semisimple extensions are either both anomaly free or both anomalous. -/
lemma IsEquivalence.isAnomalyFree_iff {f : Hom E' E} (hf : f.IsEquivalence) :
    E'.fermionRepresentation.IsAnomalyFree ↔ E.fermionRepresentation.IsAnomalyFree :=
  ⟨(f.symm hf).isAnomalyFree, f.isAnomalyFree⟩

end Hom

end SemisimpleExtension
