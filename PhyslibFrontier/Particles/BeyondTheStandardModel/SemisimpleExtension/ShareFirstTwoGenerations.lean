/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.AddGeneration
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMaximal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Restrict
/-!

# A gauge algebra shared by the first two of three generations

## i. Overview

With three generations of fermions, the first two can share one gauge algebra `G`, while the third
has its own gauge algebra `G'`. Here `G` and `G'` come from semisimple extensions of the Standard
Model gauge algebra for one generation, such as `su(5)` and the Pati–Salam algebra
`su(4) ⊕ su(2) ⊕ su(2)`. A generator of `G` acts alike on the first two generations.

The algebra `G ⊕ G'` sits inside `(G ⊕ G) ⊕ G'`, where every generation has its own gauge
algebra. So `G ⊕ G'` is not maximal when it is anomaly free, and `(G ⊕ G) ⊕ G'` is never minimal.

## ii. Key results

- `SemisimpleExtension.shareFirstTwoGenerations` : the extension `G ⊕ G'` of three generations.
- `SemisimpleExtension.Hom.shareFirstTwoGenerations` : its morphism into `(G ⊕ G) ⊕ G'`, which is
  not an equivalence.
- `SemisimpleExtension.not_isMaximal_shareFirstTwoGenerations` : `G ⊕ G'` is not maximal.
- `SemisimpleExtension.not_isMinimal_addGeneration_addGeneration` : `(G ⊕ G) ⊕ G'` is not
  minimal.

## iii. Table of contents

- A. The extension `G ⊕ G'`
- B. Inside `(G ⊕ G) ⊕ G'`

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, rows 28 and 29, algebras of this kind,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

universe u

namespace SemisimpleExtension

variable {G G' : Type u}
  [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G] [FiniteDimensional ℝ G]
  [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G'] [FiniteDimensional ℝ G']
  (E : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G)
  (F : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G')

/-!

## A. The extension `G ⊕ G'`

It is built as the gauge algebra between the Standard Model gauge algebra and `(G ⊕ G) ⊕ G'`. A
generator of `G` is sent to the same generator for the first generation and for the second.

-/

/-- The algebra `G ⊕ G'` as a semisimple extension of the Standard Model gauge algebra, for three
  generations of fermions. The algebra `G` of the one-generation extension `E` acts alike on the
  first two generations, and the algebra `G'` of `F` acts on the third. -/
noncomputable def shareFirstTwoGenerations :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3) (G × G') :=
  ((E.addGeneration E).addGeneration F).restrict ((LieHom.id.prod LieHom.id).prodMap LieHom.id)
    (fun _ _ h => Prod.ext (congrArg (fun y => y.1.1) h :) (congrArg Prod.snd h :))
    (E.embedding.prod F.embedding) rfl

/-- A Standard Model generator is sent to its image in `G` and in `G'`. -/
@[simp]
lemma shareFirstTwoGenerations_embedding :
    (E.shareFirstTwoGenerations F).embedding = E.embedding.prod F.embedding := rfl

/-- The algebra `G` acts on each of the first two generations, and `G'` on the third. -/
@[simp]
lemma shareFirstTwoGenerations_fermionRepresentation :
    (E.shareFirstTwoGenerations F).fermionRepresentation =
      (E.fermionRepresentation.directSum E.fermionRepresentation).prod
        F.fermionRepresentation := rfl

variable {E F} in
/-- If both one-generation extensions are anomaly free, so is `G ⊕ G'` on three generations. -/
lemma isAnomalyFree_shareFirstTwoGenerations (hE : E.fermionRepresentation.IsAnomalyFree)
    (hF : F.fermionRepresentation.IsAnomalyFree) :
    (E.shareFirstTwoGenerations F).fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ <| (isAnomalyFree_addGeneration_iff _ _).mpr
    ⟨(isAnomalyFree_addGeneration_iff _ _).mpr ⟨hE, hE⟩, hF⟩

/-!

## B. Inside `(G ⊕ G) ⊕ G'`

-/

/-- The morphism from `G ⊕ G'` to `(G ⊕ G) ⊕ G'`. It sends a generator of `G` to the same
  generator for the first generation and for the second. It needs no change of fermion basis. -/
noncomputable def Hom.shareFirstTwoGenerations :
    Hom (E.shareFirstTwoGenerations F) ((E.addGeneration E).addGeneration F) :=
  Hom.ofRestrict _ _ _ _ _

/-- A generator of `G` is sent to the same generator for each of the first two generations, and a
  generator of `G'` stays on the third. -/
@[simp]
lemma Hom.shareFirstTwoGenerations_toLieHom :
    (Hom.shareFirstTwoGenerations E F).toLieHom =
      (LieHom.id.prod LieHom.id).prodMap LieHom.id := rfl

/-- The algebra `(G ⊕ G) ⊕ G'` has generators that act on the first generation only, so it is
  strictly larger than `G ⊕ G'`. -/
lemma Hom.not_isEquivalence_shareFirstTwoGenerations :
    ¬ (Hom.shareFirstTwoGenerations E F).IsEquivalence := by
  have := E.nontrivial
  obtain ⟨W, hW⟩ := exists_ne (0 : G)
  exact Hom.not_isEquivalence_of_apply_ne _ (fun y => y.1.1) (fun y => y.1.2) (fun _ => rfl)
    (y := ((W, 0), 0)) hW

variable {E F} in
/-- An anomaly-free `G ⊕ G'` is not maximal, as `(G ⊕ G) ⊕ G'` is strictly larger. -/
lemma not_isMaximal_shareFirstTwoGenerations (hE : E.fermionRepresentation.IsAnomalyFree)
    (hF : F.fermionRepresentation.IsAnomalyFree) :
    ¬ (E.shareFirstTwoGenerations F).IsMaximal :=
  not_isMaximal_of_hom (Hom.shareFirstTwoGenerations E F)
    ((isAnomalyFree_addGeneration_iff _ _).mpr
      ⟨(isAnomalyFree_addGeneration_iff _ _).mpr ⟨hE, hE⟩, hF⟩)
    (Hom.not_isEquivalence_shareFirstTwoGenerations E F)

/-- The algebra `(G ⊕ G) ⊕ G'` is not minimal, as it contains the smaller `G ⊕ G'`. -/
lemma not_isMinimal_addGeneration_addGeneration :
    ¬ ((E.addGeneration E).addGeneration F).IsMinimal :=
  not_isMinimal_of_hom (Hom.shareFirstTwoGenerations E F)
    (Hom.not_isEquivalence_shareFirstTwoGenerations E F)

end SemisimpleExtension
