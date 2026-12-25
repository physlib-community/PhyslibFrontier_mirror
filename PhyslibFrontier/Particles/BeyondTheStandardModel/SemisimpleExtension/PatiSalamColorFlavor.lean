/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.ThreeGenerationsStandardModelFermionOrder
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# The Pati–Salam extension with flavor as color, for three generations

## i. Overview

For three generations of Standard Model fermions with right-handed neutrinos, the algebra
`su(12) ⊕ su(2) ⊕ su(2)` is a semisimple extension of the Standard Model gauge algebra. Its twelve
colors are the four Pati–Salam colors in each of the three generations. It corresponds to row 6
of Table I of Allanach, Gripaios and Tooby-Smith, one of their maximal algebras.

The Standard Model gauge algebra is embedded through the Pati–Salam gauge algebra. The fermions
are in the `(12, 2, 1) ⊕ (12̄, 1, 2)`, put in the Standard Model numbering by
`PatiSalam.threeGenerationsStandardModelFermionOrder`. The extension is anomaly free, so it can
be gauged.

It contains the usual Pati–Salam extension for three generations,
`SemisimpleExtension.patiSalamThreeGenerations`, where one algebra `su(4) ⊕ su(2) ⊕ su(2)` acts
alike on every generation. The flavor generators of `su(12)` are not Pati–Salam generators. So
the extension `su(12) ⊕ su(2) ⊕ su(2)` is not minimal. This agrees with the paper, where it is not
among the minimal algebras of Table I.

## ii. Key results

- `SemisimpleExtension.patiSalamColorFlavor` : the extension `su(12) ⊕ su(2) ⊕ su(2)`, for three
  generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamColorFlavor` : the extension is anomaly free.
- `SemisimpleExtension.Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor` : it contains the
  Pati–Salam extension for three generations.
- `SemisimpleExtension.not_isMinimal_patiSalamColorFlavor` : it is not minimal.

## iii. Table of contents

- A. The Pati–Salam extension with flavor as color
- B. The Pati–Salam extension inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4N) ⊕ su(2)^⊕2` generalizes the Pati–Salam symmetry to `N` generations,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 6, the maximal algebra `su(12) ⊕ su(2)^⊕2` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Pati–Salam extension with flavor as color

-/

/-- The algebra `su(12) ⊕ su(2) ⊕ su(2)` as a semisimple extension of the Standard Model gauge
  algebra, for three generations of fermions with right-handed neutrinos. The Standard Model is
  embedded through the Pati–Salam gauge algebra. The algebra acts on the fermions in the
  `(12, 2, 1) ⊕ (12̄, 1, 2)`, put in the Standard Model numbering. -/
noncomputable def patiSalamColorFlavor :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      PatiSalam.ColorFlavorGaugeAlgebra where
  embedding := PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam.comp
    PatiSalam.GaugeAlgebra.inclStandardModel
  embedding_injective := PatiSalam.ColorFlavorGaugeAlgebra.injective_inclPatiSalam.comp
    PatiSalam.GaugeAlgebra.injective_inclStandardModel
  fermionRepresentation := PatiSalam.threeGenerationsColorFlavor.reindex
    PatiSalam.threeGenerationsStandardModelFermionOrder
  fermionRepresentation_injective :=
    injective_toLieHom_reindex _ PatiSalam.injective_toLieHom_threeGenerationsColorFlavor
  comp_embedding := congrArg FermionRepresentation.toLieHom
    PatiSalam.reindex_threeGenerationsColorFlavor_comp_inclStandardModel

/-- The Standard Model gauge algebra is embedded in the extension `su(12) ⊕ su(2) ⊕ su(2)` through
  the Pati–Salam gauge algebra. -/
@[simp]
lemma patiSalamColorFlavor_embedding : patiSalamColorFlavor.embedding =
    PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam.comp
      PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The extension `su(12) ⊕ su(2) ⊕ su(2)` acts on the fermions as
  `PatiSalam.threeGenerationsColorFlavor` does, in the Standard Model numbering. -/
@[simp]
lemma patiSalamColorFlavor_fermionRepresentation :
    patiSalamColorFlavor.fermionRepresentation =
      PatiSalam.threeGenerationsColorFlavor.reindex
        PatiSalam.threeGenerationsStandardModelFermionOrder := rfl

/-- The extension `su(12) ⊕ su(2) ⊕ su(2)` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_patiSalamColorFlavor :
    patiSalamColorFlavor.fermionRepresentation.IsAnomalyFree :=
  (isAnomalyFree_reindex_iff _ _).mpr PatiSalam.isAnomalyFree_threeGenerationsColorFlavor

/-!

## B. The Pati–Salam extension inside it

A Pati–Salam generator acts on each generation of the extension `su(12) ⊕ su(2) ⊕ su(2)` as in
the Pati–Salam extension for three generations. So the two actions agree with no change of
fermion basis.

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(12) ⊕ su(2) ⊕ su(2)`. A Pati–Salam generator is sent to the generator that acts alike on the
  four colors of each generation. The morphism needs no change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor :
    Hom patiSalamThreeGenerations patiSalamColorFlavor where
  toLieHom := PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam
  injective := PatiSalam.ColorFlavorGaugeAlgebra.injective_inclPatiSalam
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply a := by
    rw [map_one]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    obtain ⟨⟨f, x⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 16)).surjective i
    obtain ⟨⟨g, y⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 16)).surjective j
    exact (PatiSalam.representationMatrix_reindex_threeGenerationsColorFlavor_inclPatiSalam
      a f g x y).trans
      (representationMatrix_patiSalamThreeGenerations_finProdFinEquiv a f g x y).symm

/-- A Pati–Salam generator of three generations is sent to its image in
  `su(12) ⊕ su(2) ⊕ su(2)` under `PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam`. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor_toLieHom :
    Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor.toLieHom =
      PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam := rfl

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(12) ⊕ su(2) ⊕ su(2)` needs no change of fermion basis. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor_unitary :
    Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor.unitary = 1 := rfl

/-- The Pati–Salam extension for three generations sits in `su(12) ⊕ su(2) ⊕ su(2)` without being
  equivalent to it, because the larger algebra also has flavor generators. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamColorFlavor :
    ¬ Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor.IsEquivalence :=
  PatiSalam.ColorFlavorGaugeAlgebra.not_surjective_inclPatiSalam

/-- The extension `su(12) ⊕ su(2) ⊕ su(2)` of three generations is not minimal. It contains the
  smaller Pati–Salam extension for three generations. -/
lemma not_isMinimal_patiSalamColorFlavor : ¬ patiSalamColorFlavor.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToPatiSalamColorFlavor
    Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamColorFlavor

end SemisimpleExtension
