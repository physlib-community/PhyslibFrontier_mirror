/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMaximal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Restrict
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.ThreeGeorgiGlashow.Basic
/-!

# The Georgi–Glashow extension for three generations

## i. Overview

In the usual Georgi–Glashow model a single gauge algebra `su(5)` acts alike on every generation of
fermions. For three generations, each with a right-handed neutrino, the `48` fermions are in three
copies of the `5̄ ⊕ 10 ⊕ 1`. The generations differ only in their masses and mixings, which the
gauge algebra does not see.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 25 of Table I of Allanach, Gripaios and Tooby-Smith, the first of the five
minimal algebras they find for three generations.

That it is minimal is proved here. The Standard Model gauge algebra is a maximal subalgebra of
`su(5)`, whatever the number of generations. So no smaller semisimple gauge algebra unifies the
Standard Model inside it.

The extension is not maximal. It is contained in the algebra `su(5)^⊕3`, where every generation
has its own `su(5)`.

## ii. Key results

- `SemisimpleExtension.georgiGlashowThreeGenerations` : the Georgi–Glashow extension for three
  generations.
- `SemisimpleExtension.isAnomalyFree_georgiGlashowThreeGenerations` : it is anomaly free.
- `SemisimpleExtension.isMinimal_georgiGlashowThreeGenerations` : it is minimal.
- `SemisimpleExtension.Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow` : it is contained in
  the extension `su(5)^⊕3`.
- `SemisimpleExtension.not_isMaximal_georgiGlashowThreeGenerations` : it is not maximal.

## iii. Table of contents

- A. The Georgi–Glashow extension for three generations
- B. Minimality
- C. Inside the three Georgi–Glashow gauge algebras

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 25, the minimal algebra `su(5)` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Georgi–Glashow extension for three generations

It is built as the gauge algebra between the Standard Model gauge algebra and the three
Georgi–Glashow gauge algebras of `threeGeorgiGlashow`. A generator of `su(5)` is sent to the same
generator in each of the three.

-/

/-- The Georgi–Glashow gauge algebra `su(5)` as a semisimple extension of the Standard Model gauge
  algebra, for three generations of fermions with right-handed neutrinos. It acts alike on every
  generation, in the `5̄ ⊕ 10 ⊕ 1`. The Standard Model is embedded by
  `GeorgiGlashow.GaugeAlgebra.inclStandardModel`. -/
noncomputable def georgiGlashowThreeGenerations :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3) GeorgiGlashow.GaugeAlgebra :=
  threeGeorgiGlashow.restrict ((LieHom.id.prod LieHom.id).prod LieHom.id)
    (fun _ _ h => congrArg Prod.snd h) GeorgiGlashow.GaugeAlgebra.inclStandardModel rfl

/-- The Standard Model gauge algebra is embedded in the Georgi–Glashow extension for three
  generations by `GeorgiGlashow.GaugeAlgebra.inclStandardModel`. -/
@[simp]
lemma georgiGlashowThreeGenerations_embedding : georgiGlashowThreeGenerations.embedding =
    GeorgiGlashow.GaugeAlgebra.inclStandardModel := rfl

/-- The Georgi–Glashow gauge algebra acts on each of the three generations as in
  `georgiGlashow`. -/
@[simp]
lemma georgiGlashowThreeGenerations_fermionRepresentation :
    georgiGlashowThreeGenerations.fermionRepresentation =
      (georgiGlashow.fermionRepresentation.directSum
        georgiGlashow.fermionRepresentation).directSum georgiGlashow.fermionRepresentation := rfl

/-- The Georgi–Glashow extension for three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_georgiGlashowThreeGenerations :
    georgiGlashowThreeGenerations.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threeGeorgiGlashow

/-!

## B. Minimality

-/

/-- The Georgi–Glashow extension for three generations is minimal. Every semisimple extension of
  the Standard Model gauge algebra contained in it is all of `su(5)`. -/
lemma isMinimal_georgiGlashowThreeGenerations : georgiGlashowThreeGenerations.IsMinimal :=
  isMinimal_of_isCoatom_range_embedding isAnomalyFree_georgiGlashowThreeGenerations
    GeorgiGlashow.GaugeAlgebra.isCoatom_range_inclStandardModel

/-!

## C. Inside the three Georgi–Glashow gauge algebras

-/

/-- The morphism from the Georgi–Glashow extension for three generations to the extension
  `su(5)^⊕3`. It sends a generator of `su(5)` to the same generator in each of the three
  Georgi–Glashow gauge algebras, and needs no change of fermion basis. -/
noncomputable def Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow :
    Hom georgiGlashowThreeGenerations threeGeorgiGlashow :=
  Hom.ofRestrict _ _ _ _ _

/-- A generator of the `su(5)` of three generations is sent to the same generator in each of the
  three Georgi–Glashow gauge algebras. -/
@[simp]
lemma Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow_toLieHom :
    Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow.toLieHom =
      (LieHom.id.prod LieHom.id).prod LieHom.id := rfl

/-- The three Georgi–Glashow gauge algebras have generators that act on one generation only, so
  together they are strictly larger than the `su(5)` acting alike on the three generations. -/
lemma Hom.not_isEquivalence_georgiGlashowThreeGenerationsToThreeGeorgiGlashow :
    ¬ Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow.IsEquivalence := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : GeorgiGlashow.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h ((a, 0), 0)
  have h₁ : x = a := congrArg (fun y => y.1.1) hx
  have h₂ : x = 0 := congrArg Prod.snd hx
  exact ha (h₁.symm.trans h₂)

/-- The Georgi–Glashow extension for three generations is not maximal. It is contained in the
  larger anomaly-free extension `su(5)^⊕3`. -/
lemma not_isMaximal_georgiGlashowThreeGenerations : ¬ georgiGlashowThreeGenerations.IsMaximal :=
  not_isMaximal_of_hom Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow
    isAnomalyFree_threeGeorgiGlashow
    Hom.not_isEquivalence_georgiGlashowThreeGenerationsToThreeGeorgiGlashow

end SemisimpleExtension
