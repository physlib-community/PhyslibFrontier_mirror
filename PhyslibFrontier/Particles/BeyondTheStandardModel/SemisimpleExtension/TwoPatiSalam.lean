/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# Two Pati–Salam gauge algebras for three generations

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the first two generations
can share one Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)`, while the third generation has
its own. The first algebra acts alike on the first two generations, each in the
`(4, 2, 1) ⊕ (4̄, 1, 2)`, and leaves the third generation alone. The second algebra acts on the
third generation only. Together they form the algebra `su(4)^⊕2 ⊕ su(2)^⊕4`, acting on the `48`
fermions.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 289 of Table II of Allanach, Gripaios and Tooby-Smith, which lists the
algebras for three generations that are neither maximal nor minimal.

That it is neither maximal nor minimal is proved here. The extension contains the usual
Pati–Salam model, where a single gauge algebra acts alike on the three generations, so it is not
minimal. It is contained in the algebra `su(4)^⊕3 ⊕ su(2)^⊕6`, where every generation has its
own Pati–Salam gauge algebra. That algebra is anomaly free, so the extension is not maximal.

## ii. Key results

- `SemisimpleExtension.twoPatiSalam` : the extension `su(4)^⊕2 ⊕ su(2)^⊕4` of three generations.
- `SemisimpleExtension.isAnomalyFree_twoPatiSalam` : it is anomaly free.
- `SemisimpleExtension.Hom.twoPatiSalamToThreePatiSalam` : it is contained in the extension
  `su(4)^⊕3 ⊕ su(2)^⊕6`.
- `SemisimpleExtension.not_isMaximal_twoPatiSalam` : it is not maximal.
- `SemisimpleExtension.Hom.patiSalamThreeGenerationsToTwoPatiSalam` : it contains the Pati–Salam
  extension for three generations.
- `SemisimpleExtension.not_isMinimal_twoPatiSalam` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4)^⊕2 ⊕ su(2)^⊕4`
- B. Inside the three Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 12,
  Table II, row 289, the algebra `su(4)^⊕2 ⊕ su(2)^⊕4` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=12
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4)^⊕2 ⊕ su(2)^⊕4`

It is built as the gauge algebra between the Standard Model gauge algebra and the three
Pati–Salam gauge algebras of `threePatiSalam`. A generator of the first Pati–Salam gauge algebra
is sent to the same generator for the first generation and for the second. A generator of the
second Pati–Salam gauge algebra is sent to the same generator for the third generation.

-/

/-- The algebra `su(4)^⊕2 ⊕ su(2)^⊕4` as a semisimple extension of the Standard Model gauge
  algebra, for three generations of fermions with right-handed neutrinos. It is made of two
  Pati–Salam gauge algebras `su(4) ⊕ su(2) ⊕ su(2)`. The first acts alike on the first two
  generations, and the second acts on the third generation only. -/
noncomputable def twoPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (PatiSalam.GaugeAlgebra × PatiSalam.GaugeAlgebra) :=
  threePatiSalam.restrict ((LieHom.id.prod LieHom.id).prodMap LieHom.id)
    (fun _ _ h => Prod.ext (congrArg (fun y => y.1.1) h :) (congrArg Prod.snd h :))
    (PatiSalam.GaugeAlgebra.inclStandardModel.prod PatiSalam.GaugeAlgebra.inclStandardModel) rfl

/-- A Standard Model generator is sent to its image in each of the two Pati–Salam gauge
  algebras. -/
@[simp]
lemma twoPatiSalam_embedding : twoPatiSalam.embedding =
    PatiSalam.GaugeAlgebra.inclStandardModel.prod PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The first Pati–Salam gauge algebra acts on each of the first two generations as in
  `patiSalam`, and the second acts so on the third generation. -/
@[simp]
lemma twoPatiSalam_fermionRepresentation : twoPatiSalam.fermionRepresentation =
    (patiSalam.fermionRepresentation.directSum patiSalam.fermionRepresentation).prod
      patiSalam.fermionRepresentation := rfl

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕4` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_twoPatiSalam : twoPatiSalam.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threePatiSalam

/-!

## B. Inside the three Pati–Salam gauge algebras

-/

/-- The morphism from the extension `su(4)^⊕2 ⊕ su(2)^⊕4` to the extension
  `su(4)^⊕3 ⊕ su(2)^⊕6`. It sends a generator of the first Pati–Salam gauge algebra to the same
  generator for the first generation and for the second, and a generator of the second to the
  same generator for the third generation. It needs no change of fermion basis. -/
noncomputable def Hom.twoPatiSalamToThreePatiSalam : Hom twoPatiSalam threePatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- A generator of the first Pati–Salam gauge algebra is sent to the same generator for each of
  the first two generations, and a generator of the second to the same generator for the third
  generation. -/
@[simp]
lemma Hom.twoPatiSalamToThreePatiSalam_toLieHom :
    Hom.twoPatiSalamToThreePatiSalam.toLieHom =
      (LieHom.id.prod LieHom.id).prodMap LieHom.id := rfl

/-- The morphism from the extension `su(4)^⊕2 ⊕ su(2)^⊕4` to the extension
  `su(4)^⊕3 ⊕ su(2)^⊕6` needs no change of fermion basis. -/
@[simp]
lemma Hom.twoPatiSalamToThreePatiSalam_unitary :
    Hom.twoPatiSalamToThreePatiSalam.unitary = 1 := rfl

/-- The three Pati–Salam gauge algebras have generators that act on the first generation only, so
  together they are strictly larger than the two Pati–Salam gauge algebras of
  `su(4)^⊕2 ⊕ su(2)^⊕4`. -/
lemma Hom.not_isEquivalence_twoPatiSalamToThreePatiSalam :
    ¬ Hom.twoPatiSalamToThreePatiSalam.IsEquivalence := by
  intro h
  have := patiSalam.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : PatiSalam.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h ((a, 0), 0)
  have h₁ : x.1 = a := congrArg (fun y => y.1.1) hx
  have h₂ : x.1 = 0 := congrArg (fun y => y.1.2) hx
  exact ha (h₁.symm.trans h₂)

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕4` of three generations is not maximal. It is contained in
  the larger anomaly-free extension `su(4)^⊕3 ⊕ su(2)^⊕6`. -/
lemma not_isMaximal_twoPatiSalam : ¬ twoPatiSalam.IsMaximal :=
  not_isMaximal_of_hom Hom.twoPatiSalamToThreePatiSalam isAnomalyFree_threePatiSalam
    Hom.not_isEquivalence_twoPatiSalamToThreePatiSalam

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4)^⊕2 ⊕ su(2)^⊕4`. It sends a Pati–Salam generator to the same generator in each of the two
  Pati–Salam gauge algebras, and needs no change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToTwoPatiSalam :
    Hom patiSalamThreeGenerations twoPatiSalam where
  toLieHom := LieHom.id.prod LieHom.id
  injective := fun _ _ h => congrArg Prod.fst h
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- A Pati–Salam generator of three generations is sent to the same generator in each of the two
  Pati–Salam gauge algebras. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToTwoPatiSalam_toLieHom :
    Hom.patiSalamThreeGenerationsToTwoPatiSalam.toLieHom = LieHom.id.prod LieHom.id := rfl

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4)^⊕2 ⊕ su(2)^⊕4` needs no change of fermion basis. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToTwoPatiSalam_unitary :
    Hom.patiSalamThreeGenerationsToTwoPatiSalam.unitary = 1 := rfl

/-- The Pati–Salam extension for three generations sits in the three Pati–Salam gauge algebras
  through the two Pati–Salam gauge algebras of `su(4)^⊕2 ⊕ su(2)^⊕4`. -/
@[simp]
lemma Hom.twoPatiSalamToThreePatiSalam_comp_patiSalamThreeGenerationsToTwoPatiSalam :
    Hom.twoPatiSalamToThreePatiSalam.comp Hom.patiSalamThreeGenerationsToTwoPatiSalam =
      Hom.patiSalamThreeGenerationsToThreePatiSalam := by
  ext1
  · rfl
  · exact mul_one 1

/-- The two Pati–Salam gauge algebras have generators that act on the third generation only, so
  together they are strictly larger than the Pati–Salam gauge algebra acting alike on the three
  generations. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoPatiSalam :
    ¬ Hom.patiSalamThreeGenerationsToTwoPatiSalam.IsEquivalence := by
  intro h
  have := patiSalam.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : PatiSalam.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h (0, a)
  have h₁ : x = 0 := congrArg Prod.fst hx
  have h₂ : x = a := congrArg Prod.snd hx
  exact ha (h₂.symm.trans h₁)

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕4` of three generations is not minimal. It contains the
  smaller Pati–Salam extension for three generations. -/
lemma not_isMinimal_twoPatiSalam : ¬ twoPatiSalam.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToTwoPatiSalam
    Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoPatiSalam

end SemisimpleExtension
