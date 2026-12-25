/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMaximal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Restrict
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.ThreePatiSalam.Basic
/-!

# The Pati–Salam extension for three generations

## i. Overview

In the usual Pati–Salam model with three generations, a single gauge algebra
`su(4) ⊕ su(2) ⊕ su(2)` acts alike on every generation. With a right-handed neutrino in each
generation, the `48` fermions are in three copies of the `(4, 2, 1) ⊕ (4̄, 1, 2)`. This is a
semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It corresponds
to row 26 of Table I of Allanach, Gripaios and Tooby-Smith, one of their five minimal algebras.

It sits inside the algebra `su(4)^⊕3 ⊕ su(2)^⊕6` of `SemisimpleExtension.threePatiSalam`, where
each generation has its own Pati–Salam gauge algebra. It is made of the generators that are the
same in the three Pati–Salam gauge algebras. The larger algebra has more generators, and it is
anomaly free. So the Pati–Salam extension for three generations is not maximal. This agrees with
the paper, where it is not among the maximal algebras of Table I.

## ii. Key results

- `SemisimpleExtension.patiSalamThreeGenerations` : the Pati–Salam extension for three
  generations.
- `SemisimpleExtension.representationMatrix_patiSalamThreeGenerations_finProdFinEquiv` : a
  Pati–Salam generator acts on each generation as in `patiSalam`, and does not mix the generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamThreeGenerations` : it is anomaly free.
- `SemisimpleExtension.Hom.patiSalamThreeGenerationsToThreePatiSalam` : it is contained in the
  extension `su(4)^⊕3 ⊕ su(2)^⊕6`.
- `SemisimpleExtension.not_isMaximal_patiSalamThreeGenerations` : it is not maximal.

## iii. Table of contents

- A. The Pati–Salam extension for three generations
- B. Inside the three Pati–Salam gauge algebras

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 26, the minimal algebra `su(4) ⊕ su(2)^⊕2` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Pati–Salam extension for three generations

It is built as the gauge algebra between the Standard Model gauge algebra and the three
Pati–Salam gauge algebras of `threePatiSalam`. A Pati–Salam generator is sent to the same
generator in each of the three.

-/

/-- The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` as a semisimple extension of the
  Standard Model gauge algebra, for three generations of fermions with right-handed neutrinos. It
  acts alike on every generation, in the `(4, 2, 1) ⊕ (4̄, 1, 2)`. The Standard Model is embedded
  by `PatiSalam.GaugeAlgebra.inclStandardModel`. -/
noncomputable def patiSalamThreeGenerations :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3) PatiSalam.GaugeAlgebra :=
  threePatiSalam.restrict ((LieHom.id.prod LieHom.id).prod LieHom.id)
    (fun _ _ h => congrArg Prod.snd h) PatiSalam.GaugeAlgebra.inclStandardModel rfl

/-- The Standard Model gauge algebra is embedded in the Pati–Salam extension for three generations
  by `PatiSalam.GaugeAlgebra.inclStandardModel`. -/
@[simp]
lemma patiSalamThreeGenerations_embedding :
    patiSalamThreeGenerations.embedding = PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The Pati–Salam gauge algebra acts on each of the three generations as in `patiSalam`. -/
@[simp]
lemma patiSalamThreeGenerations_fermionRepresentation :
    patiSalamThreeGenerations.fermionRepresentation =
      (patiSalam.fermionRepresentation.directSum patiSalam.fermionRepresentation).directSum
        patiSalam.fermionRepresentation := rfl

/-- A Pati–Salam generator acts between two fermions of the same generation as between the same
  fermions of the one-generation extension `patiSalam`. It does not take a fermion to one of
  another generation. Here `finProdFinEquiv (f, x)` is the fermion `x` of generation `f`. -/
lemma representationMatrix_patiSalamThreeGenerations_finProdFinEquiv (a : PatiSalam.GaugeAlgebra)
    (f g : Fin 3) (x y : Fin 16) :
    patiSalamThreeGenerations.fermionRepresentation.representationMatrix a
        (finProdFinEquiv (f, x) : Fin (3 * 16)) (finProdFinEquiv (g, y) : Fin (3 * 16)) =
      if f = g then patiSalam.fermionRepresentation.representationMatrix a x y else 0 := by
  have h0 (x : Fin 16) : finProdFinEquiv ((0 : Fin 3), x) = Fin.castAdd 16 (Fin.castAdd 16 x) :=
    Fin.ext rfl
  have h1 (x : Fin 16) : finProdFinEquiv ((1 : Fin 3), x) = Fin.castAdd 16 (Fin.natAdd 16 x) :=
    Fin.ext (Nat.add_comm _ _)
  have h2 (x : Fin 16) : finProdFinEquiv ((2 : Fin 3), x) = Fin.natAdd (16 + 16) x :=
    Fin.ext (Nat.add_comm _ _)
  rw [patiSalamThreeGenerations_fermionRepresentation]
  fin_cases f <;> fin_cases g <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2,
    representationMatrix_directSum_castAdd_castAdd, representationMatrix_directSum_castAdd_natAdd,
    representationMatrix_directSum_natAdd_castAdd, representationMatrix_directSum_natAdd_natAdd,
    Fin.isValue, Fin.reduceEq, reduceIte]

/-- The Pati–Salam extension for three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_patiSalamThreeGenerations :
    patiSalamThreeGenerations.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threePatiSalam

/-!

## B. Inside the three Pati–Salam gauge algebras

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4)^⊕3 ⊕ su(2)^⊕6`. It sends a Pati–Salam generator to the same generator in each of the
  three Pati–Salam gauge algebras, and needs no change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToThreePatiSalam :
    Hom patiSalamThreeGenerations threePatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- A Pati–Salam generator of three generations is sent to the same generator in each of the three
  Pati–Salam gauge algebras. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToThreePatiSalam_toLieHom :
    Hom.patiSalamThreeGenerationsToThreePatiSalam.toLieHom =
      (LieHom.id.prod LieHom.id).prod LieHom.id := rfl

/-- The three Pati–Salam gauge algebras have generators that act on one generation only, so
  together they are strictly larger than the Pati–Salam gauge algebra acting alike on the three
  generations. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToThreePatiSalam :
    ¬ Hom.patiSalamThreeGenerationsToThreePatiSalam.IsEquivalence := by
  intro h
  have := patiSalam.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : PatiSalam.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h ((a, 0), 0)
  have h₁ : x = a := congrArg (fun y => y.1.1) hx
  have h₂ : x = 0 := congrArg Prod.snd hx
  exact ha (h₁.symm.trans h₂)

/-- The Pati–Salam extension for three generations is not maximal. It is contained in the larger
  anomaly-free extension `su(4)^⊕3 ⊕ su(2)^⊕6`. -/
lemma not_isMaximal_patiSalamThreeGenerations : ¬ patiSalamThreeGenerations.IsMaximal :=
  not_isMaximal_of_hom Hom.patiSalamThreeGenerationsToThreePatiSalam isAnomalyFree_threePatiSalam
    Hom.not_isEquivalence_patiSalamThreeGenerationsToThreePatiSalam

end SemisimpleExtension
