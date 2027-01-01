/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.SharedGaugeAlgebra
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# Pati–Salam gauge algebras with factors shared between generations

## i. Overview

A Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` has a color factor, a left-handed isospin
factor and a right-handed isospin factor. With three generations of fermions, each with a
right-handed neutrino, each of the three factors can be chosen separately to be shared between
generations or not. For example, the first two generations can share their color `su(4)` while
all three generations have their own isospin factors.

Such a choice is given by maps `c`, `l` and `r` from the generations onto the color, left-handed
and right-handed factors. Generation `f` is in the `(4, 2, 1) ⊕ (4̄, 1, 2)` of the factors `c f`,
`l f` and `r f`. This is an anomaly-free semisimple extension of the Standard Model gauge algebra.

It contains the usual Pati–Salam model, where all generations share every factor, and is
contained in `su(4)^⊕3 ⊕ su(2)^⊕6`, where no factor is shared. Many of the rows of Table II of
Allanach, Gripaios and Tooby-Smith are of this kind.

## ii. Key results

- `SemisimpleExtension.sharedPatiSalam` : the extension given by the maps `c`, `l` and `r`.
- `SemisimpleExtension.representationMatrix_sharedPatiSalam_finProdFinEquiv` : each generation is
  acted on by its own three factors, as in the one-generation Pati–Salam model.
- `SemisimpleExtension.isAnomalyFree_sharedPatiSalam` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_sharedPatiSalam` : it is not maximal when some factor is
  shared.
- `SemisimpleExtension.not_isMinimal_sharedPatiSalam` : it is not minimal when some kind of factor
  is not shared by all generations.

## iii. Table of contents

- A. The extension
- B. Inside the three Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, pages 8 to 13,
  Table II, whose rows include the algebras `su(4)^⊕a ⊕ su(2)^⊕b` built here, for example rows
  145 and 146, https://arxiv.org/pdf/2104.14555v3#page=8 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation PatiSalam.SharedGaugeAlgebra

namespace SemisimpleExtension

variable {κc κl κr : Type} [Finite κc] [Finite κl] [Finite κr]
  (c : Fin 3 → κc) (l : Fin 3 → κl) (r : Fin 3 → κr)

/-!

## A. The extension

It is built as the gauge algebra between the Standard Model gauge algebra and the three
Pati–Salam gauge algebras of `threePatiSalam`.

-/

variable (hc : Function.Surjective c) (hl : Function.Surjective l) (hr : Function.Surjective r)

/-- The Pati–Salam factors shared between three generations of fermions with right-handed
  neutrinos, as a semisimple extension of the Standard Model gauge algebra. The maps `c`, `l` and
  `r` give the color, left-handed and right-handed factor of each generation. Every factor is used
  by some generation. The Standard Model gauge algebra is embedded by
  `PatiSalam.GaugeAlgebra.inclStandardModel` in the factors of every generation. -/
noncomputable def sharedPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (PatiSalam.SharedGaugeAlgebra κc κl κr) :=
  threePatiSalam.restrict
    (((toGeneration c l r 0).prod (toGeneration c l r 1)).prod
      (toGeneration c l r 2))
    (fun x y h => by
      have hf : ∀ f, toGeneration c l r f x = toGeneration c l r f y := by
        intro f
        fin_cases f
        exacts [congrArg (fun z => z.1.1) h, congrArg (fun z => z.1.2) h, congrArg Prod.snd h]
      refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
      · obtain ⟨f, rfl⟩ := hc k
        exact congrArg Prod.fst (hf f)
      · obtain ⟨f, rfl⟩ := hl k
        exact congrArg (fun z => z.2.1) (hf f)
      · obtain ⟨f, rfl⟩ := hr k
        exact congrArg (fun z => z.2.2) (hf f))
    (((Pi.constLieHom ℝ κc _).comp
        ((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)).prod
      (((Pi.constLieHom ℝ κl _).comp ((LieHom.fst ℝ _ _).comp
          ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel))).prod
        ((Pi.constLieHom ℝ κr _).comp ((LieHom.snd ℝ _ _).comp
          ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)))))
    rfl

/-- The embedding of the Standard Model gauge algebra into the Pati–Salam factors shared between
  generations sends a generator to the color and isospin components of its Pati–Salam image, the
  same in every factor of each kind. -/
lemma sharedPatiSalam_embedding_apply (a : GaugeAlgebra) :
    (sharedPatiSalam c l r hc hl hr).embedding a =
      (fun _ => (PatiSalam.GaugeAlgebra.inclStandardModel a).1,
        fun _ => (PatiSalam.GaugeAlgebra.inclStandardModel a).2.1,
        fun _ => (PatiSalam.GaugeAlgebra.inclStandardModel a).2.2) := rfl

/-- In the extension with Pati–Salam factors shared between generations, each generation is acted on
  as in `patiSalam` by the Pati–Salam generator of its own three factors. -/
@[simp]
lemma sharedPatiSalam_fermionRepresentation :
    (sharedPatiSalam c l r hc hl hr).fermionRepresentation =
      ((patiSalam.fermionRepresentation.comp (toGeneration c l r 0)).directSum
        (patiSalam.fermionRepresentation.comp (toGeneration c l r 1))).directSum
        (patiSalam.fermionRepresentation.comp (toGeneration c l r 2)) := rfl

/-- A gauge boson of the Pati–Salam factors shared between generations acts on each generation as
  the Pati–Salam generator of that generation's three factors does in `patiSalam`, and does not mix
  the generations. -/
lemma representationMatrix_sharedPatiSalam_finProdFinEquiv
    (x : PatiSalam.SharedGaugeAlgebra κc κl κr) (f g : Fin 3) (a b : Fin 16) :
    (sharedPatiSalam c l r hc hl hr).fermionRepresentation.representationMatrix x
        (finProdFinEquiv (f, a) : Fin (3 * 16)) (finProdFinEquiv (g, b) : Fin (3 * 16)) =
      if f = g then patiSalam.fermionRepresentation.representationMatrix
        (x.1 (c f), x.2.1 (l f), x.2.2 (r f)) a b else 0 := by
  have h0 (a : Fin 16) : finProdFinEquiv ((0 : Fin 3), a) = Fin.castAdd 16 (Fin.castAdd 16 a) :=
    Fin.ext rfl
  have h1 (a : Fin 16) : finProdFinEquiv ((1 : Fin 3), a) = Fin.castAdd 16 (Fin.natAdd 16 a) :=
    Fin.ext (Nat.add_comm _ _)
  have h2 (a : Fin 16) : finProdFinEquiv ((2 : Fin 3), a) = Fin.natAdd (16 + 16) a :=
    Fin.ext (Nat.add_comm _ _)
  rw [sharedPatiSalam_fermionRepresentation]
  fin_cases f <;> fin_cases g <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2,
    representationMatrix_directSum_castAdd_castAdd, representationMatrix_directSum_castAdd_natAdd,
    representationMatrix_directSum_natAdd_castAdd, representationMatrix_directSum_natAdd_natAdd,
    representationMatrix_comp, toGeneration_apply, Fin.isValue, Fin.reduceEq, reduceIte]

/-- Pati–Salam factors shared between generations are anomaly free. -/
lemma isAnomalyFree_sharedPatiSalam :
    (sharedPatiSalam c l r hc hl hr).fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threePatiSalam

/-!

## B. Inside the three Pati–Salam gauge algebras

-/

/-- The morphism from the shared Pati–Salam factors to the extension `su(4)^⊕3 ⊕ su(2)^⊕6`. It
  sends an element of the shared gauge algebra to its components in the color, left-handed and
  right-handed factors of each generation, and needs no change of fermion basis. -/
noncomputable def Hom.sharedPatiSalamToThreePatiSalam :
    Hom (sharedPatiSalam c l r hc hl hr) threePatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- The morphism from the shared Pati–Salam factors to `su(4)^⊕3 ⊕ su(2)^⊕6` is made of the
  projections onto the Pati–Salam gauge algebra of each generation's three factors. -/
@[simp]
lemma Hom.sharedPatiSalamToThreePatiSalam_toLieHom :
    (Hom.sharedPatiSalamToThreePatiSalam c l r hc hl hr).toLieHom =
      ((toGeneration c l r 0).prod (toGeneration c l r 1)).prod (toGeneration c l r 2) := rfl

/-- The morphism from the Pati–Salam factors shared between generations to the extension
  `su(4)^⊕3 ⊕ su(2)^⊕6` is an equivalence only if no factor is shared between two generations. -/
lemma Hom.injective_of_isEquivalence_sharedPatiSalamToThreePatiSalam
    (h : (Hom.sharedPatiSalamToThreePatiSalam c l r hc hl hr).IsEquivalence) :
    Function.Injective c ∧ Function.Injective l ∧ Function.Injective r := by
  have key (y : Fin 3 → PatiSalam.GaugeAlgebra) :
      ∃ x : PatiSalam.SharedGaugeAlgebra κc κl κr, ∀ f, toGeneration c l r f x = y f := by
    obtain ⟨x, hx⟩ := (Hom.isEquivalence_iff _).mp h ((y 0, y 1), y 2)
    rw [Hom.sharedPatiSalamToThreePatiSalam_toLieHom] at hx
    refine ⟨x, fun f => ?_⟩
    fin_cases f
    exacts [congrArg (fun z => z.1.1) hx, congrArg (fun z => z.1.2) hx, congrArg Prod.snd hx]
  refine ⟨?_, ?_, ?_⟩
  · refine (Function.surjective_comp_right_iff_injective (γ := SULieAlgebra 4 ℂ)).mp fun y => ?_
    obtain ⟨x, hx⟩ := key fun f => (y f, 0, 0)
    exact ⟨x.1, funext fun f => congrArg Prod.fst (hx f)⟩
  · refine (Function.surjective_comp_right_iff_injective (γ := SULieAlgebra 2 ℂ)).mp fun y => ?_
    obtain ⟨x, hx⟩ := key fun f => (0, y f, 0)
    exact ⟨x.2.1, funext fun f => congrArg (fun z => z.2.1) (hx f)⟩
  · refine (Function.surjective_comp_right_iff_injective (γ := SULieAlgebra 2 ℂ)).mp fun y => ?_
    obtain ⟨x, hx⟩ := key fun f => (0, 0, y f)
    exact ⟨x.2.2, funext fun f => congrArg (fun z => z.2.2) (hx f)⟩

/-- Pati–Salam factors shared between generations are not maximal when some factor is shared by two
  generations. -/
lemma not_isMaximal_sharedPatiSalam
    (h : ¬ (Function.Injective c ∧ Function.Injective l ∧ Function.Injective r)) :
    ¬ (sharedPatiSalam c l r hc hl hr).IsMaximal :=
  not_isMaximal_of_hom (Hom.sharedPatiSalamToThreePatiSalam c l r hc hl hr)
    isAnomalyFree_threePatiSalam
    (mt (Hom.injective_of_isEquivalence_sharedPatiSalamToThreePatiSalam c l r hc hl hr) h)

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the shared Pati–Salam
  factors. It sends a Pati–Salam generator to the same generator in every factor of each kind, and
  needs no change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToSharedPatiSalam :
    Hom patiSalamThreeGenerations (sharedPatiSalam c l r hc hl hr) :=
  Hom.patiSalamThreeGenerationsToThreePatiSalam.codRestrict _ _ _ _
    (((Pi.constLieHom ℝ κc _).comp (LieHom.fst ℝ _ _)).prod
      (((Pi.constLieHom ℝ κl _).comp ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _))).prod
        ((Pi.constLieHom ℝ κr _).comp ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))) rfl

/-- The morphism from the three-generation Pati–Salam extension to the shared Pati–Salam factors
  sends a generator to the same generator in every factor of each kind. -/
@[simp]
lemma Hom.patiSalamThreeGenerationsToSharedPatiSalam_toLieHom_apply (x : PatiSalam.GaugeAlgebra) :
    (Hom.patiSalamThreeGenerationsToSharedPatiSalam c l r hc hl hr).toLieHom x =
      (Pi.constLieHom ℝ κc _ x.1, Pi.constLieHom ℝ κl _ x.2.1,
        Pi.constLieHom ℝ κr _ x.2.2) := rfl

/-- The morphism from the Pati–Salam extension for three generations to the Pati–Salam factors
  shared between generations is not an equivalence when there are at least two color, two
  left-handed or two right-handed factors. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToSharedPatiSalam
    (h : Nontrivial κc ∨ Nontrivial κl ∨ Nontrivial κr) :
    ¬ (Hom.patiSalamThreeGenerationsToSharedPatiSalam c l r hc hl hr).IsEquivalence := by
  intro he
  have key (y : PatiSalam.SharedGaugeAlgebra κc κl κr) : ∃ x : PatiSalam.GaugeAlgebra,
      (Hom.patiSalamThreeGenerationsToSharedPatiSalam c l r hc hl hr).toLieHom x = y :=
    (Hom.isEquivalence_iff _).mp he y
  simp only [Hom.patiSalamThreeGenerationsToSharedPatiSalam_toLieHom_apply] at key
  rcases h with h | h | h
  · refine not_subsingleton κc
      (Pi.subsingleton_of_surjective_constLieHom (R := ℝ) (M := SULieAlgebra 4 ℂ) fun y => ?_)
    obtain ⟨x, hx⟩ := key (y, 0, 0)
    exact ⟨x.1, congrArg Prod.fst hx⟩
  · refine not_subsingleton κl
      (Pi.subsingleton_of_surjective_constLieHom (R := ℝ) (M := SULieAlgebra 2 ℂ) fun y => ?_)
    obtain ⟨x, hx⟩ := key (0, y, 0)
    exact ⟨x.2.1, congrArg (fun z => z.2.1) hx⟩
  · refine not_subsingleton κr
      (Pi.subsingleton_of_surjective_constLieHom (R := ℝ) (M := SULieAlgebra 2 ℂ) fun y => ?_)
    obtain ⟨x, hx⟩ := key (0, 0, y)
    exact ⟨x.2.2, congrArg (fun z => z.2.2) hx⟩

/-- Pati–Salam factors shared between generations are not minimal when there are at least two
  color, two left-handed or two right-handed factors. -/
lemma not_isMinimal_sharedPatiSalam (h : Nontrivial κc ∨ Nontrivial κl ∨ Nontrivial κr) :
    ¬ (sharedPatiSalam c l r hc hl hr).IsMinimal :=
  not_isMinimal_of_hom (Hom.patiSalamThreeGenerationsToSharedPatiSalam c l r hc hl hr)
    (Hom.not_isEquivalence_patiSalamThreeGenerationsToSharedPatiSalam c l r hc hl hr h)

end SemisimpleExtension
