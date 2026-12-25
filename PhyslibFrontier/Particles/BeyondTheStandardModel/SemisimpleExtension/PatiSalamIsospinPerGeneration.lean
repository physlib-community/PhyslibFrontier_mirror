/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# The Pati–Salam model with its own isospin algebras for each generation

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the four colors of the
Pati–Salam model can be shared by all generations, while each generation keeps its own left-handed
and right-handed isospin algebras `su(2)_L ⊕ su(2)_R`. The gauge algebra is then
`su(4) ⊕ su(2)^⊕6`. The `su(4)` acts on every generation in the `(4, 2, 1) ⊕ (4̄, 1, 2)`, and the
`k`-th pair of `su(2)` algebras acts on the `k`-th generation only.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 309 of Table II of Allanach, Gripaios and Tooby-Smith.

It sits between two extensions of the library.

- It contains the usual Pati–Salam model for three generations,
  `SemisimpleExtension.patiSalamThreeGenerations`, made of its generators that are the same in the
  three isospin algebras. So it is not minimal.
- It is contained in `SemisimpleExtension.threePatiSalam`, where each generation also has its own
  `su(4)`. That extension is anomaly free and larger. So it is not maximal.

This agrees with the paper, where it is listed among the algebras that are neither maximal nor
minimal.

## ii. Key results

- `SemisimpleExtension.patiSalamIsospinPerGeneration` : the extension `su(4) ⊕ su(2)^⊕6` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamIsospinPerGeneration` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_patiSalamIsospinPerGeneration` : it is not maximal.
- `SemisimpleExtension.not_isMinimal_patiSalamIsospinPerGeneration` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4) ⊕ su(2)^⊕6`
- B. Inside the three Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 12,
  Table II, row 309, the algebra `su(4) ⊕ su(2)^⊕6` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=12 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4) ⊕ su(2)^⊕6`

The gauge algebra is `su(4) ⊕ ((I ⊕ I) ⊕ I)`, where each `I = su(2)_L ⊕ su(2)_R` is the isospin
algebra of one generation. It is the subalgebra of the three Pati–Salam gauge algebras of
`threePatiSalam` whose three `su(4)` components are equal.

-/

/-- The algebra `su(4) ⊕ su(2)^⊕6` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. A single `su(4)` of four colors
  acts on every generation. Each generation has its own left-handed and right-handed isospin
  algebras `su(2)_L ⊕ su(2)_R`. A generator acts on a generation as the Pati–Salam generator made
  of the `su(4)` component and that generation's isospin components. -/
noncomputable def patiSalamIsospinPerGeneration :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (SULieAlgebra 4 ℂ × (((SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) ×
        (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)) × (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ))) :=
  threePatiSalam.restrict
    ((((LieHom.fst ℝ _ _).prod ((LieHom.fst ℝ _ _).comp ((LieHom.fst ℝ _ _).comp
        (LieHom.snd ℝ _ _)))).prod
      ((LieHom.fst ℝ _ _).prod ((LieHom.snd ℝ _ _).comp ((LieHom.fst ℝ _ _).comp
        (LieHom.snd ℝ _ _))))).prod
      ((LieHom.fst ℝ _ _).prod ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))
    (fun x y h => by
      simp only [Prod.ext_iff, LieHom.prod_apply, LieHom.coe_fst, LieHom.coe_snd,
        LieHom.coe_comp, Function.comp_apply] at h
      exact Prod.ext h.1.1.1 (Prod.ext (Prod.ext (Prod.ext h.1.1.2.1 h.1.1.2.2)
        (Prod.ext h.1.2.2.1 h.1.2.2.2)) (Prod.ext h.2.2.1 h.2.2.2)))
    (((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
      (((((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
          ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)).prod
        ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel))))
    rfl

/-- A Standard Model generator is sent to the `su(4)` component of its Pati–Salam image, together
  with the isospin components of its Pati–Salam image in each of the three generations. -/
lemma patiSalamIsospinPerGeneration_embedding_apply (a : GaugeAlgebra) :
    patiSalamIsospinPerGeneration.embedding a =
      ((PatiSalam.GaugeAlgebra.inclStandardModel a).1,
        (((PatiSalam.GaugeAlgebra.inclStandardModel a).2,
          (PatiSalam.GaugeAlgebra.inclStandardModel a).2),
          (PatiSalam.GaugeAlgebra.inclStandardModel a).2)) := rfl

/-- The generator with `su(4)` component `X` and isospin components `I₁`, `I₂`, `I₃` acts on the
  fermions as the three Pati–Salam generators `(X, I₁)`, `(X, I₂)`, `(X, I₃)` do in
  `threePatiSalam`. -/
lemma patiSalamIsospinPerGeneration_fermionRepresentation_apply
    (X : SULieAlgebra 4 ℂ) (I₁ I₂ I₃ : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    patiSalamIsospinPerGeneration.fermionRepresentation.representationMatrix (X, (I₁, I₂), I₃) =
      threePatiSalam.fermionRepresentation.representationMatrix (((X, I₁), (X, I₂)), (X, I₃)) :=
  rfl

/-- The extension `su(4) ⊕ su(2)^⊕6` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_patiSalamIsospinPerGeneration :
    patiSalamIsospinPerGeneration.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threePatiSalam

/-!

## B. Inside the three Pati–Salam gauge algebras

-/

/-- The morphism from the extension `su(4) ⊕ su(2)^⊕6` to the extension `su(4)^⊕3 ⊕ su(2)^⊕6`. It
  sends a generator to the three Pati–Salam generators made of its `su(4)` component and the
  isospin components of each generation. It needs no change of fermion basis. -/
noncomputable def Hom.patiSalamIsospinPerGenerationToThreePatiSalam :
    Hom patiSalamIsospinPerGeneration threePatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- The generator with `su(4)` component `X` and isospin components `I₁`, `I₂`, `I₃` is sent to the
  three Pati–Salam generators `(X, I₁)`, `(X, I₂)` and `(X, I₃)`. -/
lemma Hom.patiSalamIsospinPerGenerationToThreePatiSalam_toLieHom_apply (X : SULieAlgebra 4 ℂ)
    (I₁ I₂ I₃ : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamIsospinPerGenerationToThreePatiSalam.toLieHom (X, (I₁, I₂), I₃) =
      (((X, I₁), (X, I₂)), (X, I₃)) := rfl

/-- The morphism into `su(4)^⊕3 ⊕ su(2)^⊕6` is not an equivalence, since an `su(4)` generator
  acting on one generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamIsospinPerGenerationToThreePatiSalam :
    ¬ Hom.patiSalamIsospinPerGenerationToThreePatiSalam.IsEquivalence := by
  intro h
  have : Nontrivial (SULieAlgebra 4 ℂ) :=
    Module.nontrivial_of_finrank_pos (by rw [SULieAlgebra.finrank_eq]; norm_num)
  obtain ⟨X, hX⟩ := exists_ne (0 : SULieAlgebra 4 ℂ)
  obtain ⟨⟨Y, ⟨I₁, I₂⟩, I₃⟩, hY⟩ := h ((0, 0), (X, 0))
  rw [Hom.patiSalamIsospinPerGenerationToThreePatiSalam_toLieHom_apply] at hY
  have h₁ : Y = 0 := congrArg (fun y => y.1.1.1) hY
  have h₂ : Y = X := congrArg (fun y => y.2.1) hY
  exact hX (h₂.symm.trans h₁)

/-- The extension `su(4) ⊕ su(2)^⊕6` of three generations is not maximal. It is contained in the
  larger anomaly-free extension `su(4)^⊕3 ⊕ su(2)^⊕6`. -/
lemma not_isMaximal_patiSalamIsospinPerGeneration : ¬ patiSalamIsospinPerGeneration.IsMaximal :=
  not_isMaximal_of_hom Hom.patiSalamIsospinPerGenerationToThreePatiSalam
    isAnomalyFree_threePatiSalam Hom.not_isEquivalence_patiSalamIsospinPerGenerationToThreePatiSalam

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4) ⊕ su(2)^⊕6`. It keeps the `su(4)` component of a Pati–Salam generator, and sends its
  isospin components to the same isospin components in each of the three generations. It needs no
  change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration :
    Hom patiSalamThreeGenerations patiSalamIsospinPerGeneration where
  toLieHom := (LieHom.fst ℝ _ _).prod
    ((((LieHom.snd ℝ _ _).prod (LieHom.snd ℝ _ _)).prod (LieHom.snd ℝ _ _)))
  injective := fun _ _ h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun z => z.2.2) h
    exact Prod.ext h₁ h₂
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The Pati–Salam generator with `su(4)` component `X` and isospin components `I` is sent to the
  generator with `su(4)` component `X` and isospin components `I` in every generation. -/
lemma Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration_toLieHom_apply
    (X : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration.toLieHom (X, I) =
      (X, (I, I), I) := rfl

/-- The Pati–Salam extension for three generations sits in the three Pati–Salam gauge algebras
  through the extension `su(4) ⊕ su(2)^⊕6`. -/
lemma Hom.patiSalamThreeGenerationsToThreePatiSalam_eq_comp :
    Hom.patiSalamThreeGenerationsToThreePatiSalam =
      Hom.patiSalamIsospinPerGenerationToThreePatiSalam.comp
        Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration := by
  ext1
  · rfl
  · exact (mul_one 1).symm

/-- The morphism from the Pati–Salam extension for three generations is not an equivalence, since
  an isospin generator acting on one generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration :
    ¬ Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration.IsEquivalence := by
  intro h
  have : Nontrivial (SULieAlgebra 2 ℂ) :=
    Module.nontrivial_of_finrank_pos (by rw [SULieAlgebra.finrank_eq]; norm_num)
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 2 ℂ)
  obtain ⟨⟨X, I⟩, hX⟩ := h (0, ((0, 0), (0, 0)), (W, 0))
  rw [Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration_toLieHom_apply] at hX
  have h₁ : I.1 = 0 := congrArg (fun y => y.2.1.1.1) hX
  have h₂ : I.1 = W := congrArg (fun y => y.2.2.1) hX
  exact hW (h₂.symm.trans h₁)

/-- The extension `su(4) ⊕ su(2)^⊕6` of three generations is not minimal. It contains the smaller
  Pati–Salam extension for three generations. -/
lemma not_isMinimal_patiSalamIsospinPerGeneration : ¬ patiSalamIsospinPerGeneration.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration
    Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamIsospinPerGeneration

end SemisimpleExtension
