/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalamThreeGenerations
/-!

# The Pati–Salam model with its own four colors for each generation

## i. Overview

Consider three generations of fermions, each with a right-handed neutrino. Each generation can have
its own `su(4)` of four colors. The left-handed and right-handed isospin algebras
`su(2)_L ⊕ su(2)_R` are shared by all generations. The gauge algebra is then `su(4)^⊕3 ⊕ su(2)^⊕2`.
The `k`-th `su(4)` acts on the `k`-th generation only. Together with the isospin algebras it acts on
that generation in the `(4, 2, 1) ⊕ (4̄, 1, 2)` of the Pati–Salam model.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 223 of Table II of Allanach, Gripaios and Tooby-Smith.

It sits between two extensions of the library.

- It contains the usual Pati–Salam model for three generations,
  `SemisimpleExtension.patiSalamThreeGenerations`, made of its generators that are the same in the
  three `su(4)` algebras. So it is not minimal.
- It is contained in `SemisimpleExtension.threePatiSalam`, where each generation also has its own
  isospin algebras. That extension is anomaly free and larger. So it is not maximal.

This agrees with the paper, where it is listed among the algebras that are neither maximal nor
minimal.

## ii. Key results

- `SemisimpleExtension.patiSalamColorPerGeneration` : the extension `su(4)^⊕3 ⊕ su(2)^⊕2` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamColorPerGeneration` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_patiSalamColorPerGeneration` : it is not maximal.
- `SemisimpleExtension.not_isMinimal_patiSalamColorPerGeneration` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4)^⊕3 ⊕ su(2)^⊕2`
- B. Inside the three Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 10,
  Table II, row 223, the algebra `su(4)^⊕3 ⊕ su(2)^⊕2` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=10 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4)^⊕3 ⊕ su(2)^⊕2`

The gauge algebra is `((su(4) ⊕ su(4)) ⊕ su(4)) ⊕ I`. There is one `su(4)` for each generation.
`I = su(2)_L ⊕ su(2)_R` is the isospin algebra shared by all generations. The gauge
algebra is the subalgebra of the three Pati–Salam gauge algebras of `threePatiSalam` whose three
isospin components are equal.

-/

/-- The algebra `su(4)^⊕3 ⊕ su(2)^⊕2` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. Each generation has its own `su(4)`
  of four colors. A single pair of left-handed and right-handed isospin algebras
  `su(2)_L ⊕ su(2)_R` acts on every generation. A generator acts on a generation as the Pati–Salam
  generator made of that generation's `su(4)` component and the isospin components. -/
noncomputable def patiSalamColorPerGeneration :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (((SULieAlgebra 4 ℂ × SULieAlgebra 4 ℂ) × SULieAlgebra 4 ℂ) ×
        (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)) :=
  threePatiSalam.restrict
    (((((LieHom.fst ℝ _ _).comp ((LieHom.fst ℝ _ _).comp (LieHom.fst ℝ _ _))).prod
        (LieHom.snd ℝ _ _)).prod
      (((LieHom.snd ℝ _ _).comp ((LieHom.fst ℝ _ _).comp (LieHom.fst ℝ _ _))).prod
        (LieHom.snd ℝ _ _))).prod
      (((LieHom.snd ℝ _ _).comp (LieHom.fst ℝ _ _)).prod (LieHom.snd ℝ _ _)))
    (fun x y h => by
      simp only [Prod.ext_iff, LieHom.prod_apply, LieHom.coe_fst, LieHom.coe_snd,
        LieHom.coe_comp, Function.comp_apply] at h
      exact Prod.ext (Prod.ext (Prod.ext h.1.1.1 h.1.2.1) h.2.1)
        (Prod.ext h.2.2.1 h.2.2.2))
    (((((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
        ((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)).prod
      ((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)).prod
      ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel))
    rfl

/-- A Standard Model generator is sent to the `su(4)` component of its Pati–Salam image in each of
  the three generations, together with the isospin components of its Pati–Salam image. -/
lemma patiSalamColorPerGeneration_embedding_apply (a : GaugeAlgebra) :
    patiSalamColorPerGeneration.embedding a =
      ((((PatiSalam.GaugeAlgebra.inclStandardModel a).1,
          (PatiSalam.GaugeAlgebra.inclStandardModel a).1),
          (PatiSalam.GaugeAlgebra.inclStandardModel a).1),
        (PatiSalam.GaugeAlgebra.inclStandardModel a).2) := rfl

/-- The generator with `su(4)` components `X₁`, `X₂`, `X₃` and isospin components `I` acts on the
  fermions as the three Pati–Salam generators `(X₁, I)`, `(X₂, I)`, `(X₃, I)` do in
  `threePatiSalam`. -/
lemma patiSalamColorPerGeneration_fermionRepresentation_apply
    (X₁ X₂ X₃ : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    patiSalamColorPerGeneration.fermionRepresentation.representationMatrix (((X₁, X₂), X₃), I) =
      threePatiSalam.fermionRepresentation.representationMatrix (((X₁, I), (X₂, I)), (X₃, I)) :=
  rfl

/-- The extension `su(4)^⊕3 ⊕ su(2)^⊕2` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_patiSalamColorPerGeneration :
    patiSalamColorPerGeneration.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threePatiSalam

/-!

## B. Inside the three Pati–Salam gauge algebras

-/

/-- The morphism from the extension `su(4)^⊕3 ⊕ su(2)^⊕2` to the extension `su(4)^⊕3 ⊕ su(2)^⊕6`.
  It sends a generator to the three Pati–Salam generators made of the `su(4)` component of each
  generation and the shared isospin components. It needs no change of fermion basis. -/
noncomputable def Hom.patiSalamColorPerGenerationToThreePatiSalam :
    Hom patiSalamColorPerGeneration threePatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- The generator with `su(4)` components `X₁`, `X₂`, `X₃` and isospin components `I` is sent to
  the three Pati–Salam generators `(X₁, I)`, `(X₂, I)` and `(X₃, I)`. -/
lemma Hom.patiSalamColorPerGenerationToThreePatiSalam_toLieHom_apply
    (X₁ X₂ X₃ : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamColorPerGenerationToThreePatiSalam.toLieHom (((X₁, X₂), X₃), I) =
      (((X₁, I), (X₂, I)), (X₃, I)) := rfl

/-- The morphism into `su(4)^⊕3 ⊕ su(2)^⊕6` is not an equivalence, since an isospin generator
  acting on one generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamColorPerGenerationToThreePatiSalam :
    ¬ Hom.patiSalamColorPerGenerationToThreePatiSalam.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 2 ℂ)
  obtain ⟨⟨⟨⟨X₁, X₂⟩, X₃⟩, I⟩, hX⟩ := h (((0, 0), (0, 0)), (0, (W, 0)))
  rw [Hom.patiSalamColorPerGenerationToThreePatiSalam_toLieHom_apply] at hX
  have h₁ : I.1 = 0 := congrArg (fun y => y.1.1.2.1) hX
  have h₂ : I.1 = W := congrArg (fun y => y.2.2.1) hX
  exact hW (h₂.symm.trans h₁)

/-- The extension `su(4)^⊕3 ⊕ su(2)^⊕2` of three generations is not maximal. It is contained in the
  larger anomaly-free extension `su(4)^⊕3 ⊕ su(2)^⊕6`. -/
lemma not_isMaximal_patiSalamColorPerGeneration : ¬ patiSalamColorPerGeneration.IsMaximal :=
  not_isMaximal_of_hom Hom.patiSalamColorPerGenerationToThreePatiSalam
    isAnomalyFree_threePatiSalam Hom.not_isEquivalence_patiSalamColorPerGenerationToThreePatiSalam

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4)^⊕3 ⊕ su(2)^⊕2`. It sends the `su(4)` component of a Pati–Salam generator to the same
  `su(4)` component in each of the three generations, and keeps its isospin components. It needs no
  change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration :
    Hom patiSalamThreeGenerations patiSalamColorPerGeneration where
  toLieHom := ((((LieHom.fst ℝ _ _).prod (LieHom.fst ℝ _ _)).prod (LieHom.fst ℝ _ _))).prod
    (LieHom.snd ℝ _ _)
  injective := fun _ _ h => by
    have h₁ := congrArg (fun z => z.1.2) h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ h₂
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The Pati–Salam generator with `su(4)` component `X` and isospin components `I` is sent to the
  generator with `su(4)` component `X` in every generation and isospin components `I`. -/
lemma Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration_toLieHom_apply
    (X : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration.toLieHom (X, I) =
      (((X, X), X), I) := rfl

/-- The Pati–Salam extension for three generations sits in the three Pati–Salam gauge algebras
  through the extension `su(4)^⊕3 ⊕ su(2)^⊕2`. -/
lemma Hom.patiSalamThreeGenerationsToThreePatiSalam_eq_comp_patiSalamColorPerGeneration :
    Hom.patiSalamThreeGenerationsToThreePatiSalam =
      Hom.patiSalamColorPerGenerationToThreePatiSalam.comp
        Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration := by
  ext1
  · rfl
  · exact (mul_one 1).symm

/-- The morphism from the Pati–Salam extension for three generations is not an equivalence, since
  an `su(4)` generator acting on one generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamColorPerGeneration :
    ¬ Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 4 ℂ)
  obtain ⟨⟨X, I⟩, hX⟩ := h (((0, 0), W), (0, 0))
  rw [Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration_toLieHom_apply] at hX
  have h₁ : X = 0 := congrArg (fun y => y.1.1.1) hX
  have h₂ : X = W := congrArg (fun y => y.1.2) hX
  exact hW (h₂.symm.trans h₁)

/-- The extension `su(4)^⊕3 ⊕ su(2)^⊕2` of three generations is not minimal. It contains the
  smaller Pati–Salam extension for three generations. -/
lemma not_isMinimal_patiSalamColorPerGeneration : ¬ patiSalamColorPerGeneration.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToPatiSalamColorPerGeneration
    Hom.not_isEquivalence_patiSalamThreeGenerationsToPatiSalamColorPerGeneration

end SemisimpleExtension
