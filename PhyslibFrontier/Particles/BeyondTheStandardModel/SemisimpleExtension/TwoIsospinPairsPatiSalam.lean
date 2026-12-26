/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.TwoPatiSalam
/-!

# The Pati–Salam model with two pairs of isospin algebras for three generations

## i. Overview

Consider three generations of fermions, each with a right-handed neutrino. A single `su(4)` of
four colors can act on every generation, while the isospin algebras are split. The first two
generations share one pair of left-handed and right-handed isospin algebras `su(2)_L ⊕ su(2)_R`,
and the third generation has its own pair. The gauge algebra is then `su(4) ⊕ su(2)^⊕4`. Together
with its pair of isospin algebras, the `su(4)` acts on each generation in the
`(4, 2, 1) ⊕ (4̄, 1, 2)` of the Pati–Salam model.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 209 of Table II of Allanach, Gripaios and Tooby-Smith.

It sits between two extensions of the library.

- It contains the usual Pati–Salam model for three generations,
  `SemisimpleExtension.patiSalamThreeGenerations`, made of its generators that are the same in the
  two pairs of isospin algebras. So it is not minimal.
- It is contained in `SemisimpleExtension.twoPatiSalam`, where the third generation also has its
  own `su(4)`. That extension is anomaly free and larger. So it is not maximal.

This agrees with the paper, where it is listed among the algebras that are neither maximal nor
minimal.

## ii. Key results

- `SemisimpleExtension.twoIsospinPairsPatiSalam` : the extension `su(4) ⊕ su(2)^⊕4` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_twoIsospinPairsPatiSalam` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_twoIsospinPairsPatiSalam` : it is not maximal.
- `SemisimpleExtension.not_isMinimal_twoIsospinPairsPatiSalam` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4) ⊕ su(2)^⊕4`
- B. Inside the two Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 10,
  Table II, row 209, the algebra `su(4) ⊕ su(2)^⊕4` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=10 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4) ⊕ su(2)^⊕4`

The gauge algebra is `su(4) ⊕ (I ⊕ I)`, where each `I = su(2)_L ⊕ su(2)_R` is a pair of isospin
algebras. The first pair is shared by the first two generations, and the second belongs to the
third generation. The gauge algebra is the subalgebra of the two Pati–Salam gauge algebras of
`twoPatiSalam` whose two `su(4)` components are equal.

-/

/-- The algebra `su(4) ⊕ su(2)^⊕4` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. A single `su(4)` of four colors
  acts on every generation. The first two generations share one pair of left-handed and
  right-handed isospin algebras `su(2)_L ⊕ su(2)_R`, and the third generation has its own. A
  generator acts on a generation as the Pati–Salam generator made of the `su(4)` component and that
  generation's isospin components. -/
noncomputable def twoIsospinPairsPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (SULieAlgebra 4 ℂ × ((SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) ×
        (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ))) :=
  twoPatiSalam.restrict
    (((LieHom.fst ℝ _ _).prod ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _))).prod
      ((LieHom.fst ℝ _ _).prod ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))
    (fun x y h => by
      simp only [Prod.ext_iff, LieHom.prod_apply, LieHom.coe_fst, LieHom.coe_snd,
        LieHom.coe_comp, Function.comp_apply] at h
      exact Prod.ext h.1.1 (Prod.ext (Prod.ext h.1.2.1 h.1.2.2) (Prod.ext h.2.2.1 h.2.2.2)))
    (((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
      (((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
        ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)))
    rfl

/-- A Standard Model generator is sent to the `su(4)` component of its Pati–Salam image, together
  with the isospin components of its Pati–Salam image in each of the two pairs of isospin
  algebras. -/
lemma twoIsospinPairsPatiSalam_embedding_apply (a : GaugeAlgebra) :
    twoIsospinPairsPatiSalam.embedding a =
      ((PatiSalam.GaugeAlgebra.inclStandardModel a).1,
        ((PatiSalam.GaugeAlgebra.inclStandardModel a).2,
          (PatiSalam.GaugeAlgebra.inclStandardModel a).2)) := rfl

/-- The generator with `su(4)` component `X` and isospin components `I₁`, `I₂` acts on the
  fermions as the two Pati–Salam generators `(X, I₁)` and `(X, I₂)` do in `twoPatiSalam`. -/
lemma twoIsospinPairsPatiSalam_fermionRepresentation_apply
    (X : SULieAlgebra 4 ℂ) (I₁ I₂ : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    twoIsospinPairsPatiSalam.fermionRepresentation.representationMatrix (X, (I₁, I₂)) =
      twoPatiSalam.fermionRepresentation.representationMatrix ((X, I₁), (X, I₂)) :=
  rfl

/-- The extension `su(4) ⊕ su(2)^⊕4` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_twoIsospinPairsPatiSalam :
    twoIsospinPairsPatiSalam.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_twoPatiSalam

/-!

## B. Inside the two Pati–Salam gauge algebras

-/

/-- The morphism from the extension `su(4) ⊕ su(2)^⊕4` to the extension `su(4)^⊕2 ⊕ su(2)^⊕4`. It
  sends a generator to the two Pati–Salam generators made of its `su(4)` component and each pair of
  isospin components. It needs no change of fermion basis. -/
noncomputable def Hom.twoIsospinPairsPatiSalamToTwoPatiSalam :
    Hom twoIsospinPairsPatiSalam twoPatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- The generator with `su(4)` component `X` and isospin components `I₁`, `I₂` is sent to the two
  Pati–Salam generators `(X, I₁)` and `(X, I₂)`. -/
lemma Hom.twoIsospinPairsPatiSalamToTwoPatiSalam_toLieHom_apply (X : SULieAlgebra 4 ℂ)
    (I₁ I₂ : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.twoIsospinPairsPatiSalamToTwoPatiSalam.toLieHom (X, (I₁, I₂)) = ((X, I₁), (X, I₂)) := rfl

/-- The morphism into `su(4)^⊕2 ⊕ su(2)^⊕4` is not an equivalence, since an `su(4)` generator
  acting on the first two generations only is not in its image. -/
lemma Hom.not_isEquivalence_twoIsospinPairsPatiSalamToTwoPatiSalam :
    ¬ Hom.twoIsospinPairsPatiSalamToTwoPatiSalam.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 4 ℂ)
  obtain ⟨⟨X, I₁, I₂⟩, hX⟩ := h ((W, 0), (0, 0))
  rw [Hom.twoIsospinPairsPatiSalamToTwoPatiSalam_toLieHom_apply] at hX
  have h₁ : X = W := congrArg (fun y => y.1.1) hX
  have h₂ : X = 0 := congrArg (fun y => y.2.1) hX
  exact hW (h₁.symm.trans h₂)

/-- The extension `su(4) ⊕ su(2)^⊕4` of three generations is not maximal. It is contained in the
  larger anomaly-free extension `su(4)^⊕2 ⊕ su(2)^⊕4`. -/
lemma not_isMaximal_twoIsospinPairsPatiSalam : ¬ twoIsospinPairsPatiSalam.IsMaximal :=
  not_isMaximal_of_hom Hom.twoIsospinPairsPatiSalamToTwoPatiSalam isAnomalyFree_twoPatiSalam
    Hom.not_isEquivalence_twoIsospinPairsPatiSalamToTwoPatiSalam

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4) ⊕ su(2)^⊕4`. It keeps the `su(4)` component of a Pati–Salam generator, and sends its
  isospin components to the same components in each of the two pairs of isospin algebras. It needs
  no change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam :
    Hom patiSalamThreeGenerations twoIsospinPairsPatiSalam where
  toLieHom := (LieHom.fst ℝ _ _).prod ((LieHom.snd ℝ _ _).prod (LieHom.snd ℝ _ _))
  injective := fun _ _ h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun z => z.2.1) h
    exact Prod.ext h₁ h₂
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The Pati–Salam generator with `su(4)` component `X` and isospin components `I` is sent to the
  generator with `su(4)` component `X` and isospin components `I` in both pairs of isospin
  algebras. -/
lemma Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam_toLieHom_apply
    (X : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam.toLieHom (X, I) = (X, (I, I)) := rfl

/-- The Pati–Salam extension for three generations sits in the two Pati–Salam gauge algebras
  through the extension `su(4) ⊕ su(2)^⊕4`. -/
lemma Hom.patiSalamThreeGenerationsToTwoPatiSalam_eq_comp_twoIsospinPairsPatiSalam :
    Hom.patiSalamThreeGenerationsToTwoPatiSalam =
      Hom.twoIsospinPairsPatiSalamToTwoPatiSalam.comp
        Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam := by
  ext1
  · rfl
  · exact (mul_one 1).symm

/-- The morphism from the Pati–Salam extension for three generations is not an equivalence, since
  an isospin generator acting on the third generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam :
    ¬ Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 2 ℂ)
  obtain ⟨⟨X, I⟩, hX⟩ := h (0, ((0, 0), (W, 0)))
  rw [Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam_toLieHom_apply] at hX
  have h₁ : I.1 = 0 := congrArg (fun y => y.2.1.1) hX
  have h₂ : I.1 = W := congrArg (fun y => y.2.2.1) hX
  exact hW (h₂.symm.trans h₁)

/-- The extension `su(4) ⊕ su(2)^⊕4` of three generations is not minimal. It contains the smaller
  Pati–Salam extension for three generations. -/
lemma not_isMinimal_twoIsospinPairsPatiSalam : ¬ twoIsospinPairsPatiSalam.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam
    Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoIsospinPairsPatiSalam

end SemisimpleExtension
