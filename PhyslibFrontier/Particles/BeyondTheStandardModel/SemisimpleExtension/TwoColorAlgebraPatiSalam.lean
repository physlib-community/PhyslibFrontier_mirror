/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.TwoPatiSalam
/-!

# The Pati–Salam model with two color algebras for three generations

## i. Overview

Consider three generations of fermions, each with a right-handed neutrino. The first two
generations can share one `su(4)` of four colors, while the third generation has its own. The
left-handed and right-handed isospin algebras `su(2)_L ⊕ su(2)_R` are shared by all generations.
The gauge algebra is then `su(4)^⊕2 ⊕ su(2)^⊕2`. Together with the isospin algebras, each `su(4)`
acts on its generations in the `(4, 2, 1) ⊕ (4̄, 1, 2)` of the Pati–Salam model.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 151 of Table II of Allanach, Gripaios and Tooby-Smith.

It sits between two extensions of the library.

- It contains the usual Pati–Salam model for three generations,
  `SemisimpleExtension.patiSalamThreeGenerations`, made of its generators that are the same in the
  two `su(4)` algebras. So it is not minimal.
- It is contained in `SemisimpleExtension.twoPatiSalam`, where the third generation also has its
  own isospin algebras. That extension is anomaly free and larger. So it is not maximal.

This agrees with the paper, where it is listed among the algebras that are neither maximal nor
minimal.

## ii. Key results

- `SemisimpleExtension.twoColorAlgebraPatiSalam` : the extension `su(4)^⊕2 ⊕ su(2)^⊕2` of three
  generations.
- `SemisimpleExtension.isAnomalyFree_twoColorAlgebraPatiSalam` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_twoColorAlgebraPatiSalam` : it is not maximal.
- `SemisimpleExtension.not_isMinimal_twoColorAlgebraPatiSalam` : it is not minimal.

## iii. Table of contents

- A. The extension `su(4)^⊕2 ⊕ su(2)^⊕2`
- B. Inside the two Pati–Salam gauge algebras
- C. The Pati–Salam extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 8,
  Table II, row 151, the algebra `su(4)^⊕2 ⊕ su(2)^⊕2` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=8 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(4)^⊕2 ⊕ su(2)^⊕2`

The gauge algebra is `(su(4) ⊕ su(4)) ⊕ I`. The first `su(4)` is shared by the first two
generations, and the second belongs to the third generation. `I = su(2)_L ⊕ su(2)_R` is the
isospin algebra shared by all generations. The gauge algebra is the subalgebra of the two
Pati–Salam gauge algebras of `twoPatiSalam` whose two isospin components are equal.

-/

/-- The algebra `su(4)^⊕2 ⊕ su(2)^⊕2` as a semisimple extension of the Standard Model gauge algebra,
  for three generations of fermions with right-handed neutrinos. The first two generations share
  one `su(4)` of four colors, and the third generation has its own. A single pair of left-handed
  and right-handed isospin algebras `su(2)_L ⊕ su(2)_R` acts on every generation. A generator acts
  on a generation as the Pati–Salam generator made of that generation's `su(4)` component and the
  isospin components. -/
noncomputable def twoColorAlgebraPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      ((SULieAlgebra 4 ℂ × SULieAlgebra 4 ℂ) × (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)) :=
  twoPatiSalam.restrict
    ((((LieHom.fst ℝ _ _).comp (LieHom.fst ℝ _ _)).prod (LieHom.snd ℝ _ _)).prod
      (((LieHom.snd ℝ _ _).comp (LieHom.fst ℝ _ _)).prod (LieHom.snd ℝ _ _)))
    (fun x y h => by
      simp only [Prod.ext_iff, LieHom.prod_apply, LieHom.coe_fst, LieHom.coe_snd,
        LieHom.coe_comp, Function.comp_apply] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2.1 h.1.2.2))
    ((((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel).prod
        ((LieHom.fst ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel)).prod
      ((LieHom.snd ℝ _ _).comp PatiSalam.GaugeAlgebra.inclStandardModel))
    rfl

/-- A Standard Model generator is sent to the `su(4)` component of its Pati–Salam image in each of
  the two color algebras, together with the isospin components of its Pati–Salam image. -/
lemma twoColorAlgebraPatiSalam_embedding_apply (a : GaugeAlgebra) :
    twoColorAlgebraPatiSalam.embedding a =
      (((PatiSalam.GaugeAlgebra.inclStandardModel a).1,
          (PatiSalam.GaugeAlgebra.inclStandardModel a).1),
        (PatiSalam.GaugeAlgebra.inclStandardModel a).2) := rfl

/-- The generator with `su(4)` components `X₁`, `X₂` and isospin components `I` acts on the
  fermions as the two Pati–Salam generators `(X₁, I)` and `(X₂, I)` do in `twoPatiSalam`. -/
lemma twoColorAlgebraPatiSalam_fermionRepresentation_apply
    (X₁ X₂ : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    twoColorAlgebraPatiSalam.fermionRepresentation.representationMatrix ((X₁, X₂), I) =
      twoPatiSalam.fermionRepresentation.representationMatrix ((X₁, I), (X₂, I)) :=
  rfl

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕2` of three generations is anomaly free, so it can be
  gauged. -/
lemma isAnomalyFree_twoColorAlgebraPatiSalam :
    twoColorAlgebraPatiSalam.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_twoPatiSalam

/-!

## B. Inside the two Pati–Salam gauge algebras

-/

/-- The morphism from the extension `su(4)^⊕2 ⊕ su(2)^⊕2` to the extension `su(4)^⊕2 ⊕ su(2)^⊕4`.
  It sends a generator to the two Pati–Salam generators made of each `su(4)` component and the
  shared isospin components. It needs no change of fermion basis. -/
noncomputable def Hom.twoColorAlgebraPatiSalamToTwoPatiSalam :
    Hom twoColorAlgebraPatiSalam twoPatiSalam :=
  Hom.ofRestrict _ _ _ _ _

/-- The generator with `su(4)` components `X₁`, `X₂` and isospin components `I` is sent to the two
  Pati–Salam generators `(X₁, I)` and `(X₂, I)`. -/
lemma Hom.twoColorAlgebraPatiSalamToTwoPatiSalam_toLieHom_apply
    (X₁ X₂ : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.twoColorAlgebraPatiSalamToTwoPatiSalam.toLieHom ((X₁, X₂), I) = ((X₁, I), (X₂, I)) := rfl

/-- The morphism into `su(4)^⊕2 ⊕ su(2)^⊕4` is not an equivalence, since an isospin generator
  acting on the first two generations only is not in its image. -/
lemma Hom.not_isEquivalence_twoColorAlgebraPatiSalamToTwoPatiSalam :
    ¬ Hom.twoColorAlgebraPatiSalamToTwoPatiSalam.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 2 ℂ)
  obtain ⟨⟨⟨X₁, X₂⟩, I⟩, hX⟩ := h ((0, (W, 0)), (0, (0, 0)))
  rw [Hom.twoColorAlgebraPatiSalamToTwoPatiSalam_toLieHom_apply] at hX
  have h₁ : I.1 = W := congrArg (fun y => y.1.2.1) hX
  have h₂ : I.1 = 0 := congrArg (fun y => y.2.2.1) hX
  exact hW (h₁.symm.trans h₂)

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕2` of three generations is not maximal. It is contained in the
  larger anomaly-free extension `su(4)^⊕2 ⊕ su(2)^⊕4`. -/
lemma not_isMaximal_twoColorAlgebraPatiSalam : ¬ twoColorAlgebraPatiSalam.IsMaximal :=
  not_isMaximal_of_hom Hom.twoColorAlgebraPatiSalamToTwoPatiSalam isAnomalyFree_twoPatiSalam
    Hom.not_isEquivalence_twoColorAlgebraPatiSalamToTwoPatiSalam

/-!

## C. The Pati–Salam extension for three generations inside it

-/

/-- The morphism from the Pati–Salam extension for three generations to the extension
  `su(4)^⊕2 ⊕ su(2)^⊕2`. It sends the `su(4)` component of a Pati–Salam generator to the same
  component in each of the two color algebras, and keeps its isospin components. It needs no
  change of fermion basis. -/
noncomputable def Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam :
    Hom patiSalamThreeGenerations twoColorAlgebraPatiSalam where
  toLieHom := ((LieHom.fst ℝ _ _).prod (LieHom.fst ℝ _ _)).prod (LieHom.snd ℝ _ _)
  injective := fun _ _ h => by
    have h₁ := congrArg (fun z => z.1.1) h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ h₂
  comp_embedding := rfl
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The Pati–Salam generator with `su(4)` component `X` and isospin components `I` is sent to the
  generator with `su(4)` component `X` in both color algebras and isospin components `I`. -/
lemma Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam_toLieHom_apply
    (X : SULieAlgebra 4 ℂ) (I : SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ) :
    Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam.toLieHom (X, I) = ((X, X), I) := rfl

/-- The Pati–Salam extension for three generations sits in the two Pati–Salam gauge algebras
  through the extension `su(4)^⊕2 ⊕ su(2)^⊕2`. -/
lemma Hom.patiSalamThreeGenerationsToTwoPatiSalam_eq_comp_twoColorAlgebraPatiSalam :
    Hom.patiSalamThreeGenerationsToTwoPatiSalam =
      Hom.twoColorAlgebraPatiSalamToTwoPatiSalam.comp
        Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam := by
  ext1
  · rfl
  · exact (mul_one 1).symm

/-- The morphism from the Pati–Salam extension for three generations is not an equivalence, since
  an `su(4)` generator acting on the third generation only is not in its image. -/
lemma Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam :
    ¬ Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam.IsEquivalence := by
  intro h
  obtain ⟨W, hW⟩ := exists_ne (0 : SULieAlgebra 4 ℂ)
  obtain ⟨⟨X, I⟩, hX⟩ := h ((0, W), (0, 0))
  rw [Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam_toLieHom_apply] at hX
  have h₁ : X = 0 := congrArg (fun y => y.1.1) hX
  have h₂ : X = W := congrArg (fun y => y.1.2) hX
  exact hW (h₂.symm.trans h₁)

/-- The extension `su(4)^⊕2 ⊕ su(2)^⊕2` of three generations is not minimal. It contains the
  smaller Pati–Salam extension for three generations. -/
lemma not_isMinimal_twoColorAlgebraPatiSalam : ¬ twoColorAlgebraPatiSalam.IsMinimal :=
  not_isMinimal_of_hom Hom.patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam
    Hom.not_isEquivalence_patiSalamThreeGenerationsToTwoColorAlgebraPatiSalam

end SemisimpleExtension
