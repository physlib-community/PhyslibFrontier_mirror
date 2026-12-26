/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.GeorgiGlashowThreeGenerations
/-!

# Two Georgi–Glashow gauge algebras for three generations

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the first two generations
can share one Georgi–Glashow gauge algebra `su(5)`, while the third generation has its own. The
first `su(5)` acts alike on the first two generations, each in the `5̄ ⊕ 10 ⊕ 1`, and leaves the
third generation alone. The second `su(5)` acts on the third generation only. Together they form
the algebra `su(5)^⊕2`, acting on the `48` fermions.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 61 of Table II of Allanach, Gripaios and Tooby-Smith, which lists the algebras
for three generations that are neither maximal nor minimal.

That it is neither maximal nor minimal is proved here. The extension contains the usual
Georgi–Glashow model, where a single `su(5)` acts alike on the three generations, so it is not
minimal. It is contained in the algebra `su(5)^⊕3`, where every generation has its own `su(5)`.
That algebra is anomaly free, so the extension is not maximal.

## ii. Key results

- `SemisimpleExtension.twoGeorgiGlashow` : the extension `su(5)^⊕2` of three generations.
- `SemisimpleExtension.isAnomalyFree_twoGeorgiGlashow` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_twoGeorgiGlashow` : it is not maximal.
- `SemisimpleExtension.not_isMinimal_twoGeorgiGlashow` : it is not minimal.

## iii. Table of contents

- A. The extension `su(5)^⊕2`
- B. Inside the three Georgi–Glashow gauge algebras
- C. The Georgi–Glashow extension for three generations inside it

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 6,
  Table II, row 61, the algebra `su(5)^⊕2` with its fermion representation, neither maximal nor
  minimal, https://arxiv.org/pdf/2104.14555v3#page=6 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(5)^⊕2`

It is built as the gauge algebra between the Standard Model gauge algebra and the three
Georgi–Glashow gauge algebras of `threeGeorgiGlashow`. A generator of the first `su(5)` is sent to
the same generator for the first generation and for the second. A generator of the second `su(5)`
is sent to the same generator for the third generation.

-/

/-- The algebra `su(5)^⊕2` as a semisimple extension of the Standard Model gauge algebra, for
  three generations of fermions with right-handed neutrinos. It is made of two Georgi–Glashow
  gauge algebras `su(5)`. The first acts alike on the first two generations, and the second acts
  on the third generation only. -/
noncomputable def twoGeorgiGlashow :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (GeorgiGlashow.GaugeAlgebra × GeorgiGlashow.GaugeAlgebra) :=
  threeGeorgiGlashow.restrict ((LieHom.id.prod LieHom.id).prodMap LieHom.id)
    (fun _ _ h => Prod.ext (congrArg (fun y => y.1.1) h :) (congrArg Prod.snd h :))
    (GeorgiGlashow.GaugeAlgebra.inclStandardModel.prod
      GeorgiGlashow.GaugeAlgebra.inclStandardModel) rfl

/-- A Standard Model generator is sent to its image in each of the two Georgi–Glashow gauge
  algebras. -/
@[simp]
lemma twoGeorgiGlashow_embedding : twoGeorgiGlashow.embedding =
    GeorgiGlashow.GaugeAlgebra.inclStandardModel.prod
      GeorgiGlashow.GaugeAlgebra.inclStandardModel := rfl

/-- The first Georgi–Glashow gauge algebra acts on each of the first two generations as in
  `georgiGlashow`, and the second acts so on the third generation. -/
@[simp]
lemma twoGeorgiGlashow_fermionRepresentation : twoGeorgiGlashow.fermionRepresentation =
    (georgiGlashow.fermionRepresentation.directSum georgiGlashow.fermionRepresentation).prod
      georgiGlashow.fermionRepresentation := rfl

/-- The extension `su(5)^⊕2` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_twoGeorgiGlashow : twoGeorgiGlashow.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_restrict _ _ _ _ _ isAnomalyFree_threeGeorgiGlashow

/-!

## B. Inside the three Georgi–Glashow gauge algebras

-/

/-- The morphism from the extension `su(5)^⊕2` to the extension `su(5)^⊕3`. It sends a generator of
  the first `su(5)` to the same generator for the first generation and for the second, and a
  generator of the second `su(5)` to the same generator for the third generation. It needs no
  change of fermion basis. -/
noncomputable def Hom.twoGeorgiGlashowToThreeGeorgiGlashow :
    Hom twoGeorgiGlashow threeGeorgiGlashow :=
  Hom.ofRestrict _ _ _ _ _

/-- A generator of the first `su(5)` is sent to the same generator for each of the first two
  generations, and a generator of the second to the same generator for the third generation. -/
@[simp]
lemma Hom.twoGeorgiGlashowToThreeGeorgiGlashow_toLieHom :
    Hom.twoGeorgiGlashowToThreeGeorgiGlashow.toLieHom =
      (LieHom.id.prod LieHom.id).prodMap LieHom.id := rfl

/-- The algebra `su(5)^⊕3` has generators that act on the first generation only, so it is strictly
  larger than `su(5)^⊕2`. -/
lemma Hom.not_isEquivalence_twoGeorgiGlashowToThreeGeorgiGlashow :
    ¬ Hom.twoGeorgiGlashowToThreeGeorgiGlashow.IsEquivalence := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : GeorgiGlashow.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h ((a, 0), 0)
  have h₁ : x.1 = a := congrArg (fun y => y.1.1) hx
  have h₂ : x.1 = 0 := congrArg (fun y => y.1.2) hx
  exact ha (h₁.symm.trans h₂)

/-- The extension `su(5)^⊕2` of three generations is not maximal. It is contained in the larger
  anomaly-free extension `su(5)^⊕3`. -/
lemma not_isMaximal_twoGeorgiGlashow : ¬ twoGeorgiGlashow.IsMaximal :=
  not_isMaximal_of_hom Hom.twoGeorgiGlashowToThreeGeorgiGlashow isAnomalyFree_threeGeorgiGlashow
    Hom.not_isEquivalence_twoGeorgiGlashowToThreeGeorgiGlashow

/-!

## C. The Georgi–Glashow extension for three generations inside it

-/

/-- The morphism from the Georgi–Glashow extension for three generations to the extension
  `su(5)^⊕2`. It sends a generator of `su(5)` to the same generator in each of the two
  Georgi–Glashow gauge algebras, and needs no change of fermion basis. -/
noncomputable def Hom.georgiGlashowThreeGenerationsToTwoGeorgiGlashow :
    Hom georgiGlashowThreeGenerations twoGeorgiGlashow :=
  Hom.georgiGlashowThreeGenerationsToThreeGeorgiGlashow.codRestrict _ _ _ _
    (LieHom.id.prod LieHom.id) rfl

/-- A generator of the `su(5)` of three generations is sent to the same generator in each of the
  two Georgi–Glashow gauge algebras. -/
@[simp]
lemma Hom.georgiGlashowThreeGenerationsToTwoGeorgiGlashow_toLieHom :
    Hom.georgiGlashowThreeGenerationsToTwoGeorgiGlashow.toLieHom =
      LieHom.id.prod LieHom.id := rfl

/-- The two Georgi–Glashow gauge algebras have generators that act on the third generation only,
  so together they are strictly larger than the `su(5)` acting alike on the three generations. -/
lemma Hom.not_isEquivalence_georgiGlashowThreeGenerationsToTwoGeorgiGlashow :
    ¬ Hom.georgiGlashowThreeGenerationsToTwoGeorgiGlashow.IsEquivalence := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : GeorgiGlashow.GaugeAlgebra)
  obtain ⟨x, hx⟩ := h (0, a)
  have h₁ : x = 0 := congrArg Prod.fst hx
  have h₂ : x = a := congrArg Prod.snd hx
  exact ha (h₂.symm.trans h₁)

/-- The extension `su(5)^⊕2` of three generations is not minimal. It contains the smaller
  Georgi–Glashow extension for three generations. -/
lemma not_isMinimal_twoGeorgiGlashow : ¬ twoGeorgiGlashow.IsMinimal :=
  not_isMinimal_of_hom Hom.georgiGlashowThreeGenerationsToTwoGeorgiGlashow
    Hom.not_isEquivalence_georgiGlashowThreeGenerationsToTwoGeorgiGlashow

end SemisimpleExtension
