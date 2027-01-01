/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.AddGeneration
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.GeorgiGlashow
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.ThreeGenerationsRightHandedNeutrinoIndex
public import PhyslibFrontier.QFT.FermionRepresentation.ActsTriviallyOn
/-!

# Three Georgi–Glashow gauge algebras, one for each generation

## i. Overview

With three generations of fermions, each with a right-handed neutrino, every generation can have
its own Georgi–Glashow gauge algebra `su(5)`. Each acts on its generation in the `5̄ ⊕ 10 ⊕ 1`
and leaves the other two generations alone. Together they form the algebra `su(5)^⊕3`, acting on
the `48` fermions.

This is a semisimple extension of the Standard Model gauge algebra, and it is anomaly free. It
corresponds to row 121 of Table II of Allanach, Gripaios and Tooby-Smith.

## ii. Key results

- `SemisimpleExtension.threeGeorgiGlashow` : the extension `su(5)^⊕3` of three generations.
- `SemisimpleExtension.isAnomalyFree_threeGeorgiGlashow` : it is anomaly free.
- `SemisimpleExtension.actsTriviallyOn_threeGeorgiGlashow` : it does not act on the right-handed
  neutrinos.

## iii. Table of contents

- A. The extension `su(5)^⊕3`

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 8,
  Table II, row 121, the algebra `su(5)^⊕3` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=8 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(5)^⊕3`

-/

/-- The algebra `su(5)^⊕3` as a semisimple extension of the Standard Model gauge algebra, for
  three generations of fermions with right-handed neutrinos. It is made of three Georgi–Glashow
  gauge algebras `su(5)`, each acting on one generation only. -/
noncomputable def threeGeorgiGlashow :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      ((GeorgiGlashow.GaugeAlgebra × GeorgiGlashow.GaugeAlgebra) × GeorgiGlashow.GaugeAlgebra) :=
  (georgiGlashow.addGeneration georgiGlashow).addGeneration georgiGlashow

/-- A Standard Model generator is sent to its image in each of the three Georgi–Glashow gauge
  algebras. -/
@[simp]
lemma threeGeorgiGlashow_embedding : threeGeorgiGlashow.embedding =
    (georgiGlashow.embedding.prod georgiGlashow.embedding).prod georgiGlashow.embedding := rfl

/-- Each of the three Georgi–Glashow gauge algebras acts on its own generation as in
  `georgiGlashow`. -/
@[simp]
lemma threeGeorgiGlashow_fermionRepresentation : threeGeorgiGlashow.fermionRepresentation =
    (georgiGlashow.fermionRepresentation.prod georgiGlashow.fermionRepresentation).prod
      georgiGlashow.fermionRepresentation := rfl

/-- The extension `su(5)^⊕3` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_threeGeorgiGlashow :
    threeGeorgiGlashow.fermionRepresentation.IsAnomalyFree := by
  rw [threeGeorgiGlashow_fermionRepresentation, FermionRepresentation.isAnomalyFree_prod_iff,
    FermionRepresentation.isAnomalyFree_prod_iff]
  exact ⟨⟨isAnomalyFree_georgiGlashow, isAnomalyFree_georgiGlashow⟩, isAnomalyFree_georgiGlashow⟩

/-- The extension `su(5)^⊕3` acts trivially on the right-handed neutrinos. -/
lemma actsTriviallyOn_threeGeorgiGlashow :
    threeGeorgiGlashow.fermionRepresentation.ActsTriviallyOn
      threeGenerationsRightHandedNeutrinoIndex :=
  (GeorgiGlashow.actsTriviallyOn_oneGenerationInStandardModelBasis.prod
    GeorgiGlashow.actsTriviallyOn_oneGenerationInStandardModelBasis).prod
    GeorgiGlashow.actsTriviallyOn_oneGenerationInStandardModelBasis

end SemisimpleExtension
