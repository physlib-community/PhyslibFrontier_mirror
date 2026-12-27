/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.GeorgiGlashow
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.PatiSalam
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.ShareFirstTwoGenerations
/-!

# A Pati–Salam gauge algebra for two generations with Georgi–Glashow for the third

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the first two generations
can share one Pati–Salam gauge algebra `ps = su(4) ⊕ su(2) ⊕ su(2)`, while the third has the
Georgi–Glashow gauge algebra `su(5)`. This is row 29 of Table I of Allanach, Gripaios and
Tooby-Smith, where it is listed as minimal. Minimality is not proved here.

It is contained in `ps^⊕2 ⊕ su(5)`, where each of the first two generations has its own `ps`.

## ii. Key results

- `SemisimpleExtension.patiSalamGeorgiGlashow` : the extension `ps ⊕ su(5)` of three generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamGeorgiGlashow` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_patiSalamGeorgiGlashow` : it is not maximal.

## iii. Table of contents

- A. The extension `ps ⊕ su(5)`
- B. Not maximal

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 29, the algebra `ps ⊕ su(5)` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `ps ⊕ su(5)`

-/

/-- The algebra `ps ⊕ su(5)` as a semisimple extension of the Standard Model gauge algebra, for
  three generations of fermions with right-handed neutrinos. The Pati–Salam gauge algebra acts
  alike on the first two generations, and the Georgi–Glashow gauge algebra acts on the third. -/
noncomputable def patiSalamGeorgiGlashow :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (PatiSalam.GaugeAlgebra × GeorgiGlashow.GaugeAlgebra) :=
  patiSalam.shareFirstTwoGenerations georgiGlashow

/-- A Standard Model generator is sent to its image in the Pati–Salam gauge algebra and in the
  Georgi–Glashow gauge algebra. -/
@[simp]
lemma patiSalamGeorgiGlashow_embedding : patiSalamGeorgiGlashow.embedding =
    PatiSalam.GaugeAlgebra.inclStandardModel.prod
      GeorgiGlashow.GaugeAlgebra.inclStandardModel := rfl

/-- The Pati–Salam gauge algebra acts on each of the first two generations, and the
  Georgi–Glashow gauge algebra on the third. -/
@[simp]
lemma patiSalamGeorgiGlashow_fermionRepresentation :
    patiSalamGeorgiGlashow.fermionRepresentation =
      (patiSalam.fermionRepresentation.directSum patiSalam.fermionRepresentation).prod
        georgiGlashow.fermionRepresentation := rfl

/-- The extension `ps ⊕ su(5)` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_patiSalamGeorgiGlashow :
    patiSalamGeorgiGlashow.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_shareFirstTwoGenerations isAnomalyFree_patiSalam isAnomalyFree_georgiGlashow

/-!

## B. Not maximal

-/

/-- The extension `ps ⊕ su(5)` of three generations is not maximal. It is contained in the larger
  anomaly-free extension `ps^⊕2 ⊕ su(5)`. -/
lemma not_isMaximal_patiSalamGeorgiGlashow : ¬ patiSalamGeorgiGlashow.IsMaximal :=
  not_isMaximal_shareFirstTwoGenerations isAnomalyFree_patiSalam isAnomalyFree_georgiGlashow

end SemisimpleExtension
