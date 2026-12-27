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

# A Georgi–Glashow gauge algebra for two generations with Pati–Salam for the third

## i. Overview

With three generations of fermions, each with a right-handed neutrino, the first two generations
can share one Georgi–Glashow gauge algebra `su(5)`, while the third has the Pati–Salam gauge
algebra `ps = su(4) ⊕ su(2) ⊕ su(2)`. This is row 28 of Table I of Allanach, Gripaios and
Tooby-Smith, where it is listed as minimal. Minimality is not proved here.

It is contained in `su(5)^⊕2 ⊕ ps`, where each of the first two generations has its own `su(5)`.

## ii. Key results

- `SemisimpleExtension.georgiGlashowPatiSalam` : the extension `su(5) ⊕ ps` of three generations.
- `SemisimpleExtension.isAnomalyFree_georgiGlashowPatiSalam` : it is anomaly free.
- `SemisimpleExtension.not_isMaximal_georgiGlashowPatiSalam` : it is not maximal.

## iii. Table of contents

- A. The extension `su(5) ⊕ ps`
- B. Not maximal

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 28, the algebra `su(5) ⊕ ps` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(5) ⊕ ps`

-/

/-- The algebra `su(5) ⊕ ps` as a semisimple extension of the Standard Model gauge algebra, for
  three generations of fermions with right-handed neutrinos. The Georgi–Glashow gauge algebra acts
  alike on the first two generations, and the Pati–Salam gauge algebra acts on the third. -/
noncomputable def georgiGlashowPatiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (GeorgiGlashow.GaugeAlgebra × PatiSalam.GaugeAlgebra) :=
  georgiGlashow.shareFirstTwoGenerations patiSalam

/-- A Standard Model generator is sent to its image in the Georgi–Glashow gauge algebra and in the
  Pati–Salam gauge algebra. -/
@[simp]
lemma georgiGlashowPatiSalam_embedding : georgiGlashowPatiSalam.embedding =
    GeorgiGlashow.GaugeAlgebra.inclStandardModel.prod
      PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The Georgi–Glashow gauge algebra acts on each of the first two generations, and the
  Pati–Salam gauge algebra on the third. -/
@[simp]
lemma georgiGlashowPatiSalam_fermionRepresentation :
    georgiGlashowPatiSalam.fermionRepresentation =
      (georgiGlashow.fermionRepresentation.directSum georgiGlashow.fermionRepresentation).prod
        patiSalam.fermionRepresentation := rfl

/-- The extension `su(5) ⊕ ps` of three generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_georgiGlashowPatiSalam :
    georgiGlashowPatiSalam.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_shareFirstTwoGenerations isAnomalyFree_georgiGlashow isAnomalyFree_patiSalam

/-!

## B. Not maximal

-/

/-- The extension `su(5) ⊕ ps` of three generations is not maximal. It is contained in the larger
  anomaly-free extension `su(5)^⊕2 ⊕ ps`. -/
lemma not_isMaximal_georgiGlashowPatiSalam : ¬ georgiGlashowPatiSalam.IsMaximal :=
  not_isMaximal_shareFirstTwoGenerations isAnomalyFree_georgiGlashow isAnomalyFree_patiSalam

end SemisimpleExtension
