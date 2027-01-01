/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.AddSingletGaugeAlgebra
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.ThreeGeorgiGlashow.Basic
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.FirstTwoGenerationsRightHandedNeutrinoIndex
public import PhyslibFrontier.QFT.FermionRepresentation.Defining
/-!

# The algebra `su(5)^⊕3 ⊕ su(2)` with an `su(2)` acting on two right-handed neutrinos

## i. Overview

In the Georgi–Glashow model the right-handed neutrino of each generation is a singlet of `su(5)`.
So an `su(2)` can rotate the right-handed neutrinos of two generations into each other, in a
doublet, leaving the third neutrino and all the other fermions alone. Adding this `su(2)` to the
extension `su(5)^⊕3` of three generations, with one `su(5)` for each generation, gives the algebra
`su(5)^⊕3 ⊕ su(2)`. It is anomaly free, since `su(2)` has no anomalous representations.

This is row 175 of Table II of Allanach, Gripaios and Tooby-Smith, which lists the algebras for
three generations that are neither maximal nor minimal. The table writes the neutrinos as
`(1, 2) ⊕ (1, 1)`, without saying which two of the three form the doublet. The choices are related
by a change of basis of the three neutrinos, which commutes with the Standard Model gauge algebra.
Here the doublet is the neutrinos of the first two generations.

## ii. Key results

- `SemisimpleExtension.threeGeorgiGlashowNeutrinoDoublet` : the extension `su(5)^⊕3 ⊕ su(2)`.
- `SemisimpleExtension.isAnomalyFree_threeGeorgiGlashowNeutrinoDoublet` : it is anomaly free.

## iii. Table of contents

- A. The extension `su(5)^⊕3 ⊕ su(2)`

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 9,
  Table II, row 175, the algebra `su(5)^⊕3 ⊕ su(2)` with its fermion representation, neither
  maximal nor minimal, https://arxiv.org/pdf/2104.14555v3#page=9 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The extension `su(5)^⊕3 ⊕ su(2)`

-/

/-- The extension `su(5)^⊕3 ⊕ su(2)` of three generations. Each generation has its own `su(5)`, and
  the `su(2)` acts on the right-handed neutrinos of the first two generations as a doublet. -/
noncomputable def threeGeorgiGlashowNeutrinoDoublet :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 3)
      (((GeorgiGlashow.GaugeAlgebra × GeorgiGlashow.GaugeAlgebra) × GeorgiGlashow.GaugeAlgebra) ×
        SULieAlgebra 2 ℂ) :=
  threeGeorgiGlashow.addSingletGaugeAlgebra (defining 2) (defining_toLieHom_injective 2)
    firstTwoGenerationsRightHandedNeutrinoIndex
    (actsTriviallyOn_threeGeorgiGlashow.mono
  range_firstTwoGenerationsRightHandedNeutrinoIndex_subset_threeGenerationsRightHandedNeutrinoIndex)

/-- The extension `su(5)^⊕3 ⊕ su(2)` of three generations is anomaly free. -/
lemma isAnomalyFree_threeGeorgiGlashowNeutrinoDoublet :
    threeGeorgiGlashowNeutrinoDoublet.fermionRepresentation.IsAnomalyFree :=
  isAnomalyFree_addSingletGaugeAlgebra _ _ _ _ _ isAnomalyFree_threeGeorgiGlashow
    (isAnomalyFree_su_two _)

end SemisimpleExtension
