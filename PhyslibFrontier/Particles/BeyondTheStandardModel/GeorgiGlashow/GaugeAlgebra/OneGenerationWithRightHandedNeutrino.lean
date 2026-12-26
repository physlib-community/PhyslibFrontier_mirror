/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.OneGeneration
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# The Georgi–Glashow gauge algebra and the right-handed neutrino

## i. Overview

A right-handed neutrino feels none of the Standard Model gauge interactions. In the Georgi–Glashow
model it is added to the `5̄ ⊕ 10` of one generation as a singlet of `su(5)`. The gauge algebra then
acts on `16` left-handed Weyl fermions in the `5̄ ⊕ 10 ⊕ 1`.

A singlet has no anomaly, so the model stays anomaly free. The action is still faithful, so `su(5)`
is a subalgebra of `su(16)`.

## ii. Key results

- `GeorgiGlashow.oneGenerationWithRightHandedNeutrino` : `su(5)` acting on one generation of
  fermions with a right-handed neutrino.
- `GeorgiGlashow.isAnomalyFree_oneGenerationWithRightHandedNeutrino` : the action is anomaly free.
- `GeorgiGlashow.injective_toLieHom_oneGenerationWithRightHandedNeutrino` : the action is faithful.

## iii. Table of contents

- A. The action of the gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)` of the model),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(5)` is a subalgebra of `su(16)` when there is a singlet neutrino,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace GeorgiGlashow

open FermionRepresentation

/-!

## A. The action of the gauge algebra

-/

/-- The Georgi–Glashow gauge algebra `su(5)` acting on one generation of fermions with a
  right-handed neutrino, in the `5̄ ⊕ 10 ⊕ 1`. The right-handed neutrino is the singlet. -/
noncomputable def oneGenerationWithRightHandedNeutrino :
    FermionRepresentation GaugeAlgebra (5 + Nat.choose 5 2 + 1) :=
  oneGeneration.directSum (trivial GaugeAlgebra 1)

/-- A generator `a` acts on one generation with a right-handed neutrino as on `oneGeneration`, and
  by zero on the right-handed neutrino. -/
lemma representationMatrix_oneGenerationWithRightHandedNeutrino (a : GaugeAlgebra) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (oneGeneration.representationMatrix a) 0 0 0) := rfl

/-- The Georgi–Glashow gauge algebra acts on one generation with a right-handed neutrino without
  anomalies. -/
lemma isAnomalyFree_oneGenerationWithRightHandedNeutrino :
    oneGenerationWithRightHandedNeutrino.IsAnomalyFree :=
  isAnomalyFree_oneGeneration.directSum (isAnomalyFree_trivial _ 1)

/-- Different generators of `su(5)` act differently on one generation with a right-handed
  neutrino. -/
lemma injective_toLieHom_oneGenerationWithRightHandedNeutrino :
    Function.Injective oneGenerationWithRightHandedNeutrino.toLieHom :=
  injective_toLieHom_directSum_left _ injective_toLieHom_oneGeneration

end GeorgiGlashow
