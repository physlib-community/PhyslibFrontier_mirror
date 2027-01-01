/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.MultipletIndex
/-!

# The right-handed neutrinos among the fermions of three generations

## i. Overview

Three generations of Standard Model fermions with right-handed neutrinos are `48` left-handed Weyl
fermions. We number them generation by generation, as
`StandardModel.generationsWithRightHandedNeutrinos 3` does, so that they are labelled by
`Fin (16 + 16 + 16)`. The right-handed neutrino is the last fermion of each generation.

A gauge algebra that mixes flavors of right-handed neutrinos acts on some of these three places.
Here we name the set of all three.

## ii. Key results

- `StandardModel.threeGenerationsRightHandedNeutrinoIndex` : the places of the right-handed
  neutrinos of three generations among the `48` fermions.

## iii. Table of contents

- A. The places of the right-handed neutrinos

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the matter is three generations of Standard Model fermions plus three Standard Model singlets,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace StandardModel

/-!

## A. The places of the right-handed neutrinos

-/

/-- The places of the right-handed neutrinos of three generations among the `48` fermions. -/
def threeGenerationsRightHandedNeutrinoIndex : Set (Fin (16 + 16 + 16)) :=
  Fin.castAdd 16 '' (Fin.castAdd 16 '' {rightHandedNeutrinoIndex} ∪
    Fin.natAdd 16 '' {rightHandedNeutrinoIndex}) ∪
    Fin.natAdd (16 + 16) '' {rightHandedNeutrinoIndex}

end StandardModel
