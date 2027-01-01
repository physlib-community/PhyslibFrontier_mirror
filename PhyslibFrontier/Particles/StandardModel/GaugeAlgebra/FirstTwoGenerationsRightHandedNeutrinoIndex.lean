/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.ThreeGenerationsRightHandedNeutrinoIndex
/-!

# The right-handed neutrinos of the first two of three generations

## i. Overview

A gauge algebra such as `su(2)` can rotate the right-handed neutrinos of two of the three
generations into each other, in a doublet. Here we name the places of the neutrinos of the first two
generations among the `48` left-handed Weyl fermions, numbered generation by generation as
`StandardModel.generationsWithRightHandedNeutrinos 3` does.

## ii. Key results

- `StandardModel.firstTwoGenerationsRightHandedNeutrinoIndex` : the places of the right-handed
  neutrinos of the first two generations, as an injective map from `Fin 2`.

## iii. Table of contents

- A. The places of the two right-handed neutrinos

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 9,
  Table II, row 175, where an `su(2)` acts on two of the three right-handed neutrinos,
  https://arxiv.org/pdf/2104.14555v3#page=9 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace StandardModel

/-!

## A. The places of the two right-handed neutrinos

-/

/-- The places of the right-handed neutrinos of the first two of three generations among the `48`
  fermions. -/
def firstTwoGenerationsRightHandedNeutrinoIndex : Fin 2 ↪ Fin (16 + 16 + 16) where
  toFun a := ![Fin.castAdd 16 (Fin.castAdd 16 rightHandedNeutrinoIndex),
    Fin.castAdd 16 (Fin.natAdd 16 rightHandedNeutrinoIndex)] a
  inj' := by decide

/-- The right-handed neutrinos of the first two generations are among those of three
  generations. -/
lemma
range_firstTwoGenerationsRightHandedNeutrinoIndex_subset_threeGenerationsRightHandedNeutrinoIndex :
    Set.range firstTwoGenerationsRightHandedNeutrinoIndex ⊆
      threeGenerationsRightHandedNeutrinoIndex := by
  rintro _ ⟨a, rfl⟩
  fin_cases a
  · exact Or.inl ⟨_, Or.inl ⟨_, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, Or.inr ⟨_, rfl, rfl⟩, rfl⟩

end StandardModel
