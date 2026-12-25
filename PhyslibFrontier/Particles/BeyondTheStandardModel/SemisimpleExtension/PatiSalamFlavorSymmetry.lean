/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.TwoGenerationsStandardModelFermionOrder
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Basic
/-!

# The Pati–Salam extension with a flavor symmetry, for two generations

## i. Overview

For two generations of Standard Model fermions with right-handed neutrinos, the algebra
`su(4) ⊕ su(2)^⊕4` is a semisimple extension of the Standard Model gauge algebra. It adds to the
Pati–Salam gauge algebra a flavor `su(2)` for the left-handed fermions and one for the
right-handed fermions. Allanach, Gripaios and Tooby-Smith give it as a generalization of the
Pati–Salam model to two generations.

The Standard Model gauge algebra is embedded through the Pati–Salam gauge algebra, with no flavor
component. The fermions are in the `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`, put in the Standard Model
numbering by `PatiSalam.twoGenerationsStandardModelFermionOrder`. The extension is anomaly free, so
it can be gauged.

## ii. Key results

- `SemisimpleExtension.patiSalamFlavorSymmetry` : the extension `su(4) ⊕ su(2)^⊕4`, for two
  generations.
- `SemisimpleExtension.isAnomalyFree_patiSalamFlavorSymmetry` : the extension is anomaly free.

## iii. Table of contents

- A. The Pati–Salam extension with a flavor symmetry

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4) ⊕ su(2)^⊕4` is given for two generations, with the fermions in the
  `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`, https://arxiv.org/pdf/2104.14555v3#page=2
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Pati–Salam extension with a flavor symmetry

-/

/-- The algebra `su(4) ⊕ su(2)^⊕4` as a semisimple extension of the Standard Model gauge algebra,
  for two generations of fermions with right-handed neutrinos. The Standard Model is embedded
  through the Pati–Salam gauge algebra, with no flavor component. The algebra acts on the fermions
  in the `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`, put in the Standard Model numbering. -/
noncomputable def patiSalamFlavorSymmetry :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 2)
      PatiSalam.FlavorSymmetryGaugeAlgebra where
  embedding := PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam.comp
    PatiSalam.GaugeAlgebra.inclStandardModel
  embedding_injective := PatiSalam.FlavorSymmetryGaugeAlgebra.injective_inclPatiSalam.comp
    PatiSalam.GaugeAlgebra.injective_inclStandardModel
  fermionRepresentation := PatiSalam.twoGenerationsWithFlavorSymmetry.reindex
    PatiSalam.twoGenerationsStandardModelFermionOrder
  fermionRepresentation_injective :=
    injective_toLieHom_reindex _ PatiSalam.injective_toLieHom_twoGenerationsWithFlavorSymmetry
  comp_embedding := congrArg FermionRepresentation.toLieHom
    PatiSalam.reindex_twoGenerationsWithFlavorSymmetry_comp_inclStandardModel

/-- The Standard Model gauge algebra is embedded in the extension `su(4) ⊕ su(2)^⊕4` through the
  Pati–Salam gauge algebra. -/
@[simp]
lemma patiSalamFlavorSymmetry_embedding : patiSalamFlavorSymmetry.embedding =
    PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam.comp
      PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The extension `su(4) ⊕ su(2)^⊕4` acts on the fermions as
  `PatiSalam.twoGenerationsWithFlavorSymmetry` does, in the Standard Model numbering. -/
@[simp]
lemma patiSalamFlavorSymmetry_fermionRepresentation :
    patiSalamFlavorSymmetry.fermionRepresentation =
      PatiSalam.twoGenerationsWithFlavorSymmetry.reindex
        PatiSalam.twoGenerationsStandardModelFermionOrder := rfl

/-- The extension `su(4) ⊕ su(2)^⊕4` of two generations is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_patiSalamFlavorSymmetry :
    patiSalamFlavorSymmetry.fermionRepresentation.IsAnomalyFree :=
  (isAnomalyFree_reindex_iff _ _).mpr PatiSalam.isAnomalyFree_twoGenerationsWithFlavorSymmetry

end SemisimpleExtension
