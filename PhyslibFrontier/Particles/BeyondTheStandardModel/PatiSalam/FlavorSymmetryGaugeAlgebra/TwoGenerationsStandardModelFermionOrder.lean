/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.GenerationEquiv
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.StandardModelFermionOrder
/-!

# The Standard Model numbering of two Pati–Salam generations

## i. Overview

The Standard Model lists the `32` fermions of two generations with right-handed neutrinos
generation by generation, `StandardModel.generationsWithRightHandedNeutrinos 2`.
`PatiSalam.twoGenerationsWithFlavorSymmetry` lists them differently. It lists the left-handed
fermions of both generations first, and then the conjugates of the right-handed ones.

Once the fermions are renumbered, each Standard Model generator acts on them by the same matrix
in the two models. A Standard Model generator is a Pati–Salam generator, with no flavor
component. So it acts on each generation separately, as on one Pati–Salam generation, and there
it acts as in the Standard Model. This makes `su(4) ⊕ su(2)^⊕4` an algebra that contains the
Standard Model gauge algebra, compatibly with its action on two generations.

## ii. Key results

- `PatiSalam.twoGenerationsStandardModelFermionOrder` : the Standard Model numbering of the
  fermions of two Pati–Salam generations.
- `PatiSalam.reindex_twoGenerationsWithFlavorSymmetry_comp_inclStandardModel` : restricted to the
  Standard Model gauge algebra, the action of `su(4) ⊕ su(2)^⊕4` on two generations is the
  Standard Model action.
- `PatiSalam.reindex_twoGenerationsWithFlavorSymmetry_comp_inclPatiSalam` : restricted to the
  Pati–Salam gauge algebra, it is two copies of the Pati–Salam action on one generation.

## iii. Table of contents

- A. The numbering of the fermions
- B. The restriction to the Standard Model gauge algebra
- C. The restriction to the Pati–Salam gauge algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(4) ⊕ su(2)^⊕4` is one of the algebras for two generations,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The numbering of the fermions

-/

/-- The place in the Standard Model numbering of each of the `32` fermions of
  `PatiSalam.twoGenerationsWithFlavorSymmetry`. The fermions of the first generation take the
  places `0` to `15`, in the order of `PatiSalam.standardModelFermionOrder`, and those of the
  second generation the places `16` to `31`, in the same order. -/
def twoGenerationsStandardModelFermionOrder : Equiv.Perm (Fin 32) :=
  generationEquiv.symm.trans <|
    ((Equiv.refl (Fin 2)).prodCongr standardModelFermionOrder).trans finProdFinEquiv

/-- The fermion at one of the first `16` places of the Standard Model numbering is the fermion of
  the first generation that has this place in the numbering of one generation. -/
lemma twoGenerationsStandardModelFermionOrder_symm_castAdd (x : Fin 16) :
    twoGenerationsStandardModelFermionOrder.symm (Fin.castAdd 16 x) =
      generationEquiv (0, standardModelFermionOrder.symm x) := by
  have h : Fin.castAdd 16 x = finProdFinEquiv ((0 : Fin 2), x) :=
    Fin.ext (by simp [finProdFinEquiv])
  rw [h]
  simp [twoGenerationsStandardModelFermionOrder]

/-- The fermion at one of the last `16` places of the Standard Model numbering is the fermion of
  the second generation that has this place in the numbering of one generation. -/
lemma twoGenerationsStandardModelFermionOrder_symm_natAdd (x : Fin 16) :
    twoGenerationsStandardModelFermionOrder.symm (Fin.natAdd 16 x) =
      generationEquiv (1, standardModelFermionOrder.symm x) := by
  have h : Fin.natAdd 16 x = finProdFinEquiv ((1 : Fin 2), x) :=
    Fin.ext (by simp [finProdFinEquiv])
  rw [h]
  simp [twoGenerationsStandardModelFermionOrder]

/-!

## B. The restriction to the Standard Model gauge algebra

The Standard Model gauge algebra is inside the Pati–Salam gauge algebra, by
`PatiSalam.GaugeAlgebra.inclStandardModel`. The Pati–Salam gauge algebra is inside
`su(4) ⊕ su(2)^⊕4`, by `PatiSalam.FlavorSymmetryGaugeAlgebra.inclPatiSalam`.

-/

/-- Restricted to the Standard Model gauge algebra, the action of `su(4) ⊕ su(2)^⊕4` on two
  Pati–Salam generations is the Standard Model action on two generations with right-handed
  neutrinos, once the fermions are put in the Standard Model numbering. -/
lemma reindex_twoGenerationsWithFlavorSymmetry_comp_inclStandardModel :
    (twoGenerationsWithFlavorSymmetry.reindex twoGenerationsStandardModelFermionOrder).comp
        (FlavorSymmetryGaugeAlgebra.inclPatiSalam.comp GaugeAlgebra.inclStandardModel) =
      StandardModel.generationsWithRightHandedNeutrinos 2 := by
  refine FermionRepresentation.ext fun a => Matrix.ext fun i j => ?_
  rw [StandardModel.generationsWithRightHandedNeutrinos_succ 1, representationMatrix_comp,
    representationMatrix_reindex_apply, LieHom.comp_apply]
  refine Fin.addCases (m := 16) (n := 16) (fun x => ?_) (fun x => ?_) i <;>
  refine Fin.addCases (m := 16) (n := 16) (fun y => ?_) (fun y => ?_) j
  · rw [twoGenerationsStandardModelFermionOrder_symm_castAdd,
      twoGenerationsStandardModelFermionOrder_symm_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam, ite_eq_left rfl,
      representationMatrix_directSum_castAdd_castAdd,
      ← reindex_oneGeneration_comp_inclStandardModel]
    rfl
  · rw [twoGenerationsStandardModelFermionOrder_symm_castAdd,
      twoGenerationsStandardModelFermionOrder_symm_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam,
      ite_eq_right zero_ne_one, representationMatrix_directSum_castAdd_natAdd]
  · rw [twoGenerationsStandardModelFermionOrder_symm_natAdd,
      twoGenerationsStandardModelFermionOrder_symm_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam,
      ite_eq_right one_ne_zero, representationMatrix_directSum_natAdd_castAdd]
  · rw [twoGenerationsStandardModelFermionOrder_symm_natAdd,
      twoGenerationsStandardModelFermionOrder_symm_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam, ite_eq_left rfl,
      representationMatrix_directSum_natAdd_natAdd,
      ← StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one,
      ← reindex_oneGeneration_comp_inclStandardModel]
    rfl

/-!

## C. The restriction to the Pati–Salam gauge algebra

A Pati–Salam generator has no flavor component, so it does not mix the two generations.

-/

/-- Restricted to the Pati–Salam gauge algebra, the action of `su(4) ⊕ su(2)^⊕4` on two
  generations is two copies of the Pati–Salam action on one generation, once the fermions are put
  in the Standard Model numbering. -/
lemma reindex_twoGenerationsWithFlavorSymmetry_comp_inclPatiSalam :
    (twoGenerationsWithFlavorSymmetry.reindex twoGenerationsStandardModelFermionOrder).comp
        FlavorSymmetryGaugeAlgebra.inclPatiSalam =
      (oneGeneration.reindex standardModelFermionOrder).directSum
        (oneGeneration.reindex standardModelFermionOrder) := by
  refine FermionRepresentation.ext fun a => Matrix.ext fun i j => ?_
  rw [representationMatrix_comp, representationMatrix_reindex_apply]
  refine Fin.addCases (m := 16) (n := 16) (fun x => ?_) (fun x => ?_) i <;>
  refine Fin.addCases (m := 16) (n := 16) (fun y => ?_) (fun y => ?_) j
  · rw [twoGenerationsStandardModelFermionOrder_symm_castAdd,
      twoGenerationsStandardModelFermionOrder_symm_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam, ite_eq_left rfl,
      representationMatrix_directSum_castAdd_castAdd, representationMatrix_reindex_apply]
  · rw [twoGenerationsStandardModelFermionOrder_symm_castAdd,
      twoGenerationsStandardModelFermionOrder_symm_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam,
      ite_eq_right zero_ne_one, representationMatrix_directSum_castAdd_natAdd]
  · rw [twoGenerationsStandardModelFermionOrder_symm_natAdd,
      twoGenerationsStandardModelFermionOrder_symm_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam,
      ite_eq_right one_ne_zero, representationMatrix_directSum_natAdd_castAdd]
  · rw [twoGenerationsStandardModelFermionOrder_symm_natAdd,
      twoGenerationsStandardModelFermionOrder_symm_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam, ite_eq_left rfl,
      representationMatrix_directSum_natAdd_natAdd, representationMatrix_reindex_apply]

end PatiSalam
