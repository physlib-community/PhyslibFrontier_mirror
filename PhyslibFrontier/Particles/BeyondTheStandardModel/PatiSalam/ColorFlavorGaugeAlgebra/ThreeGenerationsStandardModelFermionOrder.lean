/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.ThreeGenerationsEquiv
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.StandardModelFermionOrder
/-!

# The Standard Model numbering of three Pati–Salam generations with flavor as color

## i. Overview

The Standard Model lists the `48` fermions of three generations with right-handed neutrinos
generation by generation, `StandardModel.generationsWithRightHandedNeutrinos 3`.
`PatiSalam.threeGenerationsColorFlavor` lists them differently. It lists the left-handed fermions
of the three generations first, and then the conjugates of the right-handed ones.

Once the fermions are renumbered, each Pati–Salam generator acts on each generation separately,
as on one Pati–Salam generation in the Standard Model numbering. A Standard Model generator is a
Pati–Salam generator. So it acts on the renumbered fermions by the same matrix as in the Standard
Model. This makes `su(12) ⊕ su(2) ⊕ su(2)` an algebra that contains the Standard Model gauge
algebra, compatibly with its action on three generations.

## ii. Key results

- `PatiSalam.threeGenerationsStandardModelFermionOrder` : the Standard Model numbering of the
  fermions of `PatiSalam.threeGenerationsColorFlavor`.
- `PatiSalam.representationMatrix_reindex_threeGenerationsColorFlavor_inclPatiSalam` : in the
  Standard Model numbering, a Pati–Salam generator acts on each generation as on one generation.
- `PatiSalam.reindex_threeGenerationsColorFlavor_comp_inclStandardModel` : restricted to the
  Standard Model gauge algebra, the action of `su(12) ⊕ su(2) ⊕ su(2)` on three generations is the
  Standard Model action.

## iii. Table of contents

- A. The numbering of the fermions
- B. The restriction to the Pati–Salam gauge algebra
- C. The restriction to the Standard Model gauge algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(4N) ⊕ su(2)^⊕2` contains the Pati–Salam algebra for `N` generations,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 6, where `su(12) ⊕ su(2)^⊕2` is one of the algebras for three generations,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The numbering of the fermions

-/

/-- The place in the Standard Model numbering of each of the `48` fermions of
  `PatiSalam.threeGenerationsColorFlavor`. The fermions of the first generation take the places
  `0` to `15`, in the order of `PatiSalam.standardModelFermionOrder`. Those of the second
  generation take the places `16` to `31`, and those of the third the places `32` to `47`, in the
  same order. -/
def threeGenerationsStandardModelFermionOrder : Equiv.Perm (Fin 48) :=
  threeGenerationsEquiv.symm.trans <|
    ((Equiv.refl (Fin 3)).prodCongr standardModelFermionOrder).trans finProdFinEquiv

/-- The fermion at the place `x` of generation `f` in the Standard Model numbering is the fermion
  of generation `f` that has the place `x` in the numbering of one generation. -/
lemma threeGenerationsStandardModelFermionOrder_symm_finProdFinEquiv (f : Fin 3) (x : Fin 16) :
    threeGenerationsStandardModelFermionOrder.symm (finProdFinEquiv (f, x)) =
      threeGenerationsEquiv (f, standardModelFermionOrder.symm x) := by
  simp [threeGenerationsStandardModelFermionOrder]

/-!

## B. The restriction to the Pati–Salam gauge algebra

The Pati–Salam gauge algebra is inside `su(12) ⊕ su(2) ⊕ su(2)`, by
`PatiSalam.ColorFlavorGaugeAlgebra.inclPatiSalam`.

-/

/-- In the Standard Model numbering, a Pati–Salam generator acts between two fermions of the same
  generation of `PatiSalam.threeGenerationsColorFlavor` as between the same fermions of one
  Pati–Salam generation. It does not take a fermion to one of another generation. Here
  `finProdFinEquiv (f, x)` is the fermion at the place `x` of generation `f`. -/
lemma representationMatrix_reindex_threeGenerationsColorFlavor_inclPatiSalam (a : GaugeAlgebra)
    (f g : Fin 3) (x y : Fin 16) :
    (threeGenerationsColorFlavor.reindex
        threeGenerationsStandardModelFermionOrder).representationMatrix
        (ColorFlavorGaugeAlgebra.inclPatiSalam a) (finProdFinEquiv (f, x))
        (finProdFinEquiv (g, y)) =
      if f = g then (oneGeneration.reindex standardModelFermionOrder).representationMatrix a x y
      else 0 := by
  rw [representationMatrix_reindex_apply,
    threeGenerationsStandardModelFermionOrder_symm_finProdFinEquiv,
    threeGenerationsStandardModelFermionOrder_symm_finProdFinEquiv,
    representationMatrix_threeGenerationsColorFlavor_inclPatiSalam,
    representationMatrix_reindex_apply]

/-!

## C. The restriction to the Standard Model gauge algebra

The Standard Model gauge algebra is inside the Pati–Salam gauge algebra, by
`PatiSalam.GaugeAlgebra.inclStandardModel`.

-/

/-- Restricted to the Standard Model gauge algebra, the action of `su(12) ⊕ su(2) ⊕ su(2)` on
  three Pati–Salam generations is the Standard Model action on three generations with
  right-handed neutrinos, once the fermions are put in the Standard Model numbering. -/
lemma reindex_threeGenerationsColorFlavor_comp_inclStandardModel :
    (threeGenerationsColorFlavor.reindex threeGenerationsStandardModelFermionOrder).comp
        (ColorFlavorGaugeAlgebra.inclPatiSalam.comp GaugeAlgebra.inclStandardModel) =
      StandardModel.generationsWithRightHandedNeutrinos 3 := by
  refine FermionRepresentation.ext fun a => Matrix.ext fun i j => ?_
  obtain ⟨⟨f, x⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 16)).surjective i
  obtain ⟨⟨g, y⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 16)).surjective j
  rw [representationMatrix_comp, LieHom.comp_apply,
    representationMatrix_reindex_threeGenerationsColorFlavor_inclPatiSalam,
    ← representationMatrix_comp, reindex_oneGeneration_comp_inclStandardModel]
  exact (StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_finProdFinEquiv
    3 a f g x y).symm

end PatiSalam
