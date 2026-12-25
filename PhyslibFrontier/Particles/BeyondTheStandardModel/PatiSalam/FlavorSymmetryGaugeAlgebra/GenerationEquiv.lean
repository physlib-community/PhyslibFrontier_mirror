/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.InclPatiSalam
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.TwoGenerationsWithFlavorSymmetry
/-!

# The two generations of `PatiSalam.twoGenerationsWithFlavorSymmetry`

## i. Overview

The `32` fermions of `PatiSalam.twoGenerationsWithFlavorSymmetry` are two generations of the `16`
fermions of `PatiSalam.oneGeneration`. The generation of a fermion is its flavor index. For a
left-handed fermion this is its index under the left-handed flavor `su(2)`. For the conjugate of a
right-handed fermion it is its index under the right-handed flavor `su(2)`.

The Pati–Salam generators have no flavor component. So they do not mix the two generations, and
act on each generation as on the fermions of `PatiSalam.oneGeneration`.

## ii. Key results

- `PatiSalam.generationEquiv` : the place, among the `32` fermions, of each fermion of each
  generation.
- `PatiSalam.representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam` : the
  Pati–Salam generators act on each generation as on one generation, and do not mix them.

## iii. Table of contents

- A. The generation and the place in it of each fermion
- B. The Pati–Salam generators acting on the two generations

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the flavor symmetry `su(2)^⊕2` acts on the two generations of each Pati–Salam representation,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The generation and the place in it of each fermion

A left-handed fermion of `PatiSalam.twoGenerationsWithFlavorSymmetry` has a color, a left-handed
weak index and a flavor index. Its color and weak index give a fermion of the `(4, 2, 1)` of
`PatiSalam.oneGeneration`, and its flavor index is its generation. The same holds for the
conjugates of the right-handed fermions and the `(4̄, 1, 2)`.

-/

/-- The place among the `32` fermions of `PatiSalam.twoGenerationsWithFlavorSymmetry` of each of
  the `16` fermions of `PatiSalam.oneGeneration`, in each of the two generations. The generation
  of a fermion is its flavor index. -/
def generationEquiv : Fin 2 × Fin 16 ≃ Fin 32 :=
  let e : Fin 2 × Fin (4 * 2) ≃ Fin (4 * (2 * 2)) :=
    ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans <| (Equiv.prodComm _ _).trans <|
      (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr finProdFinEquiv).trans
        finProdFinEquiv
  ((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans <| (Equiv.prodSumDistrib _ _ _).trans <|
    (e.sumCongr e).trans finSumFinEquiv

/-- The left-handed fermion of generation `f` with color `c` and weak index `k` is the fermion of
  the `(4, 2, 2, 1, 1)` with color `c`, weak index `k` and flavor index `f`. -/
lemma generationEquiv_castAdd (f : Fin 2) (c : Fin 4) (k : Fin 2) :
    generationEquiv (f, Fin.castAdd (4 * 2) (finProdFinEquiv (c, k))) =
      Fin.castAdd (4 * (2 * 2)) (finProdFinEquiv (c, finProdFinEquiv (k, f))) := by
  simp only [generationEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, finSumFinEquiv_symm_apply_castAdd, Equiv.prodSumDistrib_apply_left,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.prodAssoc_apply, finSumFinEquiv_apply_left]

/-- The conjugate of the right-handed fermion of generation `f` with color `c` and right-handed
  weak index `k` is the fermion of the `(4̄, 1, 1, 2, 2)` with color `c`, weak index `k` and flavor
  index `f`. -/
lemma generationEquiv_natAdd (f : Fin 2) (c : Fin 4) (k : Fin 2) :
    generationEquiv (f, Fin.natAdd (4 * 2) (finProdFinEquiv (c, k))) =
      Fin.natAdd (4 * (2 * 2)) (finProdFinEquiv (c, finProdFinEquiv (k, f))) := by
  simp only [generationEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, finSumFinEquiv_symm_apply_natAdd, Equiv.prodSumDistrib_apply_right,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.prodAssoc_apply, finSumFinEquiv_apply_right]

/-!

## B. The Pati–Salam generators acting on the two generations

-/

/-- A Pati–Salam generator acts between two fermions of the same generation of
  `PatiSalam.twoGenerationsWithFlavorSymmetry` as between the same fermions of
  `PatiSalam.oneGeneration`, and does not take a fermion to one of the other generation. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry_inclPatiSalam (a : GaugeAlgebra)
    (f g : Fin 2) (x y : Fin 16) :
    twoGenerationsWithFlavorSymmetry.representationMatrix
        (FlavorSymmetryGaugeAlgebra.inclPatiSalam a) (generationEquiv (f, x))
        (generationEquiv (g, y)) =
      if f = g then oneGeneration.representationMatrix a x y else 0 := by
  obtain ⟨X, W, V⟩ := a
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun x => ?_) (fun x => ?_) x <;>
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun y => ?_) (fun y => ?_) y <;>
  obtain ⟨⟨c, k⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective x <;>
  obtain ⟨⟨c', k'⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective y
  · rw [generationEquiv_castAdd, generationEquiv_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_castAdd_castAdd,
      representationMatrix_oneGeneration_castAdd_castAdd]
    exact representationMatrix_tensorProduct_tensorProduct_mk_zero_apply _ _ _ X W c c' k k' f g
  · rw [generationEquiv_castAdd, generationEquiv_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_castAdd_natAdd,
      representationMatrix_oneGeneration_castAdd_natAdd, ite_self]
  · rw [generationEquiv_natAdd, generationEquiv_castAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_natAdd_castAdd,
      representationMatrix_oneGeneration_natAdd_castAdd, ite_self]
  · rw [generationEquiv_natAdd, generationEquiv_natAdd,
      representationMatrix_twoGenerationsWithFlavorSymmetry_natAdd_natAdd,
      representationMatrix_oneGeneration_natAdd_natAdd]
    exact representationMatrix_tensorProduct_tensorProduct_mk_zero_apply _ _ _ X V c c' k k' f g

end PatiSalam
