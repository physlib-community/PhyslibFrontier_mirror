/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.InclPatiSalam
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.ThreeGenerationsColorFlavor
/-!

# The three generations of `PatiSalam.threeGenerationsColorFlavor`

## i. Overview

The `48` fermions of `PatiSalam.threeGenerationsColorFlavor` are three generations of the `16`
fermions of `PatiSalam.oneGeneration`. Each of the twelve colors is one of the four Pati–Salam
colors in one of the three generations. So the generation of a fermion is read off from its color
among the twelve.

The Pati–Salam generators act alike on the four colors of each generation. So they do not mix the
three generations, and act on each generation as on the fermions of `PatiSalam.oneGeneration`.
In this sense `su(12) ⊕ su(2) ⊕ su(2)` contains the usual Pati–Salam model of three generations.

## ii. Key results

- `PatiSalam.threeGenerationsEquiv` : the place, among the `48` fermions, of each fermion of each
  generation.
- `PatiSalam.representationMatrix_threeGenerationsColorFlavor_inclPatiSalam` : the Pati–Salam
  generators act on each generation as on one generation, and do not mix them.

## iii. Table of contents

- A. The generation and the place in it of each fermion
- B. The Pati–Salam generators acting on the three generations

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(4N) ⊕ su(2)^⊕2` generalizes the Pati–Salam symmetry to `N` generations, through the
  embedding `su(4) ⊕ su(N) ⊂ su(4N)`, https://arxiv.org/pdf/2104.14555v3#page=2
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The generation and the place in it of each fermion

A left-handed fermion of `PatiSalam.threeGenerationsColorFlavor` has one of twelve colors and a
left-handed weak index. Its color is a Pati–Salam color in one of the three generations. This
Pati–Salam color and the weak index give a fermion of the `(4, 2, 1)` of `PatiSalam.oneGeneration`.
The same holds for the conjugates of the right-handed fermions and the `(4̄, 1, 2)`.

-/

/-- The place among the `48` fermions of `PatiSalam.threeGenerationsColorFlavor` of each of the
  `16` fermions of `PatiSalam.oneGeneration`, in each of the three generations. The generation
  of a fermion is read off from its color among the twelve. -/
def threeGenerationsEquiv : Fin 3 × Fin 16 ≃ Fin 48 :=
  let e : Fin 3 × Fin (4 * 2) ≃ Fin (12 * 2) :=
    ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans <| (Equiv.prodAssoc _ _ _).symm.trans <|
      (((Equiv.prodComm _ _).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans
        finProdFinEquiv
  ((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans <| (Equiv.prodSumDistrib _ _ _).trans <|
    (e.sumCongr e).trans finSumFinEquiv

/-- The left-handed fermion of generation `f` with color `c` and weak index `k` is the fermion of
  the `(12, 2, 1)` with weak index `k` whose color, among the twelve, is the color `c` of
  generation `f`. -/
lemma threeGenerationsEquiv_castAdd (f : Fin 3) (c : Fin 4) (k : Fin 2) :
    threeGenerationsEquiv (f, Fin.castAdd (4 * 2) (finProdFinEquiv (c, k))) =
      Fin.castAdd (12 * 2) (finProdFinEquiv ((finProdFinEquiv (c, f) : Fin 12), k)) := by
  simp only [threeGenerationsEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, finSumFinEquiv_symm_apply_castAdd, Equiv.prodSumDistrib_apply_left,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.prodAssoc_symm_apply, finSumFinEquiv_apply_left]

/-- The conjugate of the right-handed fermion of generation `f` with color `c` and right-handed
  weak index `k` is the fermion of the `(12̄, 1, 2)` with weak index `k` whose color, among the
  twelve, is the color `c` of generation `f`. -/
lemma threeGenerationsEquiv_natAdd (f : Fin 3) (c : Fin 4) (k : Fin 2) :
    threeGenerationsEquiv (f, Fin.natAdd (4 * 2) (finProdFinEquiv (c, k))) =
      Fin.natAdd (12 * 2) (finProdFinEquiv ((finProdFinEquiv (c, f) : Fin 12), k)) := by
  simp only [threeGenerationsEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, finSumFinEquiv_symm_apply_natAdd, Equiv.prodSumDistrib_apply_right,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.prodAssoc_symm_apply, finSumFinEquiv_apply_right]

/-!

## B. The Pati–Salam generators acting on the three generations

-/

/-- A Pati–Salam generator acts between two fermions of the same generation of
  `PatiSalam.threeGenerationsColorFlavor` as between the same fermions of
  `PatiSalam.oneGeneration`, and does not take a fermion to one of another generation. -/
lemma representationMatrix_threeGenerationsColorFlavor_inclPatiSalam (a : GaugeAlgebra)
    (f g : Fin 3) (x y : Fin 16) :
    threeGenerationsColorFlavor.representationMatrix (ColorFlavorGaugeAlgebra.inclPatiSalam a)
        (threeGenerationsEquiv (f, x)) (threeGenerationsEquiv (g, y)) =
      if f = g then oneGeneration.representationMatrix a x y else 0 := by
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun x => ?_) (fun x => ?_) x <;>
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun y => ?_) (fun y => ?_) y <;>
  obtain ⟨⟨c, k⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective x <;>
  obtain ⟨⟨c', k'⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective y
  · rw [threeGenerationsEquiv_castAdd, threeGenerationsEquiv_castAdd,
      representationMatrix_threeGenerationsColorFlavor_castAdd_castAdd,
      representationMatrix_oneGeneration_castAdd_castAdd]
    simp only [representationMatrix_tensorProduct_apply, defining_representationMatrix,
      ColorFlavorGaugeAlgebra.inclPatiSalam_fst_apply, ColorFlavorGaugeAlgebra.inclPatiSalam_snd,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all
  · rw [threeGenerationsEquiv_castAdd, threeGenerationsEquiv_natAdd,
      representationMatrix_threeGenerationsColorFlavor_castAdd_natAdd,
      representationMatrix_oneGeneration_castAdd_natAdd, ite_self]
  · rw [threeGenerationsEquiv_natAdd, threeGenerationsEquiv_castAdd,
      representationMatrix_threeGenerationsColorFlavor_natAdd_castAdd,
      representationMatrix_oneGeneration_natAdd_castAdd, ite_self]
  · rw [threeGenerationsEquiv_natAdd, threeGenerationsEquiv_natAdd,
      representationMatrix_threeGenerationsColorFlavor_natAdd_natAdd,
      representationMatrix_oneGeneration_natAdd_natAdd]
    simp only [representationMatrix_tensorProduct_apply, representationMatrix_conjugate,
      defining_representationMatrix, Matrix.neg_apply, Matrix.transpose_apply,
      ColorFlavorGaugeAlgebra.inclPatiSalam_fst_apply, ColorFlavorGaugeAlgebra.inclPatiSalam_snd,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all

end PatiSalam
