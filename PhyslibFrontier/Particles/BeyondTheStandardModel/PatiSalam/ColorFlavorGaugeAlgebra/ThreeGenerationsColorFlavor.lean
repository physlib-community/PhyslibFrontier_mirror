/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ColorFlavorGaugeAlgebra.Basic
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.OneGeneration
/-!

# Three Pati–Salam generations with flavor as color

## i. Overview

In the Pati–Salam model, one generation of fermions with a right-handed neutrino is in the
`(4, 2, 1) ⊕ (4̄, 1, 2)` of `su(4) ⊕ su(2) ⊕ su(2)`. With three generations there are three copies
of it. The four colors and the three generations can then be combined into twelve colors, acted
on by `su(12)`. The `48` left-handed Weyl fermions of three generations form the representation
`(12, 2, 1) ⊕ (12̄, 1, 2)` of `su(12) ⊕ su(2) ⊕ su(2)`, `PatiSalam.ColorFlavorGaugeAlgebra`.

This is the algebra `su(4N) ⊕ su(2) ⊕ su(2)` of Allanach, Gripaios and Tooby-Smith for `N = 3`
generations, row 6 of their Table I. The table gives the representation as
`(12̄, 2, 1) ⊕ (12, 1, 2)`, which is the same up to exchanging the `12` and the `12̄` of `su(12)`.
The action is anomaly free, because the `12` and the `12̄` come in equal numbers and `su(2)` has
no anomalous representations. It is also faithful, so it embeds `su(12) ⊕ su(2) ⊕ su(2)` in
`su(48)`.

## ii. Key results

- `PatiSalam.threeGenerationsColorFlavor` : `su(12) ⊕ su(2) ⊕ su(2)` acting on three generations.
- `PatiSalam.isAnomalyFree_threeGenerationsColorFlavor` : the action is anomaly free.
- `PatiSalam.injective_toLieHom_threeGenerationsColorFlavor` : the action is faithful.

## iii. Table of contents

- A. The action of `su(12) ⊕ su(2) ⊕ su(2)` on three generations
- B. Anomaly freedom and faithfulness

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4N) ⊕ su(2)^⊕2` is given for `N` generations, with flavor as the remaining
  `4N - 4` colors, https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 6, the algebra `su(12) ⊕ su(2)^⊕2` with its fermion representation,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The action of `su(12) ⊕ su(2) ⊕ su(2)` on three generations

The left-handed doublets feel only the `su(12)` and left-handed `su(2)` components of a generator.
They are in the `(12, 2)`, the tensor product of the defining representations of `su(12)` and
`su(2)`. The conjugates of the right-handed fermions feel only the `su(12)` and right-handed
`su(2)` components, and are in the `(12̄, 2)`.

-/

/-- The algebra `su(12) ⊕ su(2) ⊕ su(2)` acting on three generations of Pati–Salam fermions, in
  the `(12, 2, 1) ⊕ (12̄, 1, 2)`. The left-handed quark and lepton doublets of the three generations
  form the `(12, 2, 1)`. The charge conjugates of the right-handed fermions form the
  `(12̄, 1, 2)`. -/
noncomputable def threeGenerationsColorFlavor : FermionRepresentation ColorFlavorGaugeAlgebra 48 :=
  (((defining 12).tensorProduct (defining 2)).comp
      ((LieHom.fst ℝ _ _).prod ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _)))).directSum
    (((defining 12).conjugate.tensorProduct (defining 2)).comp
      ((LieHom.fst ℝ _ _).prod ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))

/-- Between two left-handed fermions, the first `24` fermions, a generator acts by the entry of its
  `su(12)` and left-handed `su(2)` components in the `(12, 2)`. -/
lemma representationMatrix_threeGenerationsColorFlavor_castAdd_castAdd
    (a : ColorFlavorGaugeAlgebra) (i j : Fin (12 * 2)) :
    threeGenerationsColorFlavor.representationMatrix a (Fin.castAdd (12 * 2) i)
        (Fin.castAdd (12 * 2) j) =
      ((defining 12).tensorProduct (defining 2)).representationMatrix (a.1, a.2.1) i j := by
  rw [threeGenerationsColorFlavor]
  exact representationMatrix_directSum_castAdd_castAdd _ _ _ _ _

/-- Between two conjugates of right-handed fermions, the last `24` fermions, a generator acts by
  the entry of its `su(12)` and right-handed `su(2)` components in the `(12̄, 2)`. -/
lemma representationMatrix_threeGenerationsColorFlavor_natAdd_natAdd
    (a : ColorFlavorGaugeAlgebra) (i j : Fin (12 * 2)) :
    threeGenerationsColorFlavor.representationMatrix a (Fin.natAdd (12 * 2) i)
        (Fin.natAdd (12 * 2) j) =
      ((defining 12).conjugate.tensorProduct (defining 2)).representationMatrix
        (a.1, a.2.2) i j := by
  rw [threeGenerationsColorFlavor]
  exact representationMatrix_directSum_natAdd_natAdd _ _ _ _ _

/-- No generator takes the conjugate of a right-handed fermion to a left-handed fermion. -/
lemma representationMatrix_threeGenerationsColorFlavor_castAdd_natAdd
    (a : ColorFlavorGaugeAlgebra) (i j : Fin (12 * 2)) :
    threeGenerationsColorFlavor.representationMatrix a (Fin.castAdd (12 * 2) i)
        (Fin.natAdd (12 * 2) j) = 0 := by
  rw [threeGenerationsColorFlavor]
  exact representationMatrix_directSum_castAdd_natAdd _ _ _ _ _

/-- No generator takes a left-handed fermion to the conjugate of a right-handed fermion. -/
lemma representationMatrix_threeGenerationsColorFlavor_natAdd_castAdd
    (a : ColorFlavorGaugeAlgebra) (i j : Fin (12 * 2)) :
    threeGenerationsColorFlavor.representationMatrix a (Fin.natAdd (12 * 2) i)
        (Fin.castAdd (12 * 2) j) = 0 := by
  rw [threeGenerationsColorFlavor]
  exact representationMatrix_directSum_natAdd_castAdd _ _ _ _ _

/-!

## B. Anomaly freedom and faithfulness

-/

/-- The algebra `su(12) ⊕ su(2) ⊕ su(2)` acts on three generations of Pati–Salam fermions without
  anomalies. -/
lemma isAnomalyFree_threeGenerationsColorFlavor :
    threeGenerationsColorFlavor.IsAnomalyFree := fun a b c => by
  have h2 := isAnomalyFree_su_two (defining 2)
  simp only [threeGenerationsColorFlavor, cubicAnomaly_directSum, cubicAnomaly_comp,
    cubicAnomaly_tensorProduct, cubicAnomaly_conjugate, LieHom.prod_apply, LieHom.coe_fst,
    LieHom.coe_comp, LieHom.coe_snd, Function.comp_apply, h2 _ _ _]
  ring

/-- Only the zero generator of `su(12) ⊕ su(2) ⊕ su(2)` acts trivially on three generations of
  Pati–Salam fermions. -/
lemma injective_toLieHom_threeGenerationsColorFlavor :
    Function.Injective threeGenerationsColorFlavor.toLieHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, V⟩ ha
  have hM : threeGenerationsColorFlavor.representationMatrix (X, W, V) = 0 := by
    rw [← val_toLieHom, ha]
    rfl
  rw [threeGenerationsColorFlavor, representationMatrix_directSum_eq_zero_iff] at hM
  have hL := injective_toLieHom_tensorProduct_defining (n := 12) (m := 2) (by norm_num)
    (by norm_num) (a₁ := (X, W)) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.1))
  have hR := injective_toLieHom_tensorProduct
    (injective_toLieHom_conjugate (R := defining 12) fun _ _ h => h) (R' := defining 2)
    (fun _ _ h => h) (by norm_num) (by norm_num) (a₁ := (X, V)) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.2))
  rw [Prod.mk_eq_zero] at hL hR
  rw [hL.1, hL.2, hR.2]
  rfl

end PatiSalam
