/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FlavorSymmetryGaugeAlgebra.Basic
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.OneGeneration
/-!

# Two Pati–Salam generations with an `su(2) ⊕ su(2)` flavor symmetry

## i. Overview

In the Pati–Salam model, one generation of fermions with a right-handed neutrino forms two
irreducible representations of `su(4) ⊕ su(2) ⊕ su(2)`. The left-handed doublets form the
`(4, 2, 1)`, and the charge conjugates of the right-handed fermions form the `(4̄, 1, 2)`. With two
generations, each of these comes twice. A flavor `su(2)` can then rotate the two copies of the
`(4, 2, 1)` into each other, and a second flavor `su(2)` the two copies of the `(4̄, 1, 2)`. Such a
flavor symmetry needs at least two generations.

This gives the algebra `su(4) ⊕ su(2)^⊕4`, `PatiSalam.FlavorSymmetryGaugeAlgebra`, with factors in
this order:

- the `su(4)` of the four colors;
- the left-handed weak `su(2)`;
- the flavor `su(2)` of the left-handed fermions;
- the right-handed weak `su(2)`;
- the flavor `su(2)` of the right-handed fermions.

The `32` left-handed Weyl fermions of two generations form the representation
`(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`. Allanach, Gripaios and Tooby-Smith point out that this is
anomaly free, because `su(2)` has no anomalous representations. Restricted to `su(4)` it is
vector-like, `4^⊕4 ⊕ 4̄^⊕4`. The action is also faithful, so it embeds `su(4) ⊕ su(2)^⊕4` in
`su(32)`.

## ii. Key results

- `PatiSalam.twoGenerationsWithFlavorSymmetry` : `su(4) ⊕ su(2)^⊕4` acting on two generations.
- `PatiSalam.isAnomalyFree_twoGenerationsWithFlavorSymmetry` : the action is anomaly free.
- `PatiSalam.injective_toLieHom_twoGenerationsWithFlavorSymmetry` : the action is faithful.

## iii. Table of contents

- A. The action of `su(4) ⊕ su(2)^⊕4` on two generations
- B. Anomaly freedom and faithfulness

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4) ⊕ su(2)^⊕4` acts on two generations in the
  `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`, https://arxiv.org/pdf/2104.14555v3#page=2
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The action of `su(4) ⊕ su(2)^⊕4` on two generations

The left-handed fermions feel only the color, left-handed weak and left-handed flavor components
of a generator. They are in the `(4, (2, 2))`, the tensor product of the defining representation of
`su(4)` with the bifundamental `(2, 2)` of `su(2) ⊕ su(2)`. The conjugates of the right-handed
fermions feel only the color, right-handed weak and right-handed flavor components, and are in
the `(4̄, (2, 2))`.

-/

/-- The algebra `su(4) ⊕ su(2)^⊕4` acting on two generations of Pati–Salam fermions, in the
  `(4, 2, 2, 1, 1) ⊕ (4̄, 1, 1, 2, 2)`. The factors are the color `su(4)`, then the left-handed
  weak and flavor `su(2)`s, then the right-handed weak and flavor `su(2)`s.

  Allanach, Gripaios and Tooby-Smith give this extension of the Pati–Salam model to two
  generations. It exists because each one-generation Pati–Salam representation comes twice. It is
  an example of an anomaly-free algebra that adds a flavor symmetry, acting on the two copies of
  each Pati–Salam representation, to the gauge symmetry. -/
noncomputable def twoGenerationsWithFlavorSymmetry :
    FermionRepresentation FlavorSymmetryGaugeAlgebra 32 :=
  (((defining 4).tensorProduct ((defining 2).tensorProduct (defining 2))).comp
      ((LieHom.fst ℝ _ _).prod (((LieHom.fst ℝ _ _).prod
        ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _))).comp (LieHom.snd ℝ _ _)))).directSum
    (((defining 4).conjugate.tensorProduct ((defining 2).tensorProduct (defining 2))).comp
      ((LieHom.fst ℝ _ _).prod (((LieHom.fst ℝ _ _).prod (LieHom.snd ℝ _ _)).comp
        ((LieHom.snd ℝ _ _).comp ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))))

/-- A generator `a` acts on two generations by the block-diagonal matrix whose blocks are its
  action `(a.1, (a.2.1, a.2.2.1))` on the `(4, (2, 2))` and `(a.1, (a.2.2.2.1, a.2.2.2.2))` on the
  `(4̄, (2, 2))`. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry (a : FlavorSymmetryGaugeAlgebra) :
    twoGenerationsWithFlavorSymmetry.representationMatrix a =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
        (((defining 4).tensorProduct ((defining 2).tensorProduct (defining 2))).representationMatrix
          (a.1, (a.2.1, a.2.2.1))) 0 0
        (((defining 4).conjugate.tensorProduct
          ((defining 2).tensorProduct (defining 2))).representationMatrix
          (a.1, (a.2.2.2.1, a.2.2.2.2)))) := rfl

/-- Between two left-handed fermions, the first sixteen fermions, a generator acts by the entry
  of its color, left-handed weak and left-handed flavor components in the `(4, (2, 2))`. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry_castAdd_castAdd
    (a : FlavorSymmetryGaugeAlgebra) (i j : Fin (4 * (2 * 2))) :
    twoGenerationsWithFlavorSymmetry.representationMatrix a (Fin.castAdd (4 * (2 * 2)) i)
        (Fin.castAdd (4 * (2 * 2)) j) =
      ((defining 4).tensorProduct ((defining 2).tensorProduct (defining 2))).representationMatrix
        (a.1, (a.2.1, a.2.2.1)) i j := by
  rw [twoGenerationsWithFlavorSymmetry]
  exact representationMatrix_directSum_castAdd_castAdd _ _ _ _ _

/-- Between two conjugates of right-handed fermions, the last sixteen fermions, a generator acts
  by the entry of its color, right-handed weak and right-handed flavor components in the
  `(4̄, (2, 2))`. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry_natAdd_natAdd
    (a : FlavorSymmetryGaugeAlgebra) (i j : Fin (4 * (2 * 2))) :
    twoGenerationsWithFlavorSymmetry.representationMatrix a (Fin.natAdd (4 * (2 * 2)) i)
        (Fin.natAdd (4 * (2 * 2)) j) =
      ((defining 4).conjugate.tensorProduct
        ((defining 2).tensorProduct (defining 2))).representationMatrix
        (a.1, (a.2.2.2.1, a.2.2.2.2)) i j := by
  rw [twoGenerationsWithFlavorSymmetry]
  exact representationMatrix_directSum_natAdd_natAdd _ _ _ _ _

/-- No generator takes the conjugate of a right-handed fermion to a left-handed fermion. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry_castAdd_natAdd
    (a : FlavorSymmetryGaugeAlgebra) (i j : Fin (4 * (2 * 2))) :
    twoGenerationsWithFlavorSymmetry.representationMatrix a (Fin.castAdd (4 * (2 * 2)) i)
        (Fin.natAdd (4 * (2 * 2)) j) = 0 := by
  rw [twoGenerationsWithFlavorSymmetry]
  exact representationMatrix_directSum_castAdd_natAdd _ _ _ _ _

/-- No generator takes a left-handed fermion to the conjugate of a right-handed fermion. -/
lemma representationMatrix_twoGenerationsWithFlavorSymmetry_natAdd_castAdd
    (a : FlavorSymmetryGaugeAlgebra) (i j : Fin (4 * (2 * 2))) :
    twoGenerationsWithFlavorSymmetry.representationMatrix a (Fin.natAdd (4 * (2 * 2)) i)
        (Fin.castAdd (4 * (2 * 2)) j) = 0 := by
  rw [twoGenerationsWithFlavorSymmetry]
  exact representationMatrix_directSum_natAdd_castAdd _ _ _ _ _

/-!

## B. Anomaly freedom and faithfulness

-/

/-- The algebra `su(4) ⊕ su(2)^⊕4` acts on two generations of Pati–Salam fermions without
  anomalies. -/
lemma isAnomalyFree_twoGenerationsWithFlavorSymmetry :
    twoGenerationsWithFlavorSymmetry.IsAnomalyFree := fun a b c => by
  have h2 := isAnomalyFree_su_two (defining 2)
  simp only [twoGenerationsWithFlavorSymmetry, cubicAnomaly_directSum, cubicAnomaly_comp,
    cubicAnomaly_tensorProduct, cubicAnomaly_conjugate, LieHom.prod_apply, LieHom.coe_fst,
    LieHom.coe_comp, LieHom.coe_snd, Function.comp_apply, h2 _ _ _]
  ring

/-- Only the zero generator of `su(4) ⊕ su(2)^⊕4` acts trivially on two generations of
  Pati–Salam fermions. -/
lemma injective_toLieHom_twoGenerationsWithFlavorSymmetry :
    Function.Injective twoGenerationsWithFlavorSymmetry.toLieHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, F, V, F'⟩ ha
  have hM : twoGenerationsWithFlavorSymmetry.representationMatrix (X, W, F, V, F') = 0 := by
    rw [← val_toLieHom, ha]
    rfl
  rw [twoGenerationsWithFlavorSymmetry, representationMatrix_directSum_eq_zero_iff] at hM
  have h22 := injective_toLieHom_tensorProduct_defining (n := 2) (m := 2) (by norm_num)
    (by norm_num)
  have hL := injective_toLieHom_tensorProduct (R := defining 4) (fun _ _ h => h) h22
    (by norm_num) (by norm_num) (a₁ := (X, (W, F))) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.1))
  have hR := injective_toLieHom_tensorProduct
    (injective_toLieHom_conjugate (R := defining 4) fun _ _ h => h) h22
    (by norm_num) (by norm_num) (a₁ := (X, (V, F'))) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.2))
  simp only [Prod.mk_eq_zero] at hL hR
  rw [hL.1, hL.2.1, hL.2.2, hR.2.1, hR.2.2]
  rfl

end PatiSalam
