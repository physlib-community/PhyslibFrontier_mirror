/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.TensorProduct
/-!

# The Pati–Salam gauge algebra acting on one generation of fermions

## i. Overview

In the Pati–Salam model, one generation of Standard Model fermions together with a right-handed
neutrino makes `16` left-handed Weyl fermions, in the representation `(4, 2, 1) ⊕ (4̄, 1, 2)` of
the gauge algebra `su(4) ⊕ su(2) ⊕ su(2)`.

- The left-handed quark doublet and lepton doublet form the `(4, 2, 1)`, eight fermions. The lepton
  doublet carries the fourth color.
- The charge conjugates of the right-handed quarks, the right-handed electron and the right-handed
  neutrino form the `(4̄, 1, 2)`, eight fermions.

Charge conjugation turns the right-handed doublet `2` into a `2̄`. For `su(2)` the `2̄` is
equivalent to the `2`, so it is written `2` here.

This action is anomaly free. Restricted to `su(4)` it is vector-like, `4^⊕2 ⊕ 4̄^⊕2`, and the two
`su(2)` factors have no anomalous representations. It is also faithful, meaning that only the zero
generator acts trivially on the fermions. So it embeds the Pati–Salam gauge algebra in `su(16)`.

## ii. Key results

- `PatiSalam.oneGeneration` : the Pati–Salam gauge algebra acting on one generation.
- `PatiSalam.isAnomalyFree_oneGeneration` : the action is anomaly free.
- `PatiSalam.injective_toLieHom_oneGeneration` : the action is faithful.

## iii. Table of contents

- A. The action of the Pati–Salam gauge algebra
- B. Anomaly freedom and faithfulness

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the three quark colors and the lepton combined into 16-component chiral
  multiplets), https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the
  representation of `SU(4) × SU(2) × SU(2)` on the fermions of one generation),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `ps` is one of the algebras for one generation of fermions plus a singlet neutrino, and a
  subalgebra of `su(16)`, https://arxiv.org/pdf/2104.14555v3#page=1
  [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The action of the Pati–Salam gauge algebra

The left-handed doublets feel only the `su(4)` and left-handed `su(2)` components of a generator,
and the conjugates of the right-handed fermions only its `su(4)` and right-handed `su(2)`
components. So the left-handed doublets are in the tensor product of the defining representations
of `su(4)` and `su(2)`, the `(4, 2)`. The conjugates of the right-handed fermions are in the
conjugate of the `su(4)` defining representation tensored with the `su(2)` one, the `(4̄, 2)`.
Each set is acted on through the projection of the gauge algebra onto two of its factors.

-/

/-- The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` acting on one generation of fermions with
  a right-handed neutrino, in the `(4, 2, 1) ⊕ (4̄, 1, 2)`. The left-handed quark and lepton
  doublets form the `(4, 2, 1)`. The charge conjugates of the right-handed fermions form the
  `(4̄, 1, 2)`. Pati and Salam (1974) put these quarks and leptons in 16-component multiplets. -/
noncomputable def oneGeneration : FermionRepresentation GaugeAlgebra 16 :=
  (((defining 4).tensorProduct (defining 2)).comp
      ((LieHom.fst ℝ (SULieAlgebra 4 ℂ) (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)).prod
        ((LieHom.fst ℝ (SULieAlgebra 2 ℂ) (SULieAlgebra 2 ℂ)).comp
          (LieHom.snd ℝ (SULieAlgebra 4 ℂ) (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ))))).directSum
    (((defining 4).conjugate.tensorProduct (defining 2)).comp
      ((LieHom.fst ℝ (SULieAlgebra 4 ℂ) (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)).prod
        ((LieHom.snd ℝ (SULieAlgebra 2 ℂ) (SULieAlgebra 2 ℂ)).comp
          (LieHom.snd ℝ (SULieAlgebra 4 ℂ) (SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ)))))

/-- A generator `a` acts on one generation by the block-diagonal matrix whose blocks are its
  action `(a.1, a.2.1)` on the `(4, 2)` and `(a.1, a.2.2)` on the `(4̄, 2)`. -/
lemma representationMatrix_oneGeneration (a : GaugeAlgebra) :
    oneGeneration.representationMatrix a = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (((defining 4).tensorProduct (defining 2)).representationMatrix
        (a.1, a.2.1)) 0 0
        (((defining 4).conjugate.tensorProduct (defining 2)).representationMatrix
          (a.1, a.2.2))) := rfl

/-- Between two fermions of the left-handed doublets, the first eight fermions, a generator acts
  by the entry of its `su(4)` and left-handed `su(2)` components in the `(4, 2)`. -/
lemma representationMatrix_oneGeneration_castAdd_castAdd (a : GaugeAlgebra) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix a (Fin.castAdd (4 * 2) i) (Fin.castAdd (4 * 2) j) =
      ((defining 4).tensorProduct (defining 2)).representationMatrix (a.1, a.2.1) i j := by
  rw [oneGeneration]
  exact representationMatrix_directSum_castAdd_castAdd _ _ _ _ _

/-- Between two conjugates of right-handed fermions, the last eight fermions, a generator acts by
  the entry of its `su(4)` and right-handed `su(2)` components in the `(4̄, 2)`. -/
lemma representationMatrix_oneGeneration_natAdd_natAdd (a : GaugeAlgebra) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix a (Fin.natAdd (4 * 2) i) (Fin.natAdd (4 * 2) j) =
      ((defining 4).conjugate.tensorProduct (defining 2)).representationMatrix
        (a.1, a.2.2) i j := by
  rw [oneGeneration]
  exact representationMatrix_directSum_natAdd_natAdd _ _ _ _ _

/-- No generator takes the conjugate of a right-handed fermion to a left-handed doublet. -/
lemma representationMatrix_oneGeneration_castAdd_natAdd (a : GaugeAlgebra) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix a (Fin.castAdd (4 * 2) i) (Fin.natAdd (4 * 2) j) = 0 := by
  rw [oneGeneration]
  exact representationMatrix_directSum_castAdd_natAdd _ _ _ _ _

/-- No generator takes a left-handed doublet to the conjugate of a right-handed fermion. -/
lemma representationMatrix_oneGeneration_natAdd_castAdd (a : GaugeAlgebra) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix a (Fin.natAdd (4 * 2) i) (Fin.castAdd (4 * 2) j) = 0 := by
  rw [oneGeneration]
  exact representationMatrix_directSum_natAdd_castAdd _ _ _ _ _

/-!

## B. Anomaly freedom and faithfulness

-/

/-- The Pati–Salam gauge algebra acts on one generation of fermions without anomalies. -/
lemma isAnomalyFree_oneGeneration : oneGeneration.IsAnomalyFree := fun a b c => by
  have h2 := isAnomalyFree_su_two (defining 2)
  simp only [oneGeneration, cubicAnomaly_directSum, cubicAnomaly_comp, cubicAnomaly_tensorProduct,
    cubicAnomaly_conjugate, LieHom.prod_apply, LieHom.coe_fst, LieHom.coe_comp, LieHom.coe_snd,
    Function.comp_apply, h2 _ _ _]
  ring

/-- Only the zero generator of the Pati–Salam gauge algebra acts trivially on one generation of
  fermions. -/
lemma injective_toLieHom_oneGeneration : Function.Injective oneGeneration.toLieHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, V⟩ ha
  have hM : oneGeneration.representationMatrix (X, W, V) = 0 := by
    rw [← val_toLieHom, ha]
    rfl
  rw [oneGeneration, representationMatrix_directSum_eq_zero_iff] at hM
  have hL := injective_toLieHom_tensorProduct_defining (n := 4) (m := 2) (by norm_num)
    (by norm_num) (a₁ := (X, W)) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.1))
  have hR := injective_toLieHom_tensorProduct
    (injective_toLieHom_conjugate (R := defining 4) fun _ _ h => h) (R' := defining 2)
    (fun _ _ h => h) (by norm_num) (by norm_num) (a₁ := (X, V)) (a₂ := 0)
    (Subtype.ext (by rw [val_toLieHom, map_zero]; exact hM.2))
  rw [Prod.mk_eq_zero] at hL hR
  rw [hL.1, hL.2, hR.2]
  rfl

end PatiSalam
