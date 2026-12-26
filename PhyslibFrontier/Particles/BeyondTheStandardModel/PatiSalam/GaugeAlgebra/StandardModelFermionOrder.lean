/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.InclStandardModel
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.GenerationsWithRightHandedNeutrinos
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.MultipletIndex
public import PhyslibFrontier.QFT.FermionRepresentation.Reindex
/-!

# The Standard Model numbering of the Pati–Salam fermions

## i. Overview

The Pati–Salam model and the Standard Model number the `16` fermions of one generation with a
right-handed neutrino differently.

- `PatiSalam.oneGeneration` lists the `(4, 2, 1)` and then the `(4̄, 1, 2)`. These are the quark
  doublet `Q` and the lepton doublet `L`, then `u^c` and `d^c` color by color, then `ν^c` and
  `e^c`.
- `StandardModel.generationsWithRightHandedNeutrinos 1` lists `Q`, `u^c`, `d^c`, `L`, `e^c` and
  `ν^c`.

Once the fermions are renumbered, each Standard Model generator acts on them by the same matrix
in the two models. This is shown in two steps.

- Each fermion has the same hypercharge in the two models, `Y = T_3R + (B - L) / 2`. So the
  hypercharge generator acts in the same way.
- The color and weak generators act in the same way on each of the six multiplets, and no
  generator mixes two multiplets, in either model.

## ii. Key results

- `PatiSalam.standardModelFermionOrder` : the Standard Model numbering of the fermions of the
  Pati–Salam model.
- `PatiSalam.standardModelFermionOrder_symm_quarkDoubletIndex` : the place of the quark doublet in
  the Pati–Salam numbering. A similar lemma gives the place of each of the other multiplets.
- `PatiSalam.hypercharge_standardModelFermionOrder_symm` : each fermion has the same hypercharge
  in the two models.
- `PatiSalam.reindex_oneGeneration_comp_inclStandardModel` : restricted to the Standard Model
  gauge algebra, the Pati–Salam action on one generation is the Standard Model action.

## iii. Table of contents

- A. The numbering of the fermions
- B. The hypercharges in the two numberings
- C. The restriction to the Standard Model gauge algebra

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (how the
  Standard Model fermions fit in the representation of the Pati–Salam model),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation
open StandardModel (quarkDoubletIndex upAntiquarkIndex downAntiquarkIndex leptonDoubletIndex
  positronIndex rightHandedNeutrinoIndex exists_eq_index)

/-!

## A. The numbering of the fermions

In the Pati–Salam numbering a fermion is labelled by one of four colors and an index of its weak
or right-handed doublet. The lepton is the fourth color, `Fin.natAdd 3 0`.

-/

/-- The place in the Standard Model numbering of each of the `16` fermions of one generation of
  the Pati–Salam model. The quark doublet keeps the places `0` to `5`. The lepton doublet
  moves to `12` and `13`. The antiquarks `u^c` move to `6`, `7`, `8` and the `d^c` to `9`, `10`,
  `11`. The right-handed neutrino `ν^c` moves to `15` and the positron `e^c` to `14`. -/
def standardModelFermionOrder : Equiv.Perm (Fin 16) where
  toFun := ![0, 1, 2, 3, 4, 5, 12, 13, 6, 9, 7, 10, 8, 11, 15, 14]
  invFun := ![0, 1, 2, 3, 4, 5, 8, 10, 12, 9, 11, 13, 6, 7, 15, 14]
  left_inv := by decide
  right_inv := by decide

/-- The fermion of the quark doublet `Q` with color `c` and weak index `k` is the state `k` of the
  left-handed doublet of that color. -/
lemma standardModelFermionOrder_symm_quarkDoubletIndex (c : Fin 3) (k : Fin 2) :
    standardModelFermionOrder.symm (quarkDoubletIndex c k) =
      Fin.castAdd (4 * 2) (finProdFinEquiv (Fin.castAdd 1 c, k)) := by
  revert c k
  decide

/-- The up antiquark `u^c` with color `c` is the first state of the right-handed doublet of that
  color. -/
lemma standardModelFermionOrder_symm_upAntiquarkIndex (c : Fin 3) :
    standardModelFermionOrder.symm (upAntiquarkIndex c) =
      Fin.natAdd (4 * 2) (finProdFinEquiv (Fin.castAdd 1 c, (0 : Fin 2))) := by
  revert c
  decide

/-- The down antiquark `d^c` with color `c` is the second state of the right-handed doublet of that
  color. -/
lemma standardModelFermionOrder_symm_downAntiquarkIndex (c : Fin 3) :
    standardModelFermionOrder.symm (downAntiquarkIndex c) =
      Fin.natAdd (4 * 2) (finProdFinEquiv (Fin.castAdd 1 c, (1 : Fin 2))) := by
  revert c
  decide

/-- The fermion of the lepton doublet `L` with weak index `k` is the state `k` of the left-handed
  doublet of the fourth color. -/
lemma standardModelFermionOrder_symm_leptonDoubletIndex (k : Fin 2) :
    standardModelFermionOrder.symm (leptonDoubletIndex k) =
      Fin.castAdd (4 * 2) (finProdFinEquiv (Fin.natAdd 3 (0 : Fin 1), k)) := by
  revert k
  decide

/-- The positron `e^c` is the second state of the right-handed doublet of the fourth color. -/
lemma standardModelFermionOrder_symm_positronIndex :
    standardModelFermionOrder.symm positronIndex =
      Fin.natAdd (4 * 2) (finProdFinEquiv (Fin.natAdd 3 (0 : Fin 1), (1 : Fin 2))) := by
  decide

/-- The right-handed neutrino `ν^c` is the first state of the right-handed doublet of the fourth
  color. -/
lemma standardModelFermionOrder_symm_rightHandedNeutrinoIndex :
    standardModelFermionOrder.symm rightHandedNeutrinoIndex =
      Fin.natAdd (4 * 2) (finProdFinEquiv (Fin.natAdd 3 (0 : Fin 1), (0 : Fin 2))) := by
  decide

/-!

## B. The hypercharges in the two numberings

The hypercharge `Y = T_3R + (B - L) / 2` of the Pati–Salam model is computed multiplet by
multiplet. `Q` has `1/6`, `u^c` has `-1/2 - 1/6 = -2/3`, `d^c` has `1/2 - 1/6 = 1/3`, `L` has
`-1/2`, `e^c` has `1/2 + 1/2 = 1` and `ν^c` has `-1/2 + 1/2 = 0`. These are the hypercharges of the
Standard Model.

-/

/-- Each fermion has the same hypercharge in the Pati–Salam model, `Y = T_3R + (B - L) / 2`, as in
  the Standard Model. -/
lemma hypercharge_standardModelFermionOrder_symm (i : Fin 16) :
    hypercharge (standardModelFermionOrder.symm i) =
      Fin.append StandardModel.hypercharge (fun _ : Fin 1 => 0) i := by
  rcases exists_eq_index i with ⟨c, k, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
  all_goals
    simp only [standardModelFermionOrder_symm_quarkDoubletIndex,
      standardModelFermionOrder_symm_upAntiquarkIndex,
      standardModelFermionOrder_symm_downAntiquarkIndex,
      standardModelFermionOrder_symm_leptonDoubletIndex,
      standardModelFermionOrder_symm_positronIndex,
      standardModelFermionOrder_symm_rightHandedNeutrinoIndex, hypercharge_castAdd,
      hypercharge_natAdd, halfBaryonMinusLepton_castAdd, halfBaryonMinusLepton_natAdd,
      thirdRightIsospin_zero, thirdRightIsospin_one,
      StandardModel.append_hypercharge_quarkDoubletIndex,
      StandardModel.append_hypercharge_upAntiquarkIndex,
      StandardModel.append_hypercharge_downAntiquarkIndex,
      StandardModel.append_hypercharge_leptonDoubletIndex,
      StandardModel.append_hypercharge_positronIndex,
      StandardModel.append_hypercharge_rightHandedNeutrinoIndex]
  all_goals norm_num

/-!

## C. The restriction to the Standard Model gauge algebra

A Standard Model generator is the sum of a color and weak generator and a hypercharge generator.
Each acts by the same matrix in the two models. The color and weak generators act in the same way
on each of the six multiplets, and no generator mixes two multiplets, in either model.

-/

/-- The hypercharge generator of the Standard Model acts by the same matrix on the fermions of the
  Pati–Salam model, in the Standard Model numbering, and on those of the Standard Model. -/
lemma representationMatrix_reindex_oneGeneration_inclStandardModel_hypercharge
    (y : U1LieAlgebra) :
    (oneGeneration.reindex standardModelFermionOrder).representationMatrix
        (GaugeAlgebra.inclStandardModel (0, 0, y)) =
      (StandardModel.generationsWithRightHandedNeutrinos 1).representationMatrix (0, 0, y) := by
  refine Matrix.ext fun i j => ?_
  rw [representationMatrix_reindex_apply,
    representationMatrix_oneGeneration_inclStandardModel_eq_smul_diagonal_hypercharge,
    StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one_eq_smul_diagonal,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
    hypercharge_standardModelFermionOrder_symm]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The color and weak generators of the Standard Model act by the same matrix on the fermions of
  the Pati–Salam model, in the Standard Model numbering, and on those of the Standard Model. -/
lemma representationMatrix_reindex_oneGeneration_inclStandardModel_mk_mk_zero
    (X : SULieAlgebra 3 ℂ) (W : SULieAlgebra 2 ℂ) :
    (oneGeneration.reindex standardModelFermionOrder).representationMatrix
        (GaugeAlgebra.inclStandardModel (X, W, 0)) =
      (StandardModel.generationsWithRightHandedNeutrinos 1).representationMatrix (X, W, 0) := by
  rw [StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one]
  refine Matrix.ext fun i j => ?_
  rcases exists_eq_index i with ⟨c, k, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl <;>
  rcases exists_eq_index j with ⟨d, l, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨l, rfl⟩ | rfl | rfl <;>
  simp only [representationMatrix_reindex_apply,
    standardModelFermionOrder_symm_quarkDoubletIndex,
    standardModelFermionOrder_symm_upAntiquarkIndex,
    standardModelFermionOrder_symm_downAntiquarkIndex,
    standardModelFermionOrder_symm_leptonDoubletIndex,
    standardModelFermionOrder_symm_positronIndex,
    standardModelFermionOrder_symm_rightHandedNeutrinoIndex,
    representationMatrix_oneGeneration_inclStandardModel_castAdd_castAdd,
    representationMatrix_oneGeneration_inclStandardModel_natAdd_natAdd,
    representationMatrix_oneGeneration_castAdd_natAdd,
    representationMatrix_oneGeneration_natAdd_castAdd, conjugate_directSum, conjugate_trivial,
    representationMatrix_directSum_tensorProduct_castAdd_castAdd,
    representationMatrix_directSum_tensorProduct_natAdd_natAdd,
    representationMatrix_directSum_tensorProduct_castAdd_natAdd,
    representationMatrix_directSum_tensorProduct_natAdd_castAdd,
    representationMatrix_tensorProduct_trivial_apply,
    StandardModel.representationMatrix_oneGeneration_eq_colorWeakRepresentation,
    StandardModel.representationMatrix_colorWeakRepresentation_eq_directSum,
    representationMatrix_directSum_castAdd_castAdd, representationMatrix_directSum_natAdd_natAdd,
    representationMatrix_directSum_castAdd_natAdd, representationMatrix_directSum_natAdd_castAdd,
    representationMatrix_trivial, Matrix.zero_apply, zero_ne_one, one_ne_zero, ite_true, ite_false,
    ite_self]

/-- Restricted to the Standard Model gauge algebra, the Pati–Salam action on one generation is
  the Standard Model action on one generation with a right-handed neutrino, once the fermions are
  put in the Standard Model numbering. -/
lemma reindex_oneGeneration_comp_inclStandardModel :
    (oneGeneration.reindex standardModelFermionOrder).comp GaugeAlgebra.inclStandardModel =
      StandardModel.generationsWithRightHandedNeutrinos 1 := by
  refine FermionRepresentation.ext fun ⟨X, W, y⟩ => ?_
  have h : ((X, W, y) : StandardModel.GaugeAlgebra) = (X, W, 0) + (0, 0, y) := by simp
  rw [representationMatrix_comp, h, map_add, representationMatrix_add, representationMatrix_add,
    representationMatrix_reindex_oneGeneration_inclStandardModel_mk_mk_zero,
    representationMatrix_reindex_oneGeneration_inclStandardModel_hypercharge]

end PatiSalam
