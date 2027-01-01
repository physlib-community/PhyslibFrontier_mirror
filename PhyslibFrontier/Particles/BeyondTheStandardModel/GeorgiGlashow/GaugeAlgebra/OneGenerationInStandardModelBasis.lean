/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.InclStandardModel
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.StandardModelFermionLabel
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.StandardModelFermionSign
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.GenerationsWithRightHandedNeutrinos
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.HyperchargeConservation
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.MultipletIndex
public import PhyslibFrontier.QFT.FermionRepresentation.ActsTriviallyOn
public import PhyslibFrontier.QFT.FermionRepresentation.ChangeBasis
public import PhyslibFrontier.QFT.FermionRepresentation.Reindex
/-!

# The Georgi–Glashow fermions in the Standard Model basis

## i. Overview

The Georgi–Glashow model puts the `16` fermions of one generation with a right-handed neutrino in
the `5̄ ⊕ 10 ⊕ 1` of `su(5)`. To compare it with the Standard Model, we write its fermions in the
Standard Model basis. The fermions are first put in the Standard Model order `Q`, `u^c`, `d^c`,
`L`, `e^c`, `ν^c`. Then the second color of `u^c` and the second state of `L` are multiplied by
`-1`.

In this basis each Standard Model generator, embedded in `su(5)`, acts on the fermions by the same
matrix as in the Standard Model. For example, the hypercharge generator is
`diag(-1/3, -1/3, -1/3, 1/2, 1/2)` in the `5`.

- The `5̄` has hypercharge `1/3` for `d^c` and `-1/2` for `L`.
- The `10` has hypercharge `-1/3 + 1/2 = 1/6` for `Q`, `-1/3 - 1/3 = -2/3` for `u^c` and
  `1/2 + 1/2 = 1` for `e^c`.

## ii. Key results

- `GeorgiGlashow.oneGenerationInStandardModelBasis` : `su(5)` acting on one generation of fermions
  with a right-handed neutrino, in the Standard Model basis.
- `GeorgiGlashow.oneGenerationInStandardModelBasis_comp_inclStandardModel` : restricted to the
  Standard Model gauge algebra, it is the Standard Model action.
- `GeorgiGlashow.actsTriviallyOn_oneGenerationInStandardModelBasis` : `su(5)` does not act on the
  right-handed neutrino.

## iii. Table of contents

- A. The action in the Standard Model basis
- B. The Standard Model generators on each multiplet
- C. The restriction to the Standard Model gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)` of the model),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (how the
  Standard Model fermions fit in the `5̄` and the `10`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

namespace GeorgiGlashow

open FermionRepresentation
open StandardModel (quarkDoubletIndex upAntiquarkIndex downAntiquarkIndex leptonDoubletIndex
  positronIndex rightHandedNeutrinoIndex)

/-!

## A. The action in the Standard Model basis

-/

/-- The Georgi–Glashow gauge algebra `su(5)` acting on one generation of fermions with a
  right-handed neutrino, in the `5̄ ⊕ 10 ⊕ 1`, written in the Standard Model basis. The fermions
  are put in the Standard Model order and multiplied by their signs `standardModelFermionSign`. -/
noncomputable def oneGenerationInStandardModelBasis : FermionRepresentation GaugeAlgebra 16 :=
  (oneGenerationWithRightHandedNeutrino.reindex
    ((Equiv.ofBijective _ bijective_standardModelFermionLabel).trans
      fermionLabelEquiv).symm).changeBasis ⟨_, diagonal_standardModelFermionSign_mem_unitaryGroup⟩

/-- In the Standard Model basis, a generator acts between two fermions as between the fermions of
  the `5̄ ⊕ 10 ⊕ 1` with the same labels, up to the signs of the two fermions. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_apply (a : GaugeAlgebra)
    (i j : Fin 16) :
    oneGenerationInStandardModelBasis.representationMatrix a i j =
      standardModelFermionSign i * oneGenerationWithRightHandedNeutrino.representationMatrix a
        (fermionLabelEquiv (standardModelFermionLabel i))
        (fermionLabelEquiv (standardModelFermionLabel j)) * standardModelFermionSign j := by
  rw [oneGenerationInStandardModelBasis,
    representationMatrix_changeBasis_apply_of_eq_diagonal _ rfl,
    representationMatrix_reindex_apply]
  simp

/-- In the Standard Model basis, the Georgi–Glashow gauge algebra still acts on one generation
  without anomalies. -/
lemma isAnomalyFree_oneGenerationInStandardModelBasis :
    oneGenerationInStandardModelBasis.IsAnomalyFree :=
  (isAnomalyFree_changeBasis_iff _ _).mpr
    ((isAnomalyFree_reindex_iff _ _).mpr isAnomalyFree_oneGenerationWithRightHandedNeutrino)

/-- In the Standard Model basis, different generators of `su(5)` still act differently on one
  generation. -/
lemma injective_toLieHom_oneGenerationInStandardModelBasis :
    Function.Injective oneGenerationInStandardModelBasis.toLieHom :=
  injective_toLieHom_changeBasis _
    (injective_toLieHom_reindex _ injective_toLieHom_oneGenerationWithRightHandedNeutrino)

/-!

## B. The Standard Model generators on each multiplet

A Standard Model generator `a` has a color matrix `a.1`, a weak matrix `a.2.1` and a hypercharge
component `a.2.2`. Embedded in `su(5)`, it acts on each multiplet by its color and weak matrices
and by the hypercharge of the multiplet. The signs of the fermions turn the pairs of colors into
the `3̄` of `u^c`, and the `2̄` of `su(2)` into the `2` of `L`.

-/

/-- On the quark doublet `Q`, a Standard Model generator acts by its color matrix, its weak matrix
  and the hypercharge `1/6`. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_quarkDoubletIndex
    (a : StandardModel.GaugeAlgebra) (c d : Fin 3) (k l : Fin 2) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a)
        (quarkDoubletIndex c k) (quarkDoubletIndex d l) =
      (a.1.1 c d * if k = l then 1 else 0) + (if c = d then 1 else 0) * a.2.1.1 k l +
        U1LieAlgebra.toReal a.2.2 * if c = d ∧ k = l then 1 / 6 else 0 := by
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_quarkDoubletIndex, standardModelFermionLabel_quarkDoubletIndex,
    standardModelFermionSign_quarkDoubletIndex, standardModelFermionSign_quarkDoubletIndex,
    representationMatrix_fermionLabelEquiv_inl_inr_mk_inl_inr_mk]
  simp only [GaugeAlgebra.val_inclStandardModel_castAdd_castAdd,
    GaugeAlgebra.val_inclStandardModel_natAdd_natAdd,
    GaugeAlgebra.val_inclStandardModel_castAdd_natAdd,
    GaugeAlgebra.val_inclStandardModel_natAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj,
    Fin.natAdd_inj, ite_and]
  push_cast
  split_ifs <;> ring1

/-- On the up antiquarks `u^c`, a Standard Model generator acts in the `3̄`, by minus the
  transpose of its color matrix, and by the hypercharge `-2/3`. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_upAntiquarkIndex
    (a : StandardModel.GaugeAlgebra) (c d : Fin 3) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a)
        (upAntiquarkIndex c) (upAntiquarkIndex d) =
      -a.1.1 d c + U1LieAlgebra.toReal a.2.2 * if c = d then -2 / 3 else 0 := by
  have hX := a.1.val_zero_zero_add_val_one_one_add_val_two_two_eq_zero
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_upAntiquarkIndex, standardModelFermionLabel_upAntiquarkIndex,
    standardModelFermionSign_upAntiquarkIndex, standardModelFermionSign_upAntiquarkIndex]
  fin_cases c <;> fin_cases d <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    representationMatrix_fermionLabelEquiv_inl_inr_mk_inl_inr_mk,
    GaugeAlgebra.val_inclStandardModel_castAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  all_goals push_cast
  all_goals first | ring1 | linear_combination hX

/-- On the down antiquarks `d^c`, a Standard Model generator acts in the `3̄`, by minus the
  transpose of its color matrix, and by the hypercharge `1/3`. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_downAntiquarkIndex
    (a : StandardModel.GaugeAlgebra) (c d : Fin 3) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a)
        (downAntiquarkIndex c) (downAntiquarkIndex d) =
      -a.1.1 d c + U1LieAlgebra.toReal a.2.2 * if c = d then 1 / 3 else 0 := by
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_downAntiquarkIndex, standardModelFermionLabel_downAntiquarkIndex,
    standardModelFermionSign_downAntiquarkIndex, standardModelFermionSign_downAntiquarkIndex,
    representationMatrix_fermionLabelEquiv_inl_inl_inl_inl,
    GaugeAlgebra.val_inclStandardModel_castAdd_castAdd, Matrix.one_apply, Int.cast_one]
  simp only [eq_comm (a := d)]
  split_ifs <;> ring1

/-- On the lepton doublet `L`, a Standard Model generator acts by its weak matrix and by the
  hypercharge `-1/2`. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_leptonDoubletIndex
    (a : StandardModel.GaugeAlgebra) (k l : Fin 2) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a)
        (leptonDoubletIndex k) (leptonDoubletIndex l) =
      a.2.1.1 k l + U1LieAlgebra.toReal a.2.2 * if k = l then -1 / 2 else 0 := by
  have hW := a.2.1.val_zero_zero_add_val_one_one_eq_zero
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_leptonDoubletIndex, standardModelFermionLabel_leptonDoubletIndex,
    standardModelFermionSign_leptonDoubletIndex, standardModelFermionSign_leptonDoubletIndex,
    representationMatrix_fermionLabelEquiv_inl_inl_inl_inl,
    GaugeAlgebra.val_inclStandardModel_natAdd_natAdd]
  fin_cases k <;> fin_cases l <;>
  simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Fin.isValue, Fin.reduceSub, Fin.reduceEq,
    ite_true, Matrix.one_apply, ite_false]
  all_goals push_cast
  all_goals first | ring1 | linear_combination -hW

/-- On the positron `e^c`, a Standard Model generator acts by the hypercharge `1` only. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_positronIndex
    (a : StandardModel.GaugeAlgebra) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a)
        positronIndex positronIndex = U1LieAlgebra.toReal a.2.2 := by
  have hW := a.2.1.val_zero_zero_add_val_one_one_eq_zero
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_positronIndex, standardModelFermionSign_positronIndex,
    representationMatrix_fermionLabelEquiv_inl_inr_mk_inl_inr_mk]
  simp only [GaugeAlgebra.val_inclStandardModel_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  push_cast
  linear_combination hW

/-- No generator of `su(5)` acts on the right-handed neutrino `ν^c`. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_rightHandedNeutrinoIndex
    (a : GaugeAlgebra) :
    oneGenerationInStandardModelBasis.representationMatrix a rightHandedNeutrinoIndex
        rightHandedNeutrinoIndex = 0 := by
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_rightHandedNeutrinoIndex,
    representationMatrix_fermionLabelEquiv_inr_right, mul_zero, zero_mul]

/-- The Georgi–Glashow gauge algebra acts trivially on the right-handed neutrino in the Standard
  Model basis. -/
lemma actsTriviallyOn_oneGenerationInStandardModelBasis :
    oneGenerationInStandardModelBasis.ActsTriviallyOn {rightHandedNeutrinoIndex} := by
  intro a i hi j
  rw [Set.mem_singleton_iff] at hi
  subst hi
  rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
    standardModelFermionLabel_rightHandedNeutrinoIndex,
    representationMatrix_fermionLabelEquiv_inr_left, mul_zero, zero_mul]

/-- The hypercharge generator, embedded in `su(5)`, acts on each fermion by its hypercharge. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_hypercharge
    (y : U1LieAlgebra) :
    oneGenerationInStandardModelBasis.representationMatrix
        (GaugeAlgebra.inclStandardModel (0, 0, y)) =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i =>
        ((Fin.append StandardModel.hypercharge (fun _ : Fin 1 => 0) i : ℝ) : ℂ) := by
  refine Matrix.ext fun i j => ?_
  obtain rfl | hij := eq_or_ne i j
  · rw [Matrix.smul_apply, Matrix.diagonal_apply_eq]
    rcases StandardModel.exists_eq_index i with ⟨c, k, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨k, rfl⟩ | rfl |
      rfl <;>
    simp only [
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_quarkDoubletIndex,
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_upAntiquarkIndex,
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_downAntiquarkIndex,
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_leptonDoubletIndex,
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_positronIndex,
      representationMatrix_oneGenerationInStandardModelBasis_rightHandedNeutrinoIndex,
      StandardModel.append_hypercharge_quarkDoubletIndex,
      StandardModel.append_hypercharge_upAntiquarkIndex,
      StandardModel.append_hypercharge_downAntiquarkIndex,
      StandardModel.append_hypercharge_leptonDoubletIndex,
      StandardModel.append_hypercharge_positronIndex,
      StandardModel.append_hypercharge_rightHandedNeutrinoIndex] <;>
    simp
  · rw [representationMatrix_oneGenerationInStandardModelBasis_apply,
      representationMatrix_fermionLabelEquiv_of_eq_diagonal _
        ((GaugeAlgebra.val_inclStandardModel_hypercharge y).trans (Matrix.diagonal_smul _ _).symm),
      ite_eq_right (bijective_standardModelFermionLabel.injective.ne hij), mul_zero, zero_mul,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]

/-!

## C. The restriction to the Standard Model gauge algebra

The six multiplets have different hypercharges, so no Standard Model generator mixes them. It is
then enough to compare the two actions on each multiplet.

-/

/-- A Standard Model generator, embedded in `su(5)`, acts on the fermions of the Georgi–Glashow
  model in the Standard Model basis by the same matrix as in the Standard Model. -/
lemma representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel
    (a : StandardModel.GaugeAlgebra) :
    oneGenerationInStandardModelBasis.representationMatrix (GaugeAlgebra.inclStandardModel a) =
      (StandardModel.generationsWithRightHandedNeutrinos 1).representationMatrix a := by
  refine Matrix.ext fun i j => ?_
  have hl {n m : ℕ} (p q : Fin n) : (Fin.castAdd m p = Fin.castAdd m q) = (p = q) := by simp
  have hr {n m : ℕ} (p q : Fin m) : (Fin.natAdd n p = Fin.natAdd n q) = (p = q) := by simp
  rcases StandardModel.eq_index_pair_or_hypercharge_ne i j with ⟨c, k, d, l, rfl, rfl⟩ |
    ⟨c, d, rfl, rfl⟩ | ⟨c, d, rfl, rfl⟩ | ⟨k, l, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  case inr.inr.inr.inr.inr.inr =>
    have h5 := StandardModel.GaugeAlgebra.representationMatrix_apply_eq_zero_of_hypercharge_ne
      (oneGenerationInStandardModelBasis.comp GaugeAlgebra.inclStandardModel)
      representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_hypercharge a h
    have hSM := StandardModel.GaugeAlgebra.representationMatrix_apply_eq_zero_of_hypercharge_ne _
      StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one_eq_smul_diagonal
      a h
    exact h5.trans hSM.symm
  all_goals simp only [StandardModel.representationMatrix_generationsWithRightHandedNeutrinos_one,
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_quarkDoubletIndex,
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_upAntiquarkIndex,
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_downAntiquarkIndex,
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_leptonDoubletIndex,
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel_positronIndex,
    representationMatrix_oneGenerationInStandardModelBasis_rightHandedNeutrinoIndex,
    StandardModel.representationMatrix_oneGeneration,
    StandardModel.representationMatrix_colorWeakRepresentation_eq_directSum,
    StandardModel.hypercharge_eq_append, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Fin.append_left, Fin.append_right,
    representationMatrix_directSum_castAdd_castAdd, representationMatrix_directSum_natAdd_natAdd,
    representationMatrix_tensorProduct_apply, representationMatrix_conjugate,
    defining_representationMatrix, Matrix.neg_apply, Matrix.transpose_apply,
    representationMatrix_trivial, Matrix.zero_apply, Matrix.one_apply, hl, hr,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, true_and, ite_true, Complex.real_smul]
  all_goals simp

/-- Restricted to the Standard Model gauge algebra, the Georgi–Glashow action on one generation is
  the Standard Model action on one generation with a right-handed neutrino, once the fermions are
  written in the Standard Model basis. -/
lemma oneGenerationInStandardModelBasis_comp_inclStandardModel :
    oneGenerationInStandardModelBasis.comp GaugeAlgebra.inclStandardModel =
      StandardModel.generationsWithRightHandedNeutrinos 1 :=
  FermionRepresentation.ext
    representationMatrix_oneGenerationInStandardModelBasis_inclStandardModel

end GeorgiGlashow
