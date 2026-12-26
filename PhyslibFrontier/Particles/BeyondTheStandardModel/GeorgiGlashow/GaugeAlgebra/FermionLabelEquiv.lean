/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.OneGenerationWithRightHandedNeutrino
/-!

# The Georgi–Glashow fermions by their labels

## i. Overview

`GeorgiGlashow.oneGenerationWithRightHandedNeutrino` numbers the `16` fermions of one generation
with a right-handed neutrino from `0` to `15`. Each of them also has a label that says how it
transforms under `su(5)`. A fermion of the `5̄` carries an index of the `5`. A fermion of the `10`
carries a pair `i < j` of indices of the `5`, its state being `e_i ∧ e_j`. The right-handed neutrino
is the singlet.

Written with these labels, the representation matrix has a simple form. Between two fermions of
the `5̄` a generator `a` acts by `-a_ji`. Between two fermions of the `10` it acts as in the
antisymmetric square of the `5`. No generator mixes two different multiplets.

## ii. Key results

- `GeorgiGlashow.fermionLabelEquiv` : the numbering of the fermions by their labels.

## iii. Table of contents

- A. The labels of the fermions
- B. The representation matrix in the labels

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)` of the model),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (the fermions of
  one generation in the `5̄` and the `10 = Λ²(5)`, and how `su(5)` acts on them),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

namespace GeorgiGlashow

open FermionRepresentation

/-!

## A. The labels of the fermions

-/

/-- The numbering of the `16` fermions by their labels: an index of the `5̄`, a pair `i < j` of
  indices of the `5` for the `10`, or the singlet. -/
noncomputable def fermionLabelEquiv :
    (Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}) ⊕ Fin 1 ≃ Fin (5 + Nat.choose 5 2 + 1) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (antisymmetricSquareLabelEquiv 5)).trans
    finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

/-!

## B. The representation matrix in the labels

-/

/-- Between two fermions of the `5̄` with indices `i` and `j`, a generator `a` acts by `-a_ji`. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inl_inl_inl_inl
    (a : GaugeAlgebra) (i j : Fin 5) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv (.inl (.inl i)))
      (fermionLabelEquiv (.inl (.inl j))) = -a.1 j i := by
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    representationMatrix_oneGeneration, representationMatrix_conjugate,
    defining_representationMatrix]

/-- Between two fermions of the `10` with pairs of indices `s` and `t`, a generator acts as in the
  antisymmetric square of the `5`. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inl_inr_inl_inr
    (a : GaugeAlgebra) (s t : {p : Fin 5 × Fin 5 // p.1 < p.2}) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv (.inl (.inr s)))
      (fermionLabelEquiv (.inl (.inr t))) =
      (defining 5).antisymmetricSquare.representationMatrix a (antisymmetricSquareLabelEquiv 5 s)
        (antisymmetricSquareLabelEquiv 5 t) := by
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    representationMatrix_oneGeneration]

/-- In the `10`, a generator `a` acts between the pairs `(i, j)` and `(k, l)` of indices of the `5`
  by `a_ik 1_jl + 1_ik a_jl - (a_il 1_jk + 1_il a_jk)`, where `1` is the identity matrix. -/
lemma representationMatrix_fermionLabelEquiv_inl_inr_mk_inl_inr_mk
    (a : GaugeAlgebra) {i j k l : Fin 5} (h : i < j) (h' : k < l) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a
        (fermionLabelEquiv (.inl (.inr ⟨(i, j), h⟩)))
        (fermionLabelEquiv (.inl (.inr ⟨(k, l), h'⟩))) =
      a.1 i k * (1 : Matrix (Fin 5) (Fin 5) ℂ) j l + (1 : Matrix (Fin 5) (Fin 5) ℂ) i k * a.1 j l -
        (a.1 i l * (1 : Matrix (Fin 5) (Fin 5) ℂ) j k +
          (1 : Matrix (Fin 5) (Fin 5) ℂ) i l * a.1 j k) := by
  rw [representationMatrix_fermionLabelEquiv_inl_inr_inl_inr,
    representationMatrix_antisymmetricSquare_apply, defining_representationMatrix]

/-- No generator takes a fermion of the `10` to one of the `5̄`. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inl_inl_inl_inr
    (a : GaugeAlgebra) (i : Fin 5) (t : {p : Fin 5 × Fin 5 // p.1 < p.2}) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv (.inl (.inl i)))
      (fermionLabelEquiv (.inl (.inr t))) = 0 := by
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    representationMatrix_oneGeneration]

/-- No generator takes a fermion of the `5̄` to one of the `10`. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inl_inr_inl_inl
    (a : GaugeAlgebra) (s : {p : Fin 5 × Fin 5 // p.1 < p.2}) (j : Fin 5) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv (.inl (.inr s)))
      (fermionLabelEquiv (.inl (.inl j))) = 0 := by
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    representationMatrix_oneGeneration]

/-- No generator takes a fermion to the right-handed neutrino, the singlet. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inr_left
    (a : GaugeAlgebra) (p : Fin 1) (q : (Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}) ⊕ Fin 1) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv (.inr p))
      (fermionLabelEquiv q) = 0 := by
  rcases q with q | q <;>
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

/-- No generator takes the right-handed neutrino, the singlet, to another fermion. -/
@[simp]
lemma representationMatrix_fermionLabelEquiv_inr_right
    (a : GaugeAlgebra) (p : (Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}) ⊕ Fin 1) (q : Fin 1) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv p)
      (fermionLabelEquiv (.inr q)) = 0 := by
  rcases p with p | p <;>
  simp [fermionLabelEquiv, representationMatrix_oneGenerationWithRightHandedNeutrino,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]

/-- A diagonal generator of `su(5)`, with charges `t` on the indices of the `5`, multiplies the
  fermion of the `5̄` with index `i` by `-t i`, the fermion of the `10` with pair `(i, j)` by
  `t i + t j`, and the singlet by zero. -/
lemma representationMatrix_fermionLabelEquiv_of_eq_diagonal (a : GaugeAlgebra)
    {t : Fin 5 → ℂ} (ha : a.1 = Matrix.diagonal t)
    (p q : (Fin 5 ⊕ {p : Fin 5 × Fin 5 // p.1 < p.2}) ⊕ Fin 1) :
    oneGenerationWithRightHandedNeutrino.representationMatrix a (fermionLabelEquiv p)
      (fermionLabelEquiv q) = if p = q then
        Sum.elim (Sum.elim (fun i => -t i) (fun s => t s.1.1 + t s.1.2)) 0 p else 0 := by
  rcases p with (i | ⟨⟨i, j⟩, h⟩) | p <;> rcases q with (k | ⟨⟨k, l⟩, h'⟩) | q
  case inl.inr.inl.inr =>
    have hne : ¬ (i = l ∧ j = k) := fun e => lt_asymm h (e.1 ▸ e.2 ▸ h')
    rw [representationMatrix_fermionLabelEquiv_inl_inr_mk_inl_inr_mk, ha]
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
      Subtype.mk.injEq, Prod.mk.injEq, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp_all
  case inl.inl.inl.inl => obtain rfl | hik := eq_or_ne i k <;> simp [*, Ne.symm]
  all_goals simp

end GeorgiGlashow
