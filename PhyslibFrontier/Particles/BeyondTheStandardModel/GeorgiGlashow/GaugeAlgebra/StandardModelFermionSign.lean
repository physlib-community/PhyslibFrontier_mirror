/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.StandardModelFermionLabel
/-!

# The signs of the Georgi–Glashow fermions in the Standard Model basis

## i. Overview

Renumbering the Georgi–Glashow fermions in the Standard Model order is not quite enough to match
the Standard Model basis. The pairs of two colors are a `3̄` only up to a sign. The states
`e_1 ∧ e_2`, `-e_0 ∧ e_2` and `e_0 ∧ e_1` transform as the three colors of the `3̄`. Likewise the
`2̄` of `su(2)` is a `2` only up to the sign of one of its states. So two of the fermions are also
multiplied by `-1`, the second color of `u^c` and the second state of `L`.

Multiplying fermions by signs is a unitary change of fermion basis, by a diagonal matrix.

## ii. Key results

- `GeorgiGlashow.standardModelFermionSign` : the sign of each fermion in the Standard Model basis.
- `GeorgiGlashow.diagonal_standardModelFermionSign_mem_unitaryGroup` : multiplying the fermions by
  their signs is a unitary change of basis.
- `GeorgiGlashow.standardModelFermionSign_quarkDoubletIndex` : the quark doublet has sign `1`.
  Similar lemmas give the signs of `u^c`, `d^c`, `L` and `e^c`.
- `GeorgiGlashow.standardModelFermionLabel_standardModelFermionSign_cases` : the label and the
  sign of each fermion, multiplet by multiplet.

## iii. Table of contents

- A. The signs of the fermions
- B. The label and the sign of each multiplet

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (how the
  Standard Model fermions fit in the `5̄` and the `10`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

namespace GeorgiGlashow

/-!

## A. The signs of the fermions

-/

/-- The sign of each of the `16` Standard Model fermions, which is `-1` for the second color of
  `u^c` and the second state of `L`, and `1` for the others. -/
def standardModelFermionSign : Fin 16 → ℤ := ![1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1]

/-- Multiplying each fermion by its sign is a unitary change of fermion basis. -/
lemma diagonal_standardModelFermionSign_mem_unitaryGroup :
    Matrix.diagonal (fun i => (standardModelFermionSign i : ℂ)) ∈
      Matrix.unitaryGroup (Fin 16) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => by fin_cases i <;> simp [standardModelFermionSign])

/-- The fermions of the quark doublet have sign `1`. -/
lemma standardModelFermionSign_quarkDoubletIndex (c : Fin 3) (k : Fin 2) :
    standardModelFermionSign (StandardModel.quarkDoubletIndex c k) = 1 := by
  revert c k
  decide

/-- The second color of `u^c` has sign `-1`, and the other two have sign `1`. -/
lemma standardModelFermionSign_upAntiquarkIndex (c : Fin 3) :
    standardModelFermionSign (StandardModel.upAntiquarkIndex c) = ![1, -1, 1] c := by
  revert c
  decide

/-- The fermions of `d^c` have sign `1`. -/
lemma standardModelFermionSign_downAntiquarkIndex (c : Fin 3) :
    standardModelFermionSign (StandardModel.downAntiquarkIndex c) = 1 := by
  revert c
  decide

/-- The first state of `L` has sign `1` and the second has sign `-1`. -/
lemma standardModelFermionSign_leptonDoubletIndex (k : Fin 2) :
    standardModelFermionSign (StandardModel.leptonDoubletIndex k) = ![1, -1] k := by
  revert k
  decide

/-- The positron `e^c` has sign `1`. -/
lemma standardModelFermionSign_positronIndex :
    standardModelFermionSign StandardModel.positronIndex = 1 := rfl

/-!

## B. The label and the sign of each multiplet

-/

set_option synthInstance.maxSize 256 in
/-- Each of the `16` Standard Model fermions falls in one of the multiplets `Q`, `u^c`, `d^c`, `L`,
  `e^c` and `ν^c`, with the Georgi–Glashow label and the sign given for that multiplet. -/
lemma standardModelFermionLabel_standardModelFermionSign_cases
    (i : Fin (3 * 2 + (3 * 1 + (3 * 1 + (1 * 2 + 1))) + 1)) :
    (∃ c : Fin 3, ∃ k : Fin 2,
      i = Fin.castAdd 1 (Fin.castAdd (3 * 1 + (3 * 1 + (1 * 2 + 1))) (finProdFinEquiv (c, k))) ∧
      standardModelFermionLabel i = .inl (.inr ⟨(Fin.castAdd 2 c, Fin.natAdd 3 k),
        by simp [Fin.lt_def]; omega⟩) ∧ standardModelFermionSign i = 1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.castAdd (3 * 1 + (1 * 2 + 1))
        (finProdFinEquiv ((0 : Fin 3), (0 : Fin 1))))) ∧
      standardModelFermionLabel i = .inl (.inr ⟨(Fin.castAdd 2 1, Fin.castAdd 2 2), by decide⟩) ∧
      standardModelFermionSign i = 1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.castAdd (3 * 1 + (1 * 2 + 1))
        (finProdFinEquiv ((1 : Fin 3), (0 : Fin 1))))) ∧
      standardModelFermionLabel i = .inl (.inr ⟨(Fin.castAdd 2 0, Fin.castAdd 2 2), by decide⟩) ∧
      standardModelFermionSign i = -1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.castAdd (3 * 1 + (1 * 2 + 1))
        (finProdFinEquiv ((2 : Fin 3), (0 : Fin 1))))) ∧
      standardModelFermionLabel i = .inl (.inr ⟨(Fin.castAdd 2 0, Fin.castAdd 2 1), by decide⟩) ∧
      standardModelFermionSign i = 1) ∨
    (∃ c : Fin 3,
      i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1)
        (Fin.castAdd (1 * 2 + 1) (finProdFinEquiv (c, (0 : Fin 1)))))) ∧
      standardModelFermionLabel i = .inl (.inl (Fin.castAdd 2 c)) ∧
      standardModelFermionSign i = 1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1)
        (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2))))))) ∧
      standardModelFermionLabel i = .inl (.inl (Fin.natAdd 3 (1 : Fin 2))) ∧
      standardModelFermionSign i = 1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1)
        (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), (1 : Fin 2))))))) ∧
      standardModelFermionLabel i = .inl (.inl (Fin.natAdd 3 (0 : Fin 2))) ∧
      standardModelFermionSign i = -1) ∨
    (i = Fin.castAdd 1 (Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1)
        (Fin.natAdd (1 * 2) (0 : Fin 1))))) ∧
      standardModelFermionLabel i =
        .inl (.inr ⟨(Fin.natAdd 3 (0 : Fin 2), Fin.natAdd 3 (1 : Fin 2)), by decide⟩) ∧
      standardModelFermionSign i = 1) ∨
    (i = Fin.natAdd (3 * 2 + (3 * 1 + (3 * 1 + (1 * 2 + 1)))) (0 : Fin 1) ∧
      standardModelFermionLabel i = .inr 0 ∧ standardModelFermionSign i = 1) := by
  revert i
  decide

end GeorgiGlashow
