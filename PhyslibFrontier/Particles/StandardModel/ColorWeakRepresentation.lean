/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.TensorProduct
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# The color and weak action on one generation of fermions

## i. Overview

One generation of Standard Model fermions is made of `15` left-handed Weyl fermions, with each
right-handed fermion replaced by its left-handed charge conjugate. Under the color and weak
factors `su(3) ⊕ su(2)` they form five multiplets, numbered in this order:

- the quark doublet `Q` in the `(3, 2)`, six fermions;
- the up antiquark `u^c` in the `(3̄, 1)`, three fermions;
- the down antiquark `d^c` in the `(3̄, 1)`, three fermions;
- the lepton doublet `L` in the `(1, 2)`, two fermions;
- the positron `e^c` in the `(1, 1)`, one fermion.

Hypercharge, which also tells `u^c` from `d^c`, is added in `StandardModel.oneGeneration`.

## ii. Key results

- `StandardModel.colorWeakRepresentation` : `su(3) ⊕ su(2)` acting on one generation.
- `StandardModel.representationMatrix_colorWeakRepresentation_castAdd_castAdd` : the quark
  doublet transforms in the `(3, 2)`.
- `StandardModel.representationMatrix_colorWeakRepresentation_last_last` : the positron is a
  color and weak singlet.

## iii. Table of contents

- A. The color and weak action

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (the
  representations of the fermions of one generation),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel

open FermionRepresentation

/-!

## A. The color and weak action

-/

/-- The color and weak factors `su(3) ⊕ su(2)` acting on one generation of Standard Model fermions,
  `(3, 2) ⊕ (3̄, 1) ⊕ (3̄, 1) ⊕ (1, 2) ⊕ (1, 1)`: the quark doublet, the up and down antiquarks, the
  lepton doublet and the positron. This is the Standard Model action on one generation without
  hypercharge. It is kept separate so that `StandardModel.oneGeneration` can add the hypercharge
  action to it. The up and down antiquarks transform in the same way here; only hypercharge tells
  them apart. -/
noncomputable def colorWeakRepresentation :
    FermionRepresentation (SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) 15 :=
  ((defining 3).tensorProduct (defining 2)).directSum
    (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
      (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
        (((trivial _ 1).tensorProduct (defining 2)).directSum (trivial _ 1))))

/-- A color and weak generator acts on one generation as on the direct sum of its five multiplets,
  the quark doublet, the up and down antiquarks, the lepton doublet and the positron. -/
lemma representationMatrix_colorWeakRepresentation_eq_directSum
    (x : SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) :
    colorWeakRepresentation.representationMatrix x =
      (((defining 3).tensorProduct (defining 2)).directSum
        (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
          (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
            (((trivial _ 1).tensorProduct (defining 2)).directSum
              (trivial _ 1))))).representationMatrix x := rfl

/-- The quark doublet `Q`, the first six fermions, transforms in the `(3, 2)` of
  `su(3) ⊕ su(2)`. Between two of its fermions, a color and weak generator acts by the entry of
  its matrix in the `(3, 2)`. -/
lemma representationMatrix_colorWeakRepresentation_castAdd_castAdd
    (x : SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) (i j : Fin (3 * 2)) :
    colorWeakRepresentation.representationMatrix x (Fin.castAdd 9 i) (Fin.castAdd 9 j) =
      ((defining 3).tensorProduct (defining 2)).representationMatrix x i j := by
  rw [colorWeakRepresentation]
  exact representationMatrix_directSum_castAdd_castAdd _ _ _ _ _

/-- The positron `e^c`, the last fermion, is a color and weak singlet: every color and weak
  generator acts on it by zero. -/
lemma representationMatrix_colorWeakRepresentation_last_last
    (x : SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) :
    colorWeakRepresentation.representationMatrix x (Fin.last 14) (Fin.last 14) = 0 := by
  have h : Fin.last 14 = Fin.natAdd (3 * 2) (Fin.natAdd (3 * 1) (Fin.natAdd (3 * 1)
      (Fin.natAdd (1 * 2) (0 : Fin 1)))) := rfl
  rw [h, colorWeakRepresentation]
  simp only [representationMatrix_directSum_natAdd_natAdd, representationMatrix_trivial,
    Matrix.zero_apply]

end StandardModel
