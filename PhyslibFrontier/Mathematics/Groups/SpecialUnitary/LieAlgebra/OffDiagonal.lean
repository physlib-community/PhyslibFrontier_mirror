/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# Block off-diagonal generators of `su(m + n)`

## i. Overview

In a unified gauge theory the indices of `su(m + n)` often split into `m` of one kind and `n` of
another. In the Georgi–Glashow `su(5)` these are three colors and two weak indices. In the
Pati–Salam `su(4)` they are three quark colors and the lepton color.

The generators that turn one kind of index into the other are block off-diagonal. Such a hermitian
matrix is fixed by its upper right block `B`, which can be any complex `m × n` matrix. The lower
left block is the conjugate transpose of `B`, and the two diagonal blocks are zero.

A block diagonal generator, with blocks `P` and `Q`, acts on a block off-diagonal one. The bracket
is again block off-diagonal, with block `i (P B - B Q)`.

## ii. Key results

- `SULieAlgebra.offDiagonal` : the block off-diagonal generator with a given upper right block.
- `SULieAlgebra.lie_offDiagonal` : the bracket of a block diagonal generator with a block
  off-diagonal one.

## iii. Table of contents

- A. Block off-diagonal generators
- B. The bracket with a block diagonal generator

## iv. References

* Wikipedia contributors, Special unitary group, section Lie algebra (the generators of `su(n)` as
  traceless hermitian matrices). <https://en.wikipedia.org/wiki/Special_unitary_group#Lie_algebra>.
  [ref: wikipedia_special_unitary_group]

-/

@[expose] public section

open Matrix

namespace SULieAlgebra

variable {m n : ℕ}

/-!

## A. Block off-diagonal generators

-/

/-- The generator of `su(m + n)` whose upper right block is `B`. Its lower left block is the
  conjugate transpose of `B`, and its two diagonal blocks are zero. -/
noncomputable def offDiagonal : Matrix (Fin m) (Fin n) ℂ →ₗ[ℝ] SULieAlgebra (m + n) ℂ where
  toFun B := ofMatrix (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 B Bᴴ 0))
    (by rw [star_eq_conjTranspose, conjTranspose_reindex, fromBlocks_conjTranspose]; simp)
    ((finSumFinEquiv.symm.sum_comp fun i => fromBlocks 0 B Bᴴ 0 i i).trans (by simp))
  map_add' B C := Subtype.ext <| congrArg (reindex finSumFinEquiv finSumFinEquiv)
    (by simp [fromBlocks_add] : fromBlocks 0 (B + C) (B + C)ᴴ 0 =
      fromBlocks 0 B Bᴴ 0 + fromBlocks 0 C Cᴴ 0)
  map_smul' r B := Subtype.ext <| congrArg (reindex finSumFinEquiv finSumFinEquiv)
    (by simp [fromBlocks_smul] : fromBlocks 0 (r • B) (r • B)ᴴ 0 = r • fromBlocks 0 B Bᴴ 0)

/-- The upper left block of a block off-diagonal generator is zero. -/
@[simp]
lemma val_offDiagonal_castAdd_castAdd (B : Matrix (Fin m) (Fin n) ℂ) (c d : Fin m) :
    (offDiagonal B).1 (Fin.castAdd n c) (Fin.castAdd n d) = 0 :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_castAdd c)
    (finSumFinEquiv_symm_apply_castAdd d)

/-- The upper right block of a block off-diagonal generator is the given one. -/
@[simp]
lemma val_offDiagonal_castAdd_natAdd (B : Matrix (Fin m) (Fin n) ℂ) (c : Fin m) (k : Fin n) :
    (offDiagonal B).1 (Fin.castAdd n c) (Fin.natAdd m k) = B c k :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_castAdd c)
    (finSumFinEquiv_symm_apply_natAdd k)

/-- The lower right block of a block off-diagonal generator is zero. -/
@[simp]
lemma val_offDiagonal_natAdd_natAdd (B : Matrix (Fin m) (Fin n) ℂ) (k l : Fin n) :
    (offDiagonal B).1 (Fin.natAdd m k) (Fin.natAdd m l) = 0 :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_natAdd k)
    (finSumFinEquiv_symm_apply_natAdd l)

/-!

## B. The bracket with a block diagonal generator

-/

/-- The bracket of a block diagonal generator `X` with the block off-diagonal generator of block `B`
  is block off-diagonal. Its upper right block is `i` times the difference of the upper left block
  of `X` times `B` and `B` times the lower right block of `X`. -/
lemma lie_offDiagonal {X : SULieAlgebra (m + n) ℂ}
    (hX : ∀ (c : Fin m) (k : Fin n), X.1 (Fin.castAdd n c) (Fin.natAdd m k) = 0)
    (B : Matrix (Fin m) (Fin n) ℂ) : ⁅X, offDiagonal B⁆ =
      offDiagonal (Complex.I • (X.1.submatrix (Fin.castAdd n) (Fin.castAdd n) * B -
        B * X.1.submatrix (Fin.natAdd m) (Fin.natAdd m))) := by
  refine ext_castAdd_natAdd (fun c d => ?_) (fun k l => ?_) (fun c k => ?_) <;>
  simp [Matrix.mul_apply, Fin.sum_univ_add, val_natAdd_castAdd, hX]

end SULieAlgebra
