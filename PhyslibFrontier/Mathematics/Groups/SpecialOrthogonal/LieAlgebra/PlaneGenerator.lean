/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialOrthogonal.LieAlgebra.Basic
/-!

# The rotations of `so(n)` in the coordinate planes

## i. Overview

The generator of the rotations in the plane of the axes `a` and `b` is the matrix with entry `i`
at `(a, b)` and `-i` at `(b, a)`, in the hermitian presentation of `SOLieAlgebra`.

## ii. Key results

- `SOLieAlgebra.planeGenerator` : the generator of the rotations in a coordinate plane.

## iii. Table of contents

- A. Rotations in the coordinate planes

## iv. References

* Wikipedia contributors, Orthogonal group, section Lie algebra (the Lie algebra of the rotation
  group consists of the antisymmetric matrices).
  <https://en.wikipedia.org/wiki/Orthogonal_group#Lie_algebra>. [ref: wikipedia_orthogonal_group]

-/

@[expose] public section

open Matrix Complex

namespace SOLieAlgebra

variable {n : ℕ}

/-!

## A. Rotations in the coordinate planes

-/

/-- The generator of the rotations in the plane of the axes `a` and `b`. -/
noncomputable def planeGenerator (a b : Fin n) : SOLieAlgebra n :=
  ⟨SULieAlgebra.ofMatrix (I • (single a b 1 - single b a 1))
    (by
      rw [star_smul, star_sub, star_eq_conjTranspose, star_eq_conjTranspose,
        conjTranspose_single, conjTranspose_single, star_one, star_def, conj_I, neg_smul,
        ← smul_neg, neg_sub])
    (by
      rcases eq_or_ne a b with rfl | h
      · simp
      · simp [trace_single_eq_of_ne _ _ _ h, trace_single_eq_of_ne _ _ _ h.symm]),
    (mem_lieSubalgebra_iff _).mpr (by
      rw [SULieAlgebra.val_ofMatrix, transpose_smul, transpose_sub, transpose_single,
        transpose_single, ← smul_neg, neg_sub])⟩

/-- The matrix of the rotation generator of the plane `(a, b)` has `i` at `(a, b)` and `-i` at
  `(b, a)`. -/
@[simp]
lemma val_planeGenerator (a b : Fin n) :
    (planeGenerator a b).1.1 = I • (single a b 1 - single b a 1) := rfl

/-- There is no rotation in the plane of an axis with itself. -/
@[simp]
lemma planeGenerator_self (a : Fin n) : planeGenerator a a = 0 :=
  Subtype.ext (Subtype.ext (by simp))

end SOLieAlgebra
