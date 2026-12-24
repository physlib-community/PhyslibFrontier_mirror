/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import PhyslibFrontier.Mathematics.Groups.U1LieAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# A `u(1)` gauge algebra acting by charges

## i. Overview

A `u(1)` gauge symmetry, such as hypercharge, gives each of `n` left-handed Weyl fermions a real
charge `q i`. The generator `y` of `u(1)` acts by the diagonal matrix with entries `y q i`. These
matrices must be traceless, so the charges sum to zero, as hypercharges do in each generation.

## ii. Key results

- `FermionRepresentation.ofCharges` : `u(1)` acting on the fermions with given charges.
- `FermionRepresentation.representationMatrix_ofCharges` : the generator `y` acts by the diagonal
  matrix of the charges, times `y`.

## iii. Table of contents

- A. Charges under a `u(1)` gauge algebra

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.3.2 (hypercharge and
  `U(1)`), https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS2. [ref: baez_guts_notes]

-/

@[expose] public section

namespace FermionRepresentation

variable {n : ℕ}

/-!

## A. Charges under a `u(1)` gauge algebra

-/

/-- The gauge algebra `u(1)` acting on `n` Weyl fermions, where the fermion `i` has the real
  charge `q i`. The charges must sum to zero, so that the generator acts by a traceless matrix. -/
noncomputable def ofCharges (q : Fin n → ℝ) (hq : ∑ i, q i = 0) :
    FermionRepresentation U1LieAlgebra n where
  toLieHom :=
    { toFun y := U1LieAlgebra.toReal y •
        SULieAlgebra.ofMatrix (Matrix.diagonal fun i => (q i : ℂ))
          (by
            rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
            congr 1
            funext i
            exact Complex.conj_ofReal _)
          (by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hq, Complex.ofReal_zero])
      map_add' a b := by rw [map_add, add_smul]
      map_smul' r a := by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
      map_lie' {a b} := by
        rw [trivial_lie_zero, map_zero, zero_smul]
        exact Subtype.ext (by simp [SULieAlgebra.val_bracket, smul_smul, mul_comm]) }

/-- With charges `q`, the generator `y` of `u(1)` acts by `y` times the diagonal matrix of the
  charges. -/
lemma representationMatrix_ofCharges (q : Fin n → ℝ) (hq : ∑ i, q i = 0) (y : U1LieAlgebra) :
    (ofCharges q hq).representationMatrix y =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i => (q i : ℂ) := rfl

end FermionRepresentation
