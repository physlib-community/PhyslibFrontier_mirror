/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import PhyslibFrontier.Mathematics.Groups.SpecialOrthogonal.LieAlgebra.Basic
/-!

# The two presentations of `so(n)`

## i. Overview

Mathlib's `LieAlgebra.Orthogonal.so` is the Lie algebra of real antisymmetric `n × n` matrices,
with the commutator as bracket. `SOLieAlgebra n` is the hermitian presentation of the same Lie
algebra. A generator `X` there is an imaginary antisymmetric matrix, so `i X` is a real
antisymmetric matrix. The map `X ↦ i X` respects the brackets, since the hermitian bracket is
`i (X Y - Y X)`.

## ii. Key results

- `SOLieAlgebra.equivOrthogonal` : the isomorphism of the two presentations of `so(n)`.

## iii. Table of contents

- A. The isomorphism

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

## A. The isomorphism

-/

/-- For a generator `X` of `so(n)` the matrix `i X` is real, so taking the real parts of its
  entries loses nothing. -/
lemma map_ofReal_map_re_I_smul_val (X : SOLieAlgebra n) :
    ((I • X.1.1).map re).map ofReal = I • X.1.1 := by
  ext a b
  simp [Complex.ext_iff]

/-- The Lie algebra map sending a generator `X` of `so(n)` to the real antisymmetric matrix
  `i X`. -/
noncomputable def toOrthogonal :
    SOLieAlgebra n →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin n) ℝ where
  toFun X := ⟨(I • X.1.1).map re, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr <| by
    rw [← transpose_map, transpose_smul, transpose_val]
    ext a b
    simp⟩
  map_add' X Y := Subtype.ext <| by
    ext a b
    simp
  map_smul' r X := Subtype.ext <| by
    ext a b
    simp
  map_lie' {X Y} := Subtype.ext <| map_injective ofReal_injective <| by
    have h : I • ⁅X, Y⁆.1.1 =
        (I • X.1.1) * (I • Y.1.1) - (I • Y.1.1) * (I • X.1.1) := by
      simp only [LieSubalgebra.coe_bracket, SULieAlgebra.val_bracket, smul_smul,
        smul_mul_smul_comm, I_mul_I, neg_smul, one_smul]
      abel
    have hsub (A B C D : Matrix (Fin n) (Fin n) ℝ) : (A * B - C * D).map ofReal =
        A.map ofReal * B.map ofReal - C.map ofReal * D.map ofReal :=
      (Matrix.map_sub _ ofReal_sub _ _).trans <| congrArg₂ (· - ·)
        (Matrix.map_mul (f := ofRealHom)) (Matrix.map_mul (f := ofRealHom))
    rw [← map_ofReal_map_re_I_smul_val, ← map_ofReal_map_re_I_smul_val X,
      ← map_ofReal_map_re_I_smul_val Y, ← hsub] at h
    exact h

/-- The real antisymmetric matrix of a generator `X` of `so(n)` is `i X`. -/
lemma val_toOrthogonal (X : SOLieAlgebra n) : (toOrthogonal X).1 = (I • X.1.1).map re := rfl

/-- The hermitian generator `-i A` of a real antisymmetric matrix `A`. -/
noncomputable def ofOrthogonal (A : LieAlgebra.Orthogonal.so (Fin n) ℝ) : SOLieAlgebra n :=
  have hA : (A.1.map ofReal)ᵀ = -A.1.map ofReal := by
    rw [← transpose_map, (LieAlgebra.Orthogonal.mem_so _ _ _).mp A.2]
    ext a b
    simp
  ⟨SULieAlgebra.ofMatrix (-I • A.1.map ofReal)
    (by
      have hstar : star (A.1.map ofReal) = -A.1.map ofReal := by
        rw [← hA]
        ext a b
        exact conj_ofReal _
      rw [star_smul, hstar, star_def, map_neg, conj_I, neg_neg, smul_neg, neg_smul])
    (by
      rw [trace_smul, show (A.1.map ofReal).trace = 0 from Finset.sum_eq_zero fun a _ =>
        CharZero.eq_neg_self_iff.mp (congrFun (congrFun hA a) a), smul_zero]),
    (mem_lieSubalgebra_iff _).mpr <| by
      rw [SULieAlgebra.val_ofMatrix, transpose_smul, hA, smul_neg]⟩

/-- The matrix of the hermitian generator of a real antisymmetric matrix `A` is `-i A`. -/
lemma val_ofOrthogonal (A : LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    (ofOrthogonal A).1.1 = -I • A.1.map ofReal := rfl

/-- The isomorphism from `so(n)` in the hermitian presentation to Mathlib's `so(n)` of real
  antisymmetric matrices, sending a generator `X` to `i X`. -/
noncomputable def equivOrthogonal :
    SOLieAlgebra n ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin n) ℝ where
  toLieHom := toOrthogonal
  invFun := ofOrthogonal
  left_inv := fun X => Subtype.ext <| Subtype.ext <| by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LieHom.coe_toLinearMap,
      val_ofOrthogonal, val_toOrthogonal, map_ofReal_map_re_I_smul_val, smul_smul, neg_mul,
      I_mul_I, neg_neg, one_smul]
  right_inv := fun A => Subtype.ext <| by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LieHom.coe_toLinearMap,
      val_toOrthogonal, val_ofOrthogonal, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    ext a b
    simp

/-- The isomorphism sends a generator `X` of `so(n)` to the matrix `i X`. -/
lemma val_equivOrthogonal (X : SOLieAlgebra n) :
    (equivOrthogonal X).1 = (I • X.1.1).map re := val_toOrthogonal X

/-- The inverse isomorphism sends a real antisymmetric matrix `A` to the generator `-i A`. -/
lemma val_equivOrthogonal_symm (A : LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    (equivOrthogonal.symm A).1.1 = -I • A.1.map ofReal := val_ofOrthogonal A

end SOLieAlgebra
