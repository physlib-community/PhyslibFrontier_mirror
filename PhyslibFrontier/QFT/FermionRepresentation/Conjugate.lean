/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.DirectSum
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# The conjugate representation on Weyl fermions

## i. Overview

Right-handed Weyl fermions in a representation `R` of the gauge algebra can be described by their
charge conjugates. These are left-handed Weyl fermions in the conjugate representation `R̄`, so
all fermions can be taken left-handed. For example, the right-handed up and down quarks of the
Standard Model are in the `3` of colour `su(3)`. Their charge conjugates, the antiquark fields
`u^c` and `d^c`, are left-handed and in the `3̄`.

In this file `R̄` stands for `R.conjugate`. As in `DirectSum.lean`, `R ⊕ R'` between
representations stands for the direct sum `R.directSum R'`, and `R^⊕k` for `k` copies of `R`
together. Between Lie algebras, as in `su(4) ⊕ sp(4)`, `⊕` is the direct sum of Lie algebras.

A gauge generator `a` acting by the hermitian matrix `T_a` in `R` acts by `-T_aᵀ` in `R̄`.
Since `T_a` is hermitian, `T_aᵀ` is its complex conjugate. Every charge changes sign. So the
cubic anomaly changes sign too.

Fermions in `R` together with fermions in `R̄`, as in a Dirac fermion, are called vector-like.
Their two cubic anomalies cancel, so vector-like fermions are always anomaly free. Allanach,
Gripaios and Tooby-Smith use this to see that fermions in `4^⊕4 ⊕ 4̄^⊕4` of `su(4)` are anomaly
free.

## ii. Key results

- `FermionRepresentation.conjugate` : the conjugate representation `R.conjugate`.
- `FermionRepresentation.injective_toLieHom_conjugate` : the gauge algebra acts faithfully on
  `R.conjugate` when it does on `R`.
- `FermionRepresentation.cubicAnomaly_conjugate` : the cubic anomaly of `R.conjugate` is minus
  that of `R`.
- `FermionRepresentation.isAnomalyFree_directSum_conjugate` : vector-like fermions,
  `R.directSum R.conjugate`, are anomaly free.

## iii. Table of contents

- A. The conjugate representation
- B. The cubic anomaly of the conjugate representation
- C. Vector-like fermions are anomaly free

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where representations of `su(4) ⊕ sp(4)` are anomaly free because they
  reduce to `4^⊕4 ⊕ 4̄^⊕4` of `su(4)`,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The conjugate representation

-/

/-- The conjugate representation `R̄` of a representation `R` of a gauge algebra on Weyl
  fermions. A generator `a` acts by `-T_aᵀ`, minus the transpose of its representation matrix
  `T_a` in `R`. Since `T_a` is hermitian, `-T_aᵀ` is also minus its complex conjugate. -/
noncomputable def conjugate (R : FermionRepresentation L n) : FermionRepresentation L n where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix (-(R.representationMatrix a).transpose)
        (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
            ← Matrix.star_eq_conjTranspose, star_representationMatrix])
        (by rw [Matrix.trace_neg, Matrix.trace_transpose, trace_representationMatrix, neg_zero])
      map_add' a b := Subtype.ext (by simp [add_comm])
      map_smul' r a := Subtype.ext (by simp)
      map_lie' {a b} := Subtype.ext (by
        simp only [representationMatrix_lie, SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket,
          Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg]
        rw [← smul_neg, neg_sub]) }

/-- In the conjugate representation, a generator `a` acts by `-T_aᵀ`, where `T_a` is its
  representation matrix in the original representation. -/
@[simp]
lemma representationMatrix_conjugate (R : FermionRepresentation L n) (a : L) :
    R.conjugate.representationMatrix a = -(R.representationMatrix a).transpose := rfl

/-- The conjugate of the conjugate representation is the original representation, as the charge
  conjugate of a charge conjugate field is the original field. -/
@[simp]
lemma conjugate_conjugate (R : FermionRepresentation L n) : R.conjugate.conjugate = R :=
  FermionRepresentation.ext fun a => by
    rw [representationMatrix_conjugate, representationMatrix_conjugate, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_neg]

/-- The conjugate of two sets of fermions together is the two conjugate sets together. For
  example, the conjugate of `4^⊕4` of `su(4)` is `4̄^⊕4`. -/
lemma conjugate_directSum {m : ℕ} (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) :
    (R.directSum R').conjugate = R.conjugate.directSum R'.conjugate :=
  FermionRepresentation.ext fun a => by
    rw [representationMatrix_conjugate, representationMatrix_directSum,
      representationMatrix_directSum, representationMatrix_conjugate,
      representationMatrix_conjugate, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_neg, Matrix.fromBlocks_neg,
      neg_zero, Matrix.transpose_zero, neg_zero]

/-- The charge conjugates of gauge singlets are gauge singlets. -/
@[simp]
lemma conjugate_trivial : (trivial L n).conjugate = trivial L n :=
  FermionRepresentation.ext fun a => by
    rw [representationMatrix_conjugate, representationMatrix_trivial, Matrix.transpose_zero,
      neg_zero]

/-- If the gauge algebra acts faithfully on fermions in a representation `R`, it acts faithfully
  on their charge conjugates in `R̄`. -/
lemma injective_toLieHom_conjugate {R : FermionRepresentation L n}
    (hR : Function.Injective R.toLieHom) : Function.Injective R.conjugate.toLieHom :=
  fun a b h => hR <| Subtype.ext <| by
    simpa [val_toLieHom] using congrArg (fun x : SULieAlgebra n ℂ => -x.1.transpose) h

/-!

## B. The cubic anomaly of the conjugate representation

-/

/-- The cubic anomaly of the conjugate representation is minus that of the original
  representation, since the representation matrices change sign. -/
@[simp]
lemma cubicAnomaly_conjugate (R : FermionRepresentation L n) (a b c : L) :
    R.conjugate.cubicAnomaly a b c = -R.cubicAnomaly a b c := by
  rw [cubicAnomaly, cubicAnomaly, representationMatrix_conjugate, representationMatrix_conjugate,
    representationMatrix_conjugate, neg_mul_neg, neg_mul_neg, ← Matrix.transpose_mul,
    ← Matrix.transpose_mul, ← Matrix.transpose_add, neg_mul, ← Matrix.transpose_mul,
    Matrix.trace_neg, Matrix.trace_transpose, Matrix.trace_mul_comm, add_comm]

/-- The conjugate representation is anomaly free exactly when the original one is. -/
@[simp]
lemma isAnomalyFree_conjugate_iff (R : FermionRepresentation L n) :
    R.conjugate.IsAnomalyFree ↔ R.IsAnomalyFree := by
  simp [IsAnomalyFree]

/-!

## C. Vector-like fermions are anomaly free

-/

/-- Vector-like fermions are anomaly free. A gauge algebra acting on `n` fermions in a
  representation `R`, together with `n` further fermions in the conjugate representation `R̄`,
  has no cubic anomaly, whatever `R` is. -/
lemma isAnomalyFree_directSum_conjugate (R : FermionRepresentation L n) :
    (R.directSum R.conjugate).IsAnomalyFree := fun a b c => by
  rw [cubicAnomaly_directSum, cubicAnomaly_conjugate, add_neg_cancel]

end FermionRepresentation
