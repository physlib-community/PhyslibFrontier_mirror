/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.Kronecker
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.KroneckerSum
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.RestrictAntisymmetric
public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Fermions in the antisymmetric square of a representation

## i. Overview

Let a gauge algebra act on `n` Weyl fermions by a representation `R`. A fermion of the
antisymmetric square `Λ² R` carries two antisymmetrized indices of `R`, so there is one for each
pair `i < j` of indices. There are `n.choose 2 = n (n - 1) / 2` of them. The best-known example
is the `10` of `su(5)`, the antisymmetric square of the defining `5`. In the model of
Georgi and Glashow (1974) it holds the left-handed quark doublet, the conjugate of the
right-handed up quark and the conjugate of the right-handed electron.

A generator `a` acts on two indices by the Kronecker sum `T_a ⊗ₖ 1 + 1 ⊗ₖ T_a`, where `T_a` is
its representation matrix in `R`. This matrix commutes with exchanging the two indices. Let `e_i`
be the state of the `i`-th fermion of `R`. The matrix acts on the antisymmetric states
`e_i ⊗ e_j - e_j ⊗ e_i`, with `i < j`, by
`Matrix.restrictAntisymmetric`.

The cubic anomaly of `Λ² R` is `n - 4` times that of `R`. For `su(5)` the anomaly of the `10`
is that of the `5`, which cancels against that of the `5̄`. This is anomaly cancellation in the
Georgi–Glashow model.

## ii. Key results

- `FermionRepresentation.antisymmetricSquare` : the antisymmetric square `Λ² R`.
- `FermionRepresentation.representationMatrix_antisymmetricSquare` : a generator acts on `Λ² R`
  by the Kronecker sum restricted to antisymmetric states.
- `FermionRepresentation.cubicAnomaly_antisymmetricSquare` : the cubic anomaly of `Λ² R` is
  `n - 4` times that of `R`.

## iii. Table of contents

- A. The antisymmetric square
- B. The cubic anomaly of the antisymmetric square

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438, which proposes a single fundamental interaction with the gauge
  group `SU(5)`. https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.32.438
  [ref: georgi_glashow_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (the fermions of
  one generation as the exterior algebra `Λ ℂ⁵`, with the `10` as `Λ² ℂ⁵`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 25, where `su(5)` acts on three generations in the `5̄^⊕3 ⊕ 10^⊕3 ⊕ 1^⊕3`,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

open Matrix

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The antisymmetric square

The fermions of `Λ² R` are labelled by the pairs `(i, j)` of indices of `R` with `i < j`. We
first number these labels from `0` to `n.choose 2 - 1`, and then define `Λ² R` on them.

-/

/-- The numbering, from `0` to `n.choose 2 - 1`, of the labels of the fermions in the
  antisymmetric square of a representation on `n` Weyl fermions. The labels are the pairs `(i, j)`
  of indices with `i < j`. -/
noncomputable def antisymmetricSquareLabelEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin])

/-- The antisymmetric square `Λ² R` of a representation `R` of a gauge algebra on `n` Weyl
  fermions. Its fermions carry two antisymmetrized indices of `R`, one fermion for each pair
  `i < j`. Let `e_i` be the state of the `i`-th fermion of `R`. A generator `a` acts on the
  antisymmetric states `e_i ⊗ e_j - e_j ⊗ e_i` by the Kronecker sum `T_a ⊗ₖ 1 + 1 ⊗ₖ T_a`, where
  `T_a` is its representation matrix in `R`. -/
noncomputable def antisymmetricSquare (R : FermionRepresentation L n) :
    FermionRepresentation L (n.choose 2) where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix
        (reindexAlgEquiv ℂ ℂ (antisymmetricSquareLabelEquiv n) (restrictAntisymmetric
          (kroneckerSum (R.representationMatrix a) (R.representationMatrix a))))
        (by
          have h := R.star_representationMatrix a
          rw [star_eq_conjTranspose] at h ⊢
          rw [coe_reindexAlgEquiv, conjTranspose_reindex,
            conjTranspose_restrictAntisymmetric (submatrix_swap_kroneckerSum_self _),
            conjTranspose_kroneckerSum, h])
        (by
          rw [trace_map]
          have h := two_mul_trace_restrictAntisymmetric
            (submatrix_swap_kroneckerSum_self (R.representationMatrix a))
          simp only [trace_kroneckerSum, sum_kroneckerSum_apply_swap, trace_representationMatrix,
            mul_zero, add_zero, sub_zero] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero)
      map_add' a b := Subtype.ext (by
        simp only [representationMatrix_add, kroneckerSum_add, restrictAntisymmetric_add,
          map_add, SULieAlgebra.val_ofMatrix, Submodule.coe_add])
      map_smul' r a := Subtype.ext (by
        simp only [representationMatrix_smul, kroneckerSum_smul, restrictAntisymmetric_smul,
          SULieAlgebra.val_ofMatrix, RingHom.id_apply, Submodule.coe_smul_of_tower]
        rw [← Complex.coe_smul, map_smul]
        exact Complex.coe_smul _ _)
      map_lie' {a b} := Subtype.ext (by
        simp only [representationMatrix_lie, kroneckerSum_smul, kroneckerSum_mul_sub_mul,
          restrictAntisymmetric_smul, restrictAntisymmetric_sub,
          restrictAntisymmetric_mul _ (submatrix_swap_kroneckerSum_self _),
          SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket, map_smul, map_sub, map_mul]) }

/-- In the antisymmetric square `Λ² R` of a representation `R` on Weyl fermions, a generator `a`
  acts by the Kronecker sum `T_a ⊗ₖ 1 + 1 ⊗ₖ T_a` restricted to antisymmetric states. Here `T_a`
  is the representation matrix of `a` in `R`. -/
lemma representationMatrix_antisymmetricSquare (R : FermionRepresentation L n) (a : L) :
    R.antisymmetricSquare.representationMatrix a =
      reindexAlgEquiv ℂ ℂ (antisymmetricSquareLabelEquiv n) (restrictAntisymmetric
        (kroneckerSum (R.representationMatrix a) (R.representationMatrix a))) :=
  rfl

/-- Let `T` be the matrix of a generator in a representation on Weyl fermions. Between the fermions
  of its antisymmetric square labelled by the pairs `s = (i, j)` and `t = (k, l)`, the generator
  acts by `T_ik 1_jl + 1_ik T_jl - (T_il 1_jk + 1_il T_jk)`, where `1` is the identity matrix. -/
lemma representationMatrix_antisymmetricSquare_apply (R : FermionRepresentation L n) (a : L)
    (s t : {p : Fin n × Fin n // p.1 < p.2}) :
    R.antisymmetricSquare.representationMatrix a (antisymmetricSquareLabelEquiv n s)
        (antisymmetricSquareLabelEquiv n t) =
      R.representationMatrix a s.1.1 t.1.1 * (1 : Matrix (Fin n) (Fin n) ℂ) s.1.2 t.1.2 +
        (1 : Matrix (Fin n) (Fin n) ℂ) s.1.1 t.1.1 * R.representationMatrix a s.1.2 t.1.2 -
      (R.representationMatrix a s.1.1 t.1.2 * (1 : Matrix (Fin n) (Fin n) ℂ) s.1.2 t.1.1 +
        (1 : Matrix (Fin n) (Fin n) ℂ) s.1.1 t.1.2 * R.representationMatrix a s.1.2 t.1.1) := by
  simp [representationMatrix_antisymmetricSquare, restrictAntisymmetric_apply, kroneckerSum_apply,
    Prod.swap]

/-!

## B. The cubic anomaly of the antisymmetric square

The cubic anomaly of `Λ² R` is a trace over the antisymmetrized pairs of indices of `R`. Let `M` be
the product of the Kronecker sums `T_a ⊗ₖ 1 + 1 ⊗ₖ T_a`, `T_b ⊗ₖ 1 + 1 ⊗ₖ T_b` and
`T_c ⊗ₖ 1 + 1 ⊗ₖ T_c`, where `T_a` is the representation matrix of `a` in `R`. Write `p.swap` for
the pair `p` with its two entries exchanged. Twice the trace in `Λ² R` is `tr M - ∑ p, M p p.swap`.

The trace of `M` over all pairs `p` is `2 n tr (T_a T_b T_c)`. The trace `∑ p, M p p.swap` of `M`
composed with the exchange of the two indices is `6 tr (T_a T_b T_c) + 2 tr (T_a T_c T_b)`. We add
the same expressions with `b` and `c` exchanged. The two traces then become `2 n` and `8` times
the cubic anomaly of `R`. Half their difference is `n - 4` times the cubic anomaly of `R`.

-/

/-- Let `R` be a representation of a gauge algebra on `n` Weyl fermions, and let `a`, `b` and `c`
  be elements of the gauge algebra. Twice the trace `tr (T'_a T'_b T'_c)` in the antisymmetric
  square `Λ² R` is `(2 n - 6) tr (T_a T_b T_c) - 2 tr (T_a T_c T_b)` in `R`. Here `T'_a` and `T_a`
  are the representation matrices of `a` in `Λ² R` and in `R`. -/
lemma two_mul_trace_antisymmetricSquare (R : FermionRepresentation L n) (a b c : L) :
    2 * (R.antisymmetricSquare.representationMatrix a *
        R.antisymmetricSquare.representationMatrix b *
        R.antisymmetricSquare.representationMatrix c).trace =
      (2 * n - 6) * (R.representationMatrix a * R.representationMatrix b *
        R.representationMatrix c).trace -
      2 * (R.representationMatrix a * R.representationMatrix c *
        R.representationMatrix b).trace := by
  simp only [representationMatrix_antisymmetricSquare, ← map_mul]
  rw [← restrictAntisymmetric_mul _ (submatrix_swap_kroneckerSum_self _),
    ← restrictAntisymmetric_mul _ (submatrix_swap_kroneckerSum_self _), trace_map,
    two_mul_trace_restrictAntisymmetric (submatrix_swap_mul_of_submatrix_swap
      (submatrix_swap_mul_of_submatrix_swap (submatrix_swap_kroneckerSum_self _)
        (submatrix_swap_kroneckerSum_self _))
      (submatrix_swap_kroneckerSum_self _)),
    trace_kroneckerSum_mul_mul (trace_representationMatrix _ _) (trace_representationMatrix _ _)
      (trace_representationMatrix _ _) (trace_representationMatrix _ _)
      (trace_representationMatrix _ _) (trace_representationMatrix _ _),
    sum_kroneckerSum_mul_mul_apply_swap, Fintype.card_fin]
  ring

/-- The cubic anomaly of the antisymmetric square `Λ² R` of a representation `R` on `n` Weyl
  fermions is `n - 4` times the cubic anomaly of `R`. -/
lemma cubicAnomaly_antisymmetricSquare (R : FermionRepresentation L n) (a b c : L) :
    R.antisymmetricSquare.cubicAnomaly a b c = (n - 4 : ℂ) * R.cubicAnomaly a b c := by
  have h := congrArg₂ (· + ·) (two_mul_trace_antisymmetricSquare R a b c)
    (two_mul_trace_antisymmetricSquare R a c b)
  rw [cubicAnomaly_eq_trace_add_trace, cubicAnomaly_eq_trace_add_trace]
  linear_combination h / 2

/-- The antisymmetric square of an anomaly-free representation is anomaly free. -/
lemma IsAnomalyFree.antisymmetricSquare {R : FermionRepresentation L n} (hR : R.IsAnomalyFree) :
    R.antisymmetricSquare.IsAnomalyFree := fun a b c => by
  rw [cubicAnomaly_antisymmetricSquare, hR a b c, mul_zero]

end FermionRepresentation
