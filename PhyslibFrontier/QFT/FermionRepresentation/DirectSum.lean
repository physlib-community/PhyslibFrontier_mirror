/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.Trace
public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Combining two sets of Weyl fermions

## i. Overview

The fermion content of a gauge theory is usually built from several sets of fermions. For example,
one generation of the Standard Model is made of the quark doublet, the two antiquark singlets, the
lepton doublet and the charged antilepton. If a gauge algebra `L` acts on `n` left-handed Weyl
fermions and on another `m` of them, it acts on all `n + m` fermions together. This is the direct
sum of the two representations.

Physicists write the direct sum of `R` and `R'` as `R ⊕ R'`. In Lean it is `R.directSum R'`. In
the documentation, `⊕` between representations always means `directSum`, and `R^⊕k` means `k`
copies of `R` together. This `⊕` is not Lean's sum type, as in `Fin n ⊕ Fin m` in section A.
Between Lie algebras, as in `su(4) ⊕ sp(4)`, it is the usual direct sum of Lie algebras.

The gauge generator `a` then acts by the block-diagonal matrix with blocks `T_a` and `T'_a`. The
first `n` fermions are those of the first set, and the last `m` are those of the second. Since
the blocks do not mix, each triangle diagram has either only fermions of the first set or only
fermions of the second set running in its loop. So the cubic anomaly of the direct sum is the sum
of the two cubic anomalies.

## ii. Key results

- `FermionRepresentation.directSum` : a gauge algebra acting on two sets of fermions together.
- `FermionRepresentation.representationMatrix_directSum_eq_zero_iff` : a generator acts trivially
  on the two sets together exactly when it acts trivially on each.
- `FermionRepresentation.injective_toLieHom_directSum_left` and
  `FermionRepresentation.injective_toLieHom_directSum_right` : the gauge algebra acts faithfully on
  the two sets together when it does on either of them.
- `FermionRepresentation.commute_diagonal_append_representationMatrix_directSum` : the diagonal
  matrix of charges given block by block commutes with the action on the direct sum, when it does
  on each block.
- `FermionRepresentation.cubicAnomaly_directSum` : the cubic anomaly of the direct sum is the sum
  of the cubic anomalies.
- `FermionRepresentation.IsAnomalyFree.directSum` : two anomaly-free sets of fermions together are
  anomaly free.

## iii. Table of contents

- A. The direct sum of two representations
- B. The cubic anomaly of the direct sum

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where representations are written as direct sums such as
  `(4, 4) ⊕ (4̄, 1)^⊕4 ⊕ (1, 1)^⊕16`,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n m : ℕ}

/-!

## A. The direct sum of two representations

The block-diagonal matrix is built with Mathlib's `Matrix.fromBlocks`, whose rows and columns are
labelled by `Fin n ⊕ Fin m`. It is then relabelled by `Fin (n + m)`, with `finSumFinEquiv`.

-/

/-- The direct sum of a representation `R` of a gauge algebra on `n` Weyl fermions and a
  representation `R'` on another `m`: the gauge algebra acting on all `n + m` fermions together.
  A generator `a` acts by the block-diagonal matrix with blocks `T_a` and `T'_a`, its
  representation matrices in `R` and `R'`. -/
noncomputable def directSum (R : FermionRepresentation L n) (R' : FermionRepresentation L m) :
    FermionRepresentation L (n + m) where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (R.representationMatrix a) 0 0 (R'.representationMatrix a)))
        (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
            Matrix.fromBlocks_conjTranspose, ← Matrix.star_eq_conjTranspose,
            ← Matrix.star_eq_conjTranspose, star_representationMatrix, star_representationMatrix,
            Matrix.conjTranspose_zero, Matrix.conjTranspose_zero])
        (by rw [Matrix.trace_reindex, Matrix.trace_fromBlocks, trace_representationMatrix,
          trace_representationMatrix, add_zero])
      map_add' a b := Subtype.ext (by
        simp only [representationMatrix_add, SULieAlgebra.val_ofMatrix, Submodule.coe_add]
        rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_add, Matrix.fromBlocks_add, add_zero,
          add_zero])
      map_smul' r a := Subtype.ext (by
        simp only [representationMatrix_smul, SULieAlgebra.val_ofMatrix, RingHom.id_apply,
          Submodule.coe_smul_of_tower]
        rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
          ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_smul, Matrix.fromBlocks_smul, smul_zero,
          smul_zero])
      map_lie' {a b} := Subtype.ext (by
        simp only [representationMatrix_lie, SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket]
        rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_mul, ← map_sub, ← map_smul,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        congr 1
        ext (i | i) (j | j) <;> simp) }

/-- In the direct sum, a generator `a` acts by the block-diagonal matrix with blocks `T_a` and
  `T'_a`, its representation matrices on the two sets of fermions. -/
lemma representationMatrix_directSum (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) :
    (R.directSum R').representationMatrix a = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (R.representationMatrix a) 0 0 (R'.representationMatrix a)) := rfl

/-- Between two fermions of the first set, the matrix by which a generator acts on the direct sum
  has the entry of its representation matrix on the first set. -/
@[simp]
lemma representationMatrix_directSum_castAdd_castAdd (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) (i j : Fin n) :
    (R.directSum R').representationMatrix a (Fin.castAdd m i) (Fin.castAdd m j) =
      R.representationMatrix a i j := by
  simp [representationMatrix_directSum]

/-- Between two fermions of the second set, the matrix by which a generator acts on the direct sum
  has the entry of its representation matrix on the second set. -/
@[simp]
lemma representationMatrix_directSum_natAdd_natAdd (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) (i j : Fin m) :
    (R.directSum R').representationMatrix a (Fin.natAdd n i) (Fin.natAdd n j) =
      R'.representationMatrix a i j := by
  simp [representationMatrix_directSum]

/-- In the direct sum, no generator takes a fermion of the second set to one of the first. -/
@[simp]
lemma representationMatrix_directSum_castAdd_natAdd (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) (i : Fin n) (j : Fin m) :
    (R.directSum R').representationMatrix a (Fin.castAdd m i) (Fin.natAdd n j) = 0 := by
  simp [representationMatrix_directSum]

/-- In the direct sum, no generator takes a fermion of the first set to one of the second. -/
@[simp]
lemma representationMatrix_directSum_natAdd_castAdd (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) (i : Fin m) (j : Fin n) :
    (R.directSum R').representationMatrix a (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by
  simp [representationMatrix_directSum]

/-- A generator acts trivially on two sets of fermions together exactly when it acts trivially on
  each set. -/
lemma representationMatrix_directSum_eq_zero_iff (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) (a : L) :
    (R.directSum R').representationMatrix a = 0 ↔
      R.representationMatrix a = 0 ∧ R'.representationMatrix a = 0 := by
  rw [representationMatrix_directSum, ← Matrix.coe_reindexAlgEquiv ℂ ℂ,
    map_eq_zero_iff _ (AlgEquiv.injective _), ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp

/-- If the gauge algebra acts faithfully on the first set of fermions, it acts faithfully on the
  two sets together: different generators already act differently on the first set. -/
lemma injective_toLieHom_directSum_left {R : FermionRepresentation L n}
    (R' : FermionRepresentation L m) (hR : Function.Injective R.toLieHom) :
    Function.Injective (R.directSum R').toLieHom := fun a b h => hR <| Subtype.ext <|
  Matrix.ext fun i j => by
    simpa [val_toLieHom] using congrArg (fun x => x.1 (Fin.castAdd m i) (Fin.castAdd m j)) h

/-- If the gauge algebra acts faithfully on the second set of fermions, it acts faithfully on the
  two sets together: different generators already act differently on the second set. -/
lemma injective_toLieHom_directSum_right (R : FermionRepresentation L n)
    {R' : FermionRepresentation L m} (hR' : Function.Injective R'.toLieHom) :
    Function.Injective (R.directSum R').toLieHom := fun a b h => hR' <| Subtype.ext <|
  Matrix.ext fun i j => by
    simpa [val_toLieHom] using congrArg (fun x => x.1 (Fin.natAdd n i) (Fin.natAdd n j)) h

/-- Let `q` be the charges of the first set of fermions and `q'` those of the second. Suppose the
  diagonal matrix of `q` commutes with the representation matrix `T_a` of a generator `a`, and
  that of `q'` commutes with `T'_a`. Then the diagonal matrix of all the charges, `q` followed by
  `q'`, commutes with the block-diagonal matrix by which `a` acts on the direct sum. -/
lemma commute_diagonal_append_representationMatrix_directSum (R : FermionRepresentation L n)
    (R' : FermionRepresentation L m) {q : Fin n → ℝ} {q' : Fin m → ℝ} {a : L}
    (h : Commute (Matrix.diagonal fun i => (q i : ℂ)) (R.representationMatrix a))
    (h' : Commute (Matrix.diagonal fun i => (q' i : ℂ)) (R'.representationMatrix a)) :
    Commute (Matrix.diagonal fun i => ((Fin.append q q' i : ℝ) : ℂ))
      ((R.directSum R').representationMatrix a) := by
  have hd : (Matrix.diagonal fun i => ((Fin.append q q' i : ℝ) : ℂ)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
        (Matrix.diagonal fun i => (q i : ℂ)) 0 0 (Matrix.diagonal fun i => (q' i : ℂ))) := by
    rw [Matrix.fromBlocks_diagonal, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hd, representationMatrix_directSum, ← Matrix.coe_reindexAlgEquiv ℂ ℂ]
  refine Commute.map ?_ _
  rw [Commute, SemiconjBy, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, h.eq, h'.eq]
  simp

/-!

## B. The cubic anomaly of the direct sum

-/

/-- The cubic anomaly of two sets of fermions together is the sum of their cubic anomalies: no
  triangle diagram mixes the two sets. -/
@[simp]
lemma cubicAnomaly_directSum (R : FermionRepresentation L n) (R' : FermionRepresentation L m)
    (a b c : L) :
    (R.directSum R').cubicAnomaly a b c = R.cubicAnomaly a b c + R'.cubicAnomaly a b c := by
  rw [cubicAnomaly, representationMatrix_directSum, representationMatrix_directSum,
    representationMatrix_directSum, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_mul,
    ← map_add, ← map_mul, Matrix.coe_reindexAlgEquiv, Matrix.trace_reindex]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.trace_fromBlocks, cubicAnomaly]

/-- Two anomaly-free sets of fermions together are anomaly free. -/
lemma IsAnomalyFree.directSum {R : FermionRepresentation L n} {R' : FermionRepresentation L m}
    (hR : R.IsAnomalyFree) (hR' : R'.IsAnomalyFree) : (R.directSum R').IsAnomalyFree :=
  fun a b c => by rw [cubicAnomaly_directSum, hR a b c, hR' a b c, add_zero]

end FermionRepresentation
