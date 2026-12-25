/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.KroneckerSum
public import PhyslibFrontier.QFT.FermionRepresentation.Conjugate
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# Fermions charged under two gauge algebras

## i. Overview

A fermion can carry charges under two gauge algebras at once. For example, the left-handed quark
doublet of the Standard Model is a colour triplet and a weak doublet: six Weyl fermions in the
`(3, 2)` of `su(3) ⊕ su(2)`. In general, if `L` acts on `n` Weyl fermions by `R` and `L'` acts on
`m` Weyl fermions by `R'`, the direct sum `L ⊕ L'` acts on the `n m` fermions that carry one index
of each. This is the tensor product representation, written `(R, R')` by physicists and
`R.tensorProduct R'` in Lean. In Lean the direct sum of Lie algebras `L ⊕ L'` is the product
`L × L'`. The representations in the catalogue of Allanach, Gripaios and Tooby-Smith are direct
sums of these, such as `(4, 4) ⊕ (4̄, 1)^⊕4 ⊕ (1, 1)^⊕16` of `su(4) ⊕ sp(4)`.

A generator `a` of `L ⊕ L'` is a pair of a generator `a.1` of `L` and a generator `a.2` of `L'`.
It acts by the matrix `T_{a.1} ⊗ 1 + 1 ⊗ T'_{a.2}`. Here `⊗` is the Kronecker product, `T_{a.1}`
is the representation matrix of `a.1` in `R`, and `T'_{a.2}` is that of `a.2` in `R'`. This
matrix is the Kronecker sum of `T_{a.1}` and `T'_{a.2}`, `Matrix.kroneckerSum`. The
fermions are labelled by pairs `(i, k)` of an index of each set, numbered from `0` to `n m - 1` as
`i m + k`.

Since the representation matrices are traceless, every mixed triangle diagram vanishes. The cubic
anomaly of `(R, R')` is `m` times that of `R` plus `n` times that of `R'`: each fermion of `R`
comes in `m` copies, one for each value of the second index, and likewise for `R'`.

The defining representations of `su(n)` and `su(m)` give the bifundamental `(n, m)`. It embeds
`su(n) ⊕ su(m)` in `su(n m)`. For `n = 4` and `m = N` this is the embedding
`su(4) ⊕ su(N) ⊂ su(4N)` of Allanach, Gripaios and Tooby-Smith. In it the four Pati–Salam colours
and the `N` generations are combined into a single `su(4N)`.

## ii. Key results

- `FermionRepresentation.tensorProduct` : the representation `(R, R')` of `L ⊕ L'`.
- `FermionRepresentation.cubicAnomaly_tensorProduct` : its cubic anomaly is `m` times that of
  `R` plus `n` times that of `R'`.
- `FermionRepresentation.isAnomalyFree_tensorProduct_iff` : `(R, R')` is anomaly free exactly
  when `R` and `R'` are.
- `FermionRepresentation.conjugate_tensorProduct` : the conjugate of `(R, R')` is `(R̄, R̄')`.
- `FermionRepresentation.isAnomalyFree_tensorProduct_directSum_conjugate_tensorProduct_trivial` :
  `(R, R')` with `m` copies of `R̄` is anomaly free when `R'` is.
- `isAnomalyFree_tensorProduct_directSum_conjugate_tensorProduct_trivial_directSum_trivial` in
  the namespace `FermionRepresentation` : the same with any number of singlets added.
- `isAnomalyFree_directSum_conjugate_tensorProduct_trivial_directSum_trivial_tensorProduct` in
  the namespace `FermionRepresentation` : copies of `R ⊕ R̄` with copies of an anomaly-free `R'`
  are anomaly free.
- `FermionRepresentation.injective_toLieHom_tensorProduct_defining` : the bifundamental embeds
  `su(n) ⊕ su(m)` in `su(n m)`.
- `FermionRepresentation.representationMatrix_directSum_tensorProduct_castAdd_castAdd` and
  `FermionRepresentation.representationMatrix_directSum_tensorProduct_natAdd_natAdd` : the tensor
  product distributes over the direct sum.
- `FermionRepresentation.representationMatrix_tensorProduct_trivial_apply` : the tensor product
  with `m` singlets is `m` copies of the representation.
- `FermionRepresentation.representationMatrix_tensorProduct_tensorProduct_mk_zero_apply` : a
  generator with no component in the third gauge algebra acts on `(R, (R', S))` as on copies of
  `(R, R')`.

## iii. Table of contents

- A. The tensor product representation
- B. The cubic anomaly of the tensor product
- C. The conjugate of the tensor product
- D. Anomaly cancellation between a representation and its conjugate
- E. Faithfulness and the embedding of `su(n) ⊕ su(m)` in `su(n m)`
- F. Tensor products of direct sums and of singlets

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section I, where the embedding `su(4) ⊕ su(N) ⊂ su(4N)` is used,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III, step (ii), where the anomaly-free representations of `su(4) ⊕ sp(4)`, such as
  `(4, 4) ⊕ (4̄, 1)^⊕4 ⊕ (1, 1)^⊕16`, are listed,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

open Matrix

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] {n m k : ℕ}

/-!

## A. The tensor product representation

The matrix `T_{a.1} ⊗ 1 + 1 ⊗ T'_{a.2}` is the Kronecker sum `Matrix.kroneckerSum`, whose rows and
columns are labelled by `Fin n × Fin m`. It is then relabelled by `Fin (n * m)`, with the matrix
algebra isomorphism `Matrix.reindexAlgEquiv` along `finProdFinEquiv`.

-/

/-- The tensor product `(R, R')` of a representation `R` of a gauge algebra `L` on `n` Weyl
  fermions and a representation `R'` of a gauge algebra `L'` on `m` Weyl fermions. The `n m`
  fermions carry one index of each set. A generator `a` of `L × L'`, the direct sum of the two
  gauge algebras, acts by `T_{a.1} ⊗ 1 + 1 ⊗ T'_{a.2}`. Here `T_{a.1}` is the representation
  matrix of its component `a.1` in `R`, and `T'_{a.2}` that of its component `a.2` in `R'`. -/
noncomputable def tensorProduct (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) : FermionRepresentation (L × L') (n * m) where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix
        (reindexAlgEquiv ℂ ℂ finProdFinEquiv
          (kroneckerSum (R.representationMatrix a.1) (R'.representationMatrix a.2)))
        (by
          have h := R.star_representationMatrix a.1
          have h' := R'.star_representationMatrix a.2
          rw [star_eq_conjTranspose] at h h' ⊢
          rw [coe_reindexAlgEquiv, conjTranspose_reindex, conjTranspose_kroneckerSum, h, h'])
        (by rw [coe_reindexAlgEquiv, trace_reindex, trace_kroneckerSum,
          trace_representationMatrix, trace_representationMatrix, mul_zero, mul_zero, add_zero])
      map_add' a b := Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, representationMatrix_add, kroneckerSum_add,
          map_add, SULieAlgebra.val_ofMatrix, Submodule.coe_add])
      map_smul' r a := Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, representationMatrix_smul, kroneckerSum_smul,
          SULieAlgebra.val_ofMatrix, RingHom.id_apply, Submodule.coe_smul_of_tower]
        rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul])
      map_lie' {a b} := Subtype.ext (by
        simp only [LieAlgebra.Prod.bracket_apply, representationMatrix_lie, kroneckerSum_smul,
          kroneckerSum_mul_sub_mul, SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket,
          map_smul, map_sub, map_mul]) }

/-- Let `R` be a representation of a gauge algebra `L` on `n` Weyl fermions, and `R'` one of a
  gauge algebra `L'` on `m` Weyl fermions. In their tensor product `(R, R')`, a generator `a` of
  the direct sum `L × L'` acts by `T_{a.1} ⊗ 1 + 1 ⊗ T'_{a.2}`, relabelled by `Fin (n * m)`. Here
  `T_{a.1}` is the representation matrix of the component `a.1` in `R`, and `T'_{a.2}` that of the
  component `a.2` in `R'`. -/
lemma representationMatrix_tensorProduct (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (a : L × L') :
    (R.tensorProduct R').representationMatrix a = reindexAlgEquiv ℂ ℂ finProdFinEquiv
      (kroneckerSum (R.representationMatrix a.1) (R'.representationMatrix a.2)) := rfl

/-- Between the fermions with indices `(i, k)` and `(j, l)` of the tensor product `(R, R')` of two
  representations, a generator acts by its entry `(i, j)` in `R` when `k = l`, plus its entry
  `(k, l)` in `R'` when `i = j`. -/
lemma representationMatrix_tensorProduct_apply (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (a : L × L') (i j : Fin n) (k l : Fin m) :
    (R.tensorProduct R').representationMatrix a (finProdFinEquiv (i, k))
        (finProdFinEquiv (j, l)) =
      R.representationMatrix a.1 i j * (1 : Matrix (Fin m) (Fin m) ℂ) k l +
        (1 : Matrix (Fin n) (Fin n) ℂ) i j * R'.representationMatrix a.2 k l := by
  simp [representationMatrix_tensorProduct, kroneckerSum]

/-!

## B. The cubic anomaly of the tensor product

A triangle diagram of `(R, R')` with gauge bosons from both `L` and `L'` comes with a factor
`tr T_{a.1}` or `tr T'_{a.2}`, which vanishes. So only the triangles with three gauge bosons of
`L`, or three of `L'`, survive.

-/

/-- The cubic anomaly of the tensor product `(R, R')`, where `R` is a representation of `L` on `n`
  fermions and `R'` a representation of `L'` on `m` fermions, is `m` times the cubic anomaly of
  `R` plus `n` times that of `R'`. -/
lemma cubicAnomaly_tensorProduct (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (a b c : L × L') :
    (R.tensorProduct R').cubicAnomaly a b c =
      m * R.cubicAnomaly a.1 b.1 c.1 + n * R'.cubicAnomaly a.2 b.2 c.2 := by
  simp only [cubicAnomaly_eq_trace_add_trace, representationMatrix_tensorProduct, ← map_mul]
  rw [coe_reindexAlgEquiv, trace_reindex, trace_reindex, trace_kroneckerSum_mul_mul,
    trace_kroneckerSum_mul_mul]
  · simp only [Fintype.card_fin]
    ring
  all_goals exact trace_representationMatrix _ _

/-- Let `R` and `R'` be representations of the gauge algebras `L` and `L'` on Weyl fermions. If
  both are anomaly free, so is their tensor product `(R, R')`. -/
lemma IsAnomalyFree.tensorProduct {R : FermionRepresentation L n}
    {R' : FermionRepresentation L' m} (hR : R.IsAnomalyFree) (hR' : R'.IsAnomalyFree) :
    (R.tensorProduct R').IsAnomalyFree := fun a b c => by
  rw [cubicAnomaly_tensorProduct, hR, hR', mul_zero, mul_zero, add_zero]

/-- Let `R` and `R'` be representations of the gauge algebras `L` and `L'` on non-empty sets of
  `n` and `m` Weyl fermions. Their tensor product `(R, R')` is anomaly free exactly when both `R`
  and `R'` are. -/
lemma isAnomalyFree_tensorProduct_iff (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (hn : n ≠ 0) (hm : m ≠ 0) :
    (R.tensorProduct R').IsAnomalyFree ↔ R.IsAnomalyFree ∧ R'.IsAnomalyFree := by
  refine ⟨fun h => ⟨fun a b c => ?_, fun a b c => ?_⟩, fun h => h.1.tensorProduct h.2⟩
  · have h' := h (a, 0) (b, 0) (c, 0)
    rw [cubicAnomaly_tensorProduct, cubicAnomaly_zero_left, mul_zero, add_zero,
      mul_eq_zero] at h'
    exact h'.resolve_left (Nat.cast_ne_zero.mpr hm)
  · have h' := h (0, a) (0, b) (0, c)
    rw [cubicAnomaly_tensorProduct, cubicAnomaly_zero_left, mul_zero, zero_add,
      mul_eq_zero] at h'
    exact h'.resolve_left (Nat.cast_ne_zero.mpr hn)

/-!

## C. The conjugate of the tensor product

-/

/-- Let `R` and `R'` be representations of the gauge algebras `L` and `L'` on Weyl fermions. The
  conjugate of their tensor product `(R, R')` is the tensor product `(R̄, R̄')` of the conjugates.
  For example, the conjugate of the `(4, 2)` of `su(4) ⊕ su(2)` is the `(4̄, 2̄)`. -/
lemma conjugate_tensorProduct (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) :
    (R.tensorProduct R').conjugate = R.conjugate.tensorProduct R'.conjugate :=
  FermionRepresentation.ext fun a => by
    simp only [representationMatrix_conjugate, representationMatrix_tensorProduct,
      kroneckerSum_neg, ← transpose_kroneckerSum, map_neg]
    rw [coe_reindexAlgEquiv, transpose_reindex]

/-!

## D. Anomaly cancellation between a representation and its conjugate

The cubic anomaly of `R̄` is minus that of `R`. So fermions in `R` of `L` can be made anomaly free
by adding the same number of fermions in `R̄`. In `(R, R')` the representation `R` appears `m`
times, once for each of the `m` fermions of `R'`, and `m` copies of `R̄` cancel its anomaly. What
is left is the anomaly of `R'` under `L'`, so `R'` is taken anomaly free. The anomaly-free
representations of `su(4) ⊕ sp(4)` listed by Allanach, Gripaios and Tooby-Smith are of this kind,
with `R` the `4` or `4̄` of `su(4)` and `R'` the `4` of `sp(4)`.

-/

/-- Let `R` be a representation of `L` on `n` Weyl fermions and `R'` an anomaly-free
  representation of `L'` on `m` Weyl fermions. Fermions in `(R, R')`, together with `m` copies of
  fermions in `R̄` that are singlets of `L'`, are anomaly free. -/
lemma isAnomalyFree_tensorProduct_directSum_conjugate_tensorProduct_trivial
    (R : FermionRepresentation L n) {R' : FermionRepresentation L' m} (hR' : R'.IsAnomalyFree) :
    ((R.tensorProduct R').directSum
      (R.conjugate.tensorProduct (trivial L' m))).IsAnomalyFree := fun a b c => by
  rw [cubicAnomaly_directSum, cubicAnomaly_tensorProduct, cubicAnomaly_tensorProduct, hR',
    cubicAnomaly_conjugate, cubicAnomaly_trivial]
  ring

/-- Let `R` be a representation of `L` on `n` Weyl fermions and `R'` an anomaly-free
  representation of `L'` on `m` Weyl fermions. Fermions in `(R, R')`, together with `m` copies of
  fermions in `R̄` that are singlets of `L'` and `k` singlets of both, are anomaly free. An example
  is the `(4, 4) ⊕ (4̄, 1)^⊕4 ⊕ (1, 1)^⊕16` of `su(4) ⊕ sp(4)`. -/
lemma isAnomalyFree_tensorProduct_directSum_conjugate_tensorProduct_trivial_directSum_trivial
    (R : FermionRepresentation L n) {R' : FermionRepresentation L' m} (hR' : R'.IsAnomalyFree)
    (k : ℕ) :
    (((R.tensorProduct R').directSum (R.conjugate.tensorProduct (trivial L' m))).directSum
      (trivial (L × L') k)).IsAnomalyFree :=
  (isAnomalyFree_tensorProduct_directSum_conjugate_tensorProduct_trivial R hR').directSum
    (isAnomalyFree_trivial _ k)

/-- Let `R` be a representation of `L` on Weyl fermions and `R'` an anomaly-free representation
  of `L'` on Weyl fermions. Then `k` copies of vector-like fermions in `R ⊕ R̄` that are singlets
  of `L'`, together with `l` copies of fermions in `R'` that are singlets of `L`, are anomaly free.
  An example is the `(4, 1)^⊕4 ⊕ (4̄, 1)^⊕4 ⊕ (1, 4)^⊕4` of `su(4) ⊕ sp(4)`. -/
lemma isAnomalyFree_directSum_conjugate_tensorProduct_trivial_directSum_trivial_tensorProduct
    (R : FermionRepresentation L n) {R' : FermionRepresentation L' m} (hR' : R'.IsAnomalyFree)
    (k l : ℕ) :
    (((R.directSum R.conjugate).tensorProduct (trivial L' k)).directSum
      ((trivial L l).tensorProduct R')).IsAnomalyFree :=
  ((isAnomalyFree_directSum_conjugate R).tensorProduct (isAnomalyFree_trivial L' k)).directSum
    ((isAnomalyFree_trivial L l).tensorProduct hR')

/-!

## E. Faithfulness and the embedding of `su(n) ⊕ su(m)` in `su(n m)`

A representation is faithful when its Lie algebra map into `su(n)` is injective, so that only the
zero generator acts trivially on the fermions. If `R` and `R'` are faithful and both sets of
fermions are non-empty, `(R, R')` is faithful too. If `T_{a.1} ⊗ 1 + 1 ⊗ T'_{a.2}` vanishes,
then `T_{a.1}` and `T'_{a.2}` both vanish, because `T'_{a.2}` is traceless
(`Matrix.eq_zero_of_kroneckerSum_eq_zero`).

-/

/-- Let `R` and `R'` be faithful representations of the gauge algebras `L` and `L'` on non-empty
  sets of Weyl fermions. Their tensor product `(R, R')` is faithful: only the zero generator of
  `L × L'`, the direct sum of the two gauge algebras, acts trivially. -/
lemma injective_toLieHom_tensorProduct {R : FermionRepresentation L n}
    {R' : FermionRepresentation L' m} (hR : Function.Injective R.toLieHom)
    (hR' : Function.Injective R'.toLieHom) (hn : n ≠ 0) (hm : m ≠ 0) :
    Function.Injective (R.tensorProduct R').toLieHom := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  refine (injective_iff_map_eq_zero (R.tensorProduct R').toLieHom).mpr fun a ha => ?_
  have h := congrArg Subtype.val ha
  rw [val_toLieHom, ZeroMemClass.coe_zero, representationMatrix_tensorProduct,
    map_eq_zero_iff _ (AlgEquiv.injective _)] at h
  obtain ⟨h1, h2⟩ := eq_zero_of_kroneckerSum_eq_zero (R'.trace_representationMatrix a.2) h
  refine Prod.ext (hR ?_) (hR' ?_)
  · rw [Prod.fst_zero, map_zero]
    exact Subtype.ext (by rw [val_toLieHom, h1, ZeroMemClass.coe_zero])
  · rw [Prod.snd_zero, map_zero]
    exact Subtype.ext (by rw [val_toLieHom, h2, ZeroMemClass.coe_zero])

/-- The bifundamental `(n, m)`, the tensor product of the defining representations, embeds
  `su(n) ⊕ su(m)` in `su(n m)` when `n` and `m` are non-zero. For `n = 4` and `m = N` it is the
  embedding `su(4) ⊕ su(N) ⊂ su(4N)`, in which the four Pati–Salam colours and the `N` generations
  are combined into a single `su(4N)`. -/
lemma injective_toLieHom_tensorProduct_defining (hn : n ≠ 0) (hm : m ≠ 0) :
    Function.Injective ((defining n).tensorProduct (defining m)).toLieHom :=
  injective_toLieHom_tensorProduct (fun _ _ h => h) (fun _ _ h => h) hn hm

/-!

## F. Tensor products of direct sums and of singlets

Let `R₁` and `R₂` be representations of the gauge algebra `L` on `n` and `k` Weyl fermions, and
`R'` a representation of the gauge algebra `L'` on `m` Weyl fermions. The tensor product
distributes over the direct sum, `(R₁ ⊕ R₂, R') = (R₁, R') ⊕ (R₂, R')`. For example, the
`(3 ⊕ 1, 2)` of `su(3) ⊕ su(2)` is a quark doublet `(3, 2)` and a lepton doublet `(1, 2)`. Here
this is stated for the entries of the representation matrices. A fermion of `(R₁ ⊕ R₂, R')`
carries an index of `R₁` or of `R₂`, and an index of `R'`.

-/

/-- In the tensor product of a direct sum of two representations with a third one, a generator
  acts between two fermions of the first summand as in the tensor product of the first summand
  with the third representation. -/
lemma representationMatrix_directSum_tensorProduct_castAdd_castAdd (R₁ : FermionRepresentation L n)
    (R₂ : FermionRepresentation L k) (R' : FermionRepresentation L' m) (a : L × L')
    (i j : Fin n) (p q : Fin m) :
    ((R₁.directSum R₂).tensorProduct R').representationMatrix a
        (finProdFinEquiv (Fin.castAdd k i, p)) (finProdFinEquiv (Fin.castAdd k j, q)) =
      (R₁.tensorProduct R').representationMatrix a (finProdFinEquiv (i, p))
        (finProdFinEquiv (j, q)) := by
  simp only [representationMatrix_tensorProduct_apply,
    representationMatrix_directSum_castAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj]

/-- In the tensor product of a direct sum of two representations with a third one, a generator
  acts between two fermions of the second summand as in the tensor product of the second summand
  with the third representation. -/
lemma representationMatrix_directSum_tensorProduct_natAdd_natAdd (R₁ : FermionRepresentation L n)
    (R₂ : FermionRepresentation L k) (R' : FermionRepresentation L' m) (a : L × L')
    (i j : Fin k) (p q : Fin m) :
    ((R₁.directSum R₂).tensorProduct R').representationMatrix a
        (finProdFinEquiv (Fin.natAdd n i, p)) (finProdFinEquiv (Fin.natAdd n j, q)) =
      (R₂.tensorProduct R').representationMatrix a (finProdFinEquiv (i, p))
        (finProdFinEquiv (j, q)) := by
  simp only [representationMatrix_tensorProduct_apply,
    representationMatrix_directSum_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj]

/-- In the tensor product of a direct sum of two representations with a third one, no generator
  takes a fermion of the second summand to one of the first. -/
lemma representationMatrix_directSum_tensorProduct_castAdd_natAdd (R₁ : FermionRepresentation L n)
    (R₂ : FermionRepresentation L k) (R' : FermionRepresentation L' m) (a : L × L')
    (i : Fin n) (j : Fin k) (p q : Fin m) :
    ((R₁.directSum R₂).tensorProduct R').representationMatrix a
        (finProdFinEquiv (Fin.castAdd k i, p)) (finProdFinEquiv (Fin.natAdd n j, q)) = 0 := by
  have h : Fin.castAdd k i ≠ Fin.natAdd n j := finSumFinEquiv.injective.ne Sum.inl_ne_inr
  simp only [representationMatrix_tensorProduct_apply,
    representationMatrix_directSum_castAdd_natAdd, Matrix.one_apply_ne h, zero_mul, add_zero]

/-- In the tensor product of a direct sum of two representations with a third one, no generator
  takes a fermion of the first summand to one of the second. -/
lemma representationMatrix_directSum_tensorProduct_natAdd_castAdd (R₁ : FermionRepresentation L n)
    (R₂ : FermionRepresentation L k) (R' : FermionRepresentation L' m) (a : L × L')
    (i : Fin k) (j : Fin n) (p q : Fin m) :
    ((R₁.directSum R₂).tensorProduct R').representationMatrix a
        (finProdFinEquiv (Fin.natAdd n i, p)) (finProdFinEquiv (Fin.castAdd k j, q)) = 0 := by
  have h : Fin.natAdd n i ≠ Fin.castAdd k j := finSumFinEquiv.injective.ne Sum.inr_ne_inl
  simp only [representationMatrix_tensorProduct_apply,
    representationMatrix_directSum_natAdd_castAdd, Matrix.one_apply_ne h, zero_mul, add_zero]

/-- In the tensor product of a representation with `m` gauge singlets, a generator acts by its
  matrix in that representation between two fermions with the same singlet index, and by zero
  otherwise. -/
lemma representationMatrix_tensorProduct_trivial_apply (R : FermionRepresentation L n)
    (a : L × L') (i j : Fin n) (p q : Fin m) :
    (R.tensorProduct (trivial L' m)).representationMatrix a (finProdFinEquiv (i, p))
        (finProdFinEquiv (j, q)) = if p = q then R.representationMatrix a.1 i j else 0 := by
  simp only [representationMatrix_tensorProduct_apply, representationMatrix_trivial,
    Matrix.zero_apply, mul_zero, add_zero, Matrix.one_apply, mul_ite, mul_one]

/-- A generator with no component in the gauge algebra of `S` acts on the tensor product
  `(R, (R', S))` of three representations as on copies of `(R, R')`, one for each of the `k`
  fermions of `S`. -/
lemma representationMatrix_tensorProduct_tensorProduct_mk_zero_apply {L'' : Type*} [LieRing L'']
    [LieAlgebra ℝ L''] (R : FermionRepresentation L n) (R' : FermionRepresentation L' m)
    (S : FermionRepresentation L'' k) (a : L) (b : L') (i j : Fin n) (p q : Fin m)
    (f g : Fin k) :
    (R.tensorProduct (R'.tensorProduct S)).representationMatrix (a, b, 0)
        (finProdFinEquiv (i, finProdFinEquiv (p, f)))
        (finProdFinEquiv (j, finProdFinEquiv (q, g))) =
      if f = g then (R.tensorProduct R').representationMatrix (a, b) (finProdFinEquiv (i, p))
        (finProdFinEquiv (j, q)) else 0 := by
  simp only [representationMatrix_tensorProduct_apply, representationMatrix_zero,
    Matrix.zero_apply, mul_zero, add_zero, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  split_ifs <;> simp_all

end FermionRepresentation
