/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.ExtendByZero
public import PhyslibFrontier.QFT.FermionRepresentation.ActsTriviallyOn
public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Acting on some of the fermions only

## i. Overview

Let a gauge algebra `L` act on `m` left-handed Weyl fermions by a representation `R`. Choose `m` of
the `n` fermions of a larger set, by an injective map `e` from `Fin m` to `Fin n`. Then `L` also
acts on all `n` fermions. The fermion `e a` is acted on as the fermion `a` was. Every other
fermion is a gauge singlet. A generator acts by the extension by zero, `Matrix.extendByZero`, of
its `m × m` matrix. This is the `n × n` matrix with the entries of the `m × m` matrix between the
fermions `e a` and `e b`, and zeros elsewhere. An example is an `su(2)` acting as a
doublet on the right-handed neutrinos of two of the three generations.

## ii. Key results

- `FermionRepresentation.extend` : the action of `L` on `n` fermions, through `R`, on the fermions
  `e a`.
- `FermionRepresentation.representationMatrix_extend_apply_apply` : its representation matrices
  between the fermions `e a`.
- `FermionRepresentation.cubicAnomaly_extend` : its cubic anomaly is that of `R`.

## iii. Table of contents

- A. The action on the chosen fermions
- B. The cubic anomaly

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where representations of a semisimple algebra are built from those of
  its simple ideals, with singlets added to make up the number of fermions,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

public section

namespace FermionRepresentation

open Matrix

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n m : ℕ}

/-!

## A. The action on the chosen fermions

-/

/-- The representation `R` of a gauge algebra on `m` Weyl fermions, made to act on `n` fermions
  through the injective map `e`. The fermion `e a` is acted on as the fermion `a` was in `R`, and
  every other fermion is a gauge singlet. A generator acts by the extension by zero of its
  representation matrix in `R`. -/
noncomputable def extend (R : FermionRepresentation L m) (e : Fin m ↪ Fin n) :
    FermionRepresentation L n where
  toLieHom :=
    { toFun a := SULieAlgebra.ofMatrix (extendByZero e (R.representationMatrix a))
        (by rw [star_eq_conjTranspose, conjTranspose_extendByZero, ← star_eq_conjTranspose,
          star_representationMatrix])
        (by rw [trace_extendByZero, trace_representationMatrix])
      map_add' a b := Subtype.ext (by
        simp only [representationMatrix_add, SULieAlgebra.val_ofMatrix, Submodule.coe_add,
          extendByZero_add])
      map_smul' r a := Subtype.ext (by
        simp only [representationMatrix_smul, SULieAlgebra.val_ofMatrix, RingHom.id_apply,
          Submodule.coe_smul_of_tower]
        rw [← Complex.coe_smul, ← Complex.coe_smul, extendByZero_smul])
      map_lie' {a b} := Subtype.ext (by
        simp only [representationMatrix_lie, SULieAlgebra.val_ofMatrix, SULieAlgebra.val_bracket,
          extendByZero_smul, extendByZero_sub, extendByZero_mul]) }

/-- In a representation extended to further fermions, a generator acts by the extension by zero of
  its representation matrix in the original representation. -/
private lemma representationMatrix_extend (R : FermionRepresentation L m) (e : Fin m ↪ Fin n)
    (a : L) :
    (R.extend e).representationMatrix a = extendByZero e (R.representationMatrix a) := rfl

/-- In a representation extended to further fermions, a generator acts between two of the fermions
  chosen by the injective map as it did between the corresponding fermions before. -/
@[simp]
lemma representationMatrix_extend_apply_apply (R : FermionRepresentation L m) (e : Fin m ↪ Fin n)
    (a : L) (i j : Fin m) :
    (R.extend e).representationMatrix a (e i) (e j) = R.representationMatrix a i j := by
  rw [representationMatrix_extend, extendByZero_apply_apply]

/-- In a representation extended to further fermions, no generator acts on a fermion outside the
  fermions chosen by the injective map. -/
lemma representationMatrix_extend_eq_zero_of_notMem_range_left (R : FermionRepresentation L m)
    (e : Fin m ↪ Fin n) (a : L) {i : Fin n} (hi : i ∉ Set.range e) (j : Fin n) :
    (R.extend e).representationMatrix a i j = 0 := by
  rw [representationMatrix_extend, extendByZero_apply_eq_zero_of_notMem_range_left e _ hi j]

/-- In a representation extended to further fermions, no generator takes a fermion to one outside
  the fermions chosen by the injective map. -/
lemma representationMatrix_extend_eq_zero_of_notMem_range_right (R : FermionRepresentation L m)
    (e : Fin m ↪ Fin n) (a : L) (i : Fin n) {j : Fin n} (hj : j ∉ Set.range e) :
    (R.extend e).representationMatrix a i j = 0 := by
  rw [representationMatrix_extend, extendByZero_apply_eq_zero_of_notMem_range_right e _ i hj]

/-- The representation matrix of a gauge algebra acting trivially on the fermions chosen by an
  injective map, times that of a gauge algebra acting only on those fermions, is zero. -/
lemma representationMatrix_mul_representationMatrix_extend_eq_zero {L' : Type*} [LieRing L']
    [LieAlgebra ℝ L']
    (R : FermionRepresentation L' n) (S : FermionRepresentation L m) (e : Fin m ↪ Fin n)
    (hR : R.ActsTriviallyOn (Set.range e)) (a : L') (b : L) :
    R.representationMatrix a * (S.extend e).representationMatrix b = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ Set.range e
  · rw [hR.representationMatrix_eq_zero_of_mem_right a i hl, zero_mul]
  · rw [representationMatrix_extend_eq_zero_of_notMem_range_left S e b hl, mul_zero]

/-- The representation matrix of a gauge algebra acting only on the fermions chosen by an injective
  map, times that of a gauge algebra acting trivially on those fermions, is zero. -/
lemma representationMatrix_extend_mul_representationMatrix_eq_zero {L' : Type*} [LieRing L']
    [LieAlgebra ℝ L']
    (R : FermionRepresentation L' n) (S : FermionRepresentation L m) (e : Fin m ↪ Fin n)
    (hR : R.ActsTriviallyOn (Set.range e)) (a : L') (b : L) :
    (S.extend e).representationMatrix b * R.representationMatrix a = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ Set.range e
  · rw [hR a l hl j, mul_zero]
  · rw [representationMatrix_extend_eq_zero_of_notMem_range_right S e b i hl, zero_mul]

/-- The representation matrices of a gauge algebra acting only on the fermions chosen by an
  injective map commute with those of a gauge algebra acting trivially on these fermions. -/
lemma commute_representationMatrix_representationMatrix_extend {L' : Type*} [LieRing L']
    [LieAlgebra ℝ L']
    (R : FermionRepresentation L' n) (S : FermionRepresentation L m) (e : Fin m ↪ Fin n)
    (hR : R.ActsTriviallyOn (Set.range e)) (a : L') (b : L) :
    Commute (R.representationMatrix a) ((S.extend e).representationMatrix b) :=
  (representationMatrix_mul_representationMatrix_extend_eq_zero R S e hR a b).trans
    (representationMatrix_extend_mul_representationMatrix_eq_zero R S e hR a b).symm

/-!

## B. The cubic anomaly

-/

/-- A gauge action extended to further fermions, which are gauge singlets, keeps its cubic
  anomaly. -/
@[simp]
lemma cubicAnomaly_extend (R : FermionRepresentation L m) (e : Fin m ↪ Fin n) (a b c : L) :
    (R.extend e).cubicAnomaly a b c = R.cubicAnomaly a b c := by
  simp only [cubicAnomaly, representationMatrix_extend, ← extendByZero_mul, ← extendByZero_add,
    trace_extendByZero]

end FermionRepresentation
