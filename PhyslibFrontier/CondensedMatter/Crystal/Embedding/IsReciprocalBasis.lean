/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.ReciprocalLattice
/-!

# Reciprocal primitive vectors of a crystal

## i. Overview

The primitive vectors of a crystal in space are the vectors of a basis of its translations. Each
primitive vector has a reciprocal primitive vector. Their inner product is `2π`. The inner product
of a reciprocal primitive vector with every other primitive vector is `0`. For graphene, the
primitive vectors are those of Eq. (1) of Castro Neto et al., and the reciprocal primitive vectors
are those of Eq. (2).

Reciprocal primitive vectors are wave vectors in the reciprocal lattice, and so are their integer
combinations. If the crystal fills the space, every wave vector in the reciprocal lattice is such
a combination.

## ii. Key results

- `Crystal.Embedding.IsReciprocalBasis` : the property of a family of wave vectors of being
  reciprocal primitive vectors of the crystal.
- `Crystal.Embedding.IsReciprocalBasis.sum_zsmul_mem_reciprocalLattice` : integer combinations of
  reciprocal primitive vectors are in the reciprocal lattice.
- `Crystal.Embedding.IsReciprocalBasis.mem_reciprocalLattice_iff_exists_sum` : the reciprocal
  lattice of a space-filling crystal consists of the integer combinations of its reciprocal
  primitive vectors.
- `Crystal.Embedding.isReciprocalBasis_ofVectors_iff` : the reciprocal primitive vectors of a
  Bravais lattice, in terms of its primitive vectors.

## iii. Table of contents

- A. Reciprocal primitive vectors
- B. Generating the reciprocal lattice
- C. Bravais lattices

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eqs. (1) and (2) (the primitive vectors of graphene and
  its reciprocal primitive vectors), <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>.
  [ref: castro_neto_graphene_2009]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 5 (the primitive vectors of the
  reciprocal lattice). [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open scoped Real RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)
  {ι : Type*} {B : Module.Basis ι ℤ G} {b : ι → E}

/-! ## A. Reciprocal primitive vectors -/

/-- The property of a family of wave vectors of being reciprocal primitive vectors of a crystal in
space. The primitive vectors of the crystal are the vectors of the translations in a chosen basis
of its translations. The inner product of each reciprocal primitive vector with the primitive
vector of the same index is `2π`, and its inner product with every other primitive vector
is `0`. -/
structure IsReciprocalBasis (B : Module.Basis ι ℤ G) (b : ι → E) : Prop where
  /-- The inner product of a reciprocal primitive vector with the primitive vector of the same
  index is `2π`. -/
  inner_vector_basis_self (i : ι) : ⟪b i, R.vector (B i)⟫ = 2 * π
  /-- The inner product of a reciprocal primitive vector with a primitive vector of another index
  is `0`. -/
  inner_vector_basis_of_ne {i j : ι} (h : i ≠ j) : ⟪b i, R.vector (B j)⟫ = 0

variable {R}

/-- Wave vectors are reciprocal primitive vectors exactly when the inner product of each with the
primitive vector of the same index is `2π` and with every other primitive vector is `0`. -/
lemma isReciprocalBasis_iff [DecidableEq ι] :
    R.IsReciprocalBasis B b ↔ ∀ i j, ⟪b i, R.vector (B j)⟫ = if i = j then 2 * π else 0 := by
  refine ⟨fun hb i j => ?_, fun hb => ⟨fun i => by simp [hb], fun h => by simp [hb, h]⟩⟩
  split_ifs with h
  · exact h ▸ hb.inner_vector_basis_self i
  · exact hb.inner_vector_basis_of_ne h

/-! ## B. Generating the reciprocal lattice -/

/-- Every reciprocal primitive vector is in the reciprocal lattice. -/
lemma IsReciprocalBasis.mem_reciprocalLattice (hb : R.IsReciprocalBasis B b) (i : ι) :
    b i ∈ R.reciprocalLattice := by
  classical
  exact (R.mem_reciprocalLattice_iff_of_basis B).2 fun j =>
    ⟨if i = j then 1 else 0, by rw [isReciprocalBasis_iff.1 hb]; split_ifs <;> simp⟩

variable [Fintype ι]

/-- The inner product of an integer combination of reciprocal primitive vectors with a primitive
vector of the crystal is `2π` times the coefficient of the reciprocal primitive vector of the same
index. -/
lemma IsReciprocalBasis.inner_sum_zsmul_vector_basis (hb : R.IsReciprocalBasis B b) (m : ι → ℤ)
    (j : ι) : ⟪∑ i, m i • b i, R.vector (B j)⟫ = 2 * π * m j := by
  classical
  simp [sum_inner, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, isReciprocalBasis_iff.1 hb,
    mul_comm]

/-- Every integer combination of reciprocal primitive vectors is in the reciprocal lattice. -/
lemma IsReciprocalBasis.sum_zsmul_mem_reciprocalLattice (hb : R.IsReciprocalBasis B b)
    (m : ι → ℤ) : ∑ i, m i • b i ∈ R.reciprocalLattice :=
  (R.mem_reciprocalLattice_iff_of_basis B).2 fun j => ⟨m j, hb.inner_sum_zsmul_vector_basis m j⟩

/-- The reciprocal lattice of a space-filling crystal consists of the integer combinations of its
reciprocal primitive vectors. -/
lemma IsReciprocalBasis.mem_reciprocalLattice_iff_exists_sum (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) {k : E} :
    k ∈ R.reciprocalLattice ↔ ∃ m : ι → ℤ, k = ∑ i, m i • b i := by
  refine ⟨fun hk => ?_, ?_⟩
  · choose m hm using (R.mem_reciprocalLattice_iff_of_basis B).1 hk
    refine ⟨m, sub_eq_zero.1 ?_⟩
    have hspan := (R.isSpaceFilling_iff B.addSubgroupClosure_range_eq_top).1 h
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    refine Submodule.span_induction (p := fun y _ => ⟪k - ∑ i, m i • b i, y⟫ = 0) ?_ ?_ ?_ ?_
      (hspan ▸ Submodule.mem_top (x := k - ∑ i, m i • b i))
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [inner_sub_left, hm j, hb.inner_sum_zsmul_vector_basis m j, sub_self]
    · exact inner_zero_right _
    · intro y z _ _ hy hz
      rw [inner_add_right, hy, hz, add_zero]
    · intro c y _ hy
      rw [real_inner_smul_right, hy, mul_zero]
  · rintro ⟨m, rfl⟩
    exact hb.sum_zsmul_mem_reciprocalLattice m

/-! ## C. Bravais lattices -/

/-- Wave vectors `b i` are reciprocal primitive vectors of the Bravais lattice with primitive
vectors `v j` exactly when the inner product of `b i` with `v j` is `2π` for `i = j` and `0`
otherwise. -/
lemma isReciprocalBasis_ofVectors_iff {d : ℕ} {v b : Fin d → E} :
    (ofVectors v).IsReciprocalBasis (Pi.basisFun ℤ (Fin d)) b ↔
      ∀ i j, ⟪b i, v j⟫ = if i = j then 2 * π else 0 := by
  simp_rw [isReciprocalBasis_iff, vector_ofVectors_basisFun]

end Physlib.CondensedMatter.Crystal.Embedding
