/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.ReciprocalLattice
/-!

# Reciprocal primitive vectors of a crystal

## i. Overview

The primitive vectors of a crystal in space are the vectors of a basis of its translations.
For linearly independent primitive vectors, each primitive vector has a reciprocal
primitive vector. Their inner product is `2π`. The inner product
of a reciprocal primitive vector with every other primitive vector is `0`. For graphene, the
primitive vectors are those of Eq. (1) of Castro Neto et al., and the reciprocal primitive vectors
are those of Eq. (2).

Reciprocal primitive vectors are wave vectors in the reciprocal lattice, and so are their integer
combinations. If the crystal fills the space, every wave vector in the reciprocal lattice is such
a combination. In this case the reciprocal primitive vectors are unique for a fixed choice of
primitive vectors. Taking the reciprocal lattice again recovers the translation vectors.

## ii. Key results

- `Crystal.Embedding.IsReciprocalBasis` : the property of a family of wave vectors of being
  reciprocal primitive vectors of the crystal.
- `Crystal.Embedding.exists_isReciprocalBasis_iff` : the criterion for existence of reciprocal
  primitive vectors.
- `Crystal.Embedding.IsReciprocalBasis.mem_range_vector_iff_forall_mem_reciprocalLattice` :
  double reciprocity for a space-filling crystal with reciprocal primitive vectors.
- `Crystal.Embedding.IsReciprocalBasis.sum_zsmul_mem_reciprocalLattice` : integer combinations of
  reciprocal primitive vectors are in the reciprocal lattice.
- `Crystal.Embedding.IsReciprocalBasis.mem_reciprocalLattice_iff_exists_sum` : the reciprocal
  lattice of a space-filling crystal consists of the integer combinations of its reciprocal
  primitive vectors.
- `Crystal.Embedding.isReciprocalBasis_ofVectors_iff` : the reciprocal primitive vectors of a
  Bravais lattice, in terms of its primitive vectors.

## iii. Table of contents

- A. Reciprocal primitive vectors
- B. Existence and independence
- C. Dual coordinates
- D. Generating the reciprocal lattice
- E. Bravais lattices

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

/-! ## B. Existence and independence -/

section

variable [Fintype ι]

/-- The reciprocal primitive vectors are linearly independent over the reals. -/
lemma IsReciprocalBasis.linearIndependent (hb : R.IsReciprocalBasis B b) :
    LinearIndependent ℝ b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun f hf j => ?_
  have hj := congrArg (fun x => ⟪x, R.vector (B j)⟫) hf
  simpa [sum_inner, real_inner_smul_left, isReciprocalBasis_iff.1 hb, Real.pi_ne_zero] using hj

/-- Primitive vectors admitting reciprocal primitive vectors are linearly independent over
the reals. -/
lemma IsReciprocalBasis.linearIndependent_vector (hb : R.IsReciprocalBasis B b) :
    LinearIndependent ℝ (R.vector ∘ B) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun f hf j => ?_
  have hj := congrArg (fun x => ⟪b j, x⟫) hf
  simpa [inner_sum, real_inner_smul_right, isReciprocalBasis_iff.1 hb, Real.pi_ne_zero] using hj

/-- Reciprocal primitive vectors exist exactly when the primitive vectors are linearly
independent over the reals. -/
lemma exists_isReciprocalBasis_iff :
    (∃ b, R.IsReciprocalBasis B b) ↔ LinearIndependent ℝ (R.vector ∘ B) := by
  classical
  refine ⟨fun ⟨_, hb⟩ => hb.linearIndependent_vector, fun h => ?_⟩
  let S := Submodule.span ℝ (Set.range (R.vector ∘ B))
  let A : Module.Basis ι ℝ S := Module.Basis.span h
  let := A.finiteDimensional_of_finite
  let d (i : ι) := (InnerProductSpace.toDual ℝ S).symm (A.coord i).toContinuousLinearMap
  refine ⟨fun i => (2 * π) • (d i : E), isReciprocalBasis_iff.2 fun i j => ?_⟩
  have hj : R.vector (B j) = (A j : E) := (Module.Basis.coe_span_apply h j).symm
  rw [real_inner_smul_left, hj, ← S.coe_inner]
  simp [d, InnerProductSpace.toDual_symm_apply, Module.Basis.coord_apply,
    Finsupp.single_apply]

/-! ## C. Dual coordinates -/

/-- The primitive vectors of a space-filling crystal with reciprocal primitive vectors
form a real basis of the ambient space. -/
lemma IsReciprocalBasis.exists_basis_vector (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) : ∃ A : Module.Basis ι ℝ E, ∀ i, A i = R.vector (B i) := by
  have hs := (R.isSpaceFilling_iff B.addSubgroupClosure_range_eq_top).1 h
  rw [← Set.range_comp] at hs
  exact ⟨Module.Basis.mk hb.linearIndependent_vector hs.ge, fun _ => by simp⟩

/-- For a space-filling crystal, the coordinates of a displacement in the primitive basis
are its scalar products with the reciprocal primitive vectors divided by `2π`. -/
lemma IsReciprocalBasis.sum_inner_smul_vector_basis (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) (x : E) :
    ∑ i, (⟪b i, x⟫ / (2 * π)) • R.vector (B i) = x := by
  classical
  obtain ⟨A, hA⟩ := hb.exists_basis_vector h
  have hc (i : ι) : ⟪b i, x⟫ = A.repr x i * (2 * π) := by
    conv_lhs => rw [← A.sum_repr x]
    simp [inner_sum, real_inner_smul_right, hA, isReciprocalBasis_iff.1 hb]
  simp_rw [hc, mul_div_cancel_right₀ _ (show 2 * π ≠ 0 by positivity), ← hA]
  exact A.sum_repr x

/-- Scalar products with the primitive vectors determine a wave vector in a space-filling
crystal with reciprocal primitive vectors. -/
lemma IsReciprocalBasis.eq_of_inner_vector_basis_eq (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) {k q : E}
    (he : ∀ i, ⟪k, R.vector (B i)⟫ = ⟪q, R.vector (B i)⟫) : k = q := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  conv_lhs => rhs; rw [← hb.sum_inner_smul_vector_basis h (k - q)]
  simp [inner_sum, real_inner_smul_right, inner_sub_left, he]

/-- For a space-filling crystal, any two families of reciprocal primitive vectors for the same
translation basis coincide. -/
lemma IsReciprocalBasis.unique (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling)
    {c : ι → E} (hc : R.IsReciprocalBasis B c) : b = c := by
  classical
  funext i
  apply hb.eq_of_inner_vector_basis_eq h
  simp [isReciprocalBasis_iff.1 hb, isReciprocalBasis_iff.1 hc]

/-- For a space-filling crystal, the coordinates of a wave vector in the reciprocal basis
are its scalar products with the primitive vectors divided by `2π`. -/
lemma IsReciprocalBasis.sum_inner_vector_basis_smul (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) (k : E) :
    ∑ i, (⟪k, R.vector (B i)⟫ / (2 * π)) • b i = k := by
  classical
  apply hb.eq_of_inner_vector_basis_eq h
  intro j
  simp [sum_inner, real_inner_smul_left, isReciprocalBasis_iff.1 hb, Real.pi_ne_zero]

/-- The reciprocal primitive vectors of a space-filling crystal form a real basis of
wave-vector space. -/
lemma IsReciprocalBasis.exists_basis (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling) :
    ∃ A : Module.Basis ι ℝ E, ∀ i, A i = b i := by
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    intro k _
    rw [← hb.sum_inner_vector_basis_smul h k]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨Module.Basis.mk hb.linearIndependent hs, fun _ => Module.Basis.mk_apply ..⟩

end

/-! ## D. Generating the reciprocal lattice -/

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
    refine ⟨m, hb.eq_of_inner_vector_basis_eq h fun j => ?_⟩
    rw [hm j, hb.inner_sum_zsmul_vector_basis]
  · rintro ⟨m, rfl⟩
    exact hb.sum_zsmul_mem_reciprocalLattice m

/-- In a space-filling crystal, every wave vector has a reciprocal lattice point at a distance
no greater than half the sum of the lengths of the reciprocal primitive vectors. -/
lemma IsReciprocalBasis.exists_mem_reciprocalLattice_norm_sub_le
    (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling) (k : E) :
    ∃ g ∈ R.reciprocalLattice, ‖k - g‖ ≤ (∑ i, ‖b i‖) / 2 := by
  let c (i : ι) := ⟪k, R.vector (B i)⟫ / (2 * π)
  let m (i : ι) := round (c i)
  refine ⟨_, hb.sum_zsmul_mem_reciprocalLattice m, ?_⟩
  have he : ∑ i, c i • b i = k := hb.sum_inner_vector_basis_smul h k
  calc
    _ = ‖∑ i, (c i - (m i : ℝ)) • b i‖ := by
      simp only [sub_smul, Finset.sum_sub_distrib, he, Int.cast_smul_eq_zsmul]
    _ ≤ ∑ i, ‖(c i - (m i : ℝ)) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [m] using abs_sub_round (c i)) (norm_nonneg _)
    _ = _ := Finset.sum_div .. |>.symm

/-- A displacement is a translation vector exactly when its scalar product with each
reciprocal primitive vector is an integer multiple of `2π` in a space-filling crystal. -/
lemma IsReciprocalBasis.mem_range_vector_iff (hb : R.IsReciprocalBasis B b)
    (h : R.IsSpaceFilling) {x : E} :
    x ∈ Set.range R.vector ↔ ∀ i, ∃ m : ℤ, ⟪b i, x⟫ = 2 * π * m := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact hb.mem_reciprocalLattice i a
  · intro hx
    choose m hm using hx
    refine ⟨∑ i, m i • B i, ?_⟩
    have he := hb.sum_inner_smul_vector_basis h x
    simp_rw [hm, mul_div_cancel_left₀ _ (show 2 * π ≠ 0 by positivity)] at he
    simpa [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] using he

/-- The reciprocal of the reciprocal lattice of a space-filling crystal with reciprocal
primitive vectors is its lattice of translation vectors. -/
lemma IsReciprocalBasis.mem_range_vector_iff_forall_mem_reciprocalLattice
    (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling) {x : E} :
    x ∈ Set.range R.vector ↔ ∀ k ∈ R.reciprocalLattice, ∃ m : ℤ, ⟪k, x⟫ = 2 * π * m := by
  constructor
  · rintro ⟨a, rfl⟩ k hk
    exact hk a
  · exact fun hx => (hb.mem_range_vector_iff h).2 fun i => hx _ (hb.mem_reciprocalLattice i)

/-! ## E. Bravais lattices -/

/-- Wave vectors `b i` are reciprocal primitive vectors of the Bravais lattice with primitive
vectors `v j` exactly when the inner product of `b i` with `v j` is `2π` for `i = j` and `0`
otherwise. -/
lemma isReciprocalBasis_ofVectors_iff {d : ℕ} {v b : Fin d → E} :
    (ofVectors v).IsReciprocalBasis (Pi.basisFun ℤ (Fin d)) b ↔
      ∀ i j, ⟪b i, v j⟫ = if i = j then 2 * π else 0 := by
  simp_rw [isReciprocalBasis_iff, vector_ofVectors_basisFun]

end Physlib.CondensedMatter.Crystal.Embedding
