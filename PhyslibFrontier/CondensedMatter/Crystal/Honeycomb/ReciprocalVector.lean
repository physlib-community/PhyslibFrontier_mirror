/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.Basic
/-!

# The reciprocal primitive vectors of graphene

## i. Overview

The reciprocal lattice of graphene is the reciprocal lattice of its triangular Bravais lattice.
With the carbon-carbon distance `a`, its reciprocal primitive vectors are `b₁ = (2π/3a)(1, √3)`
and `b₂ = (2π/3a)(1, -√3)`. They are those of Eq. (2) of Castro Neto et al.

Each reciprocal primitive vector has scalar product `2π` with one primitive vector and `0` with
the other. Since the honeycomb lattice fills the plane, every
reciprocal lattice vector is an integer combination of `b₁` and `b₂`.

## ii. Key results

- `Crystal.Embedding.honeycombReciprocalVector` : the reciprocal primitive vectors `b₁` and `b₂`
  of graphene.
- `Crystal.Embedding.isReciprocalBasis_honeycomb` : they are reciprocal to the primitive vectors
  of Eq. (1).
- `Crystal.Embedding.mem_reciprocalLattice_honeycomb_iff` : the reciprocal lattice of graphene
  consists of the integer combinations of `b₁` and `b₂`.
- `Crystal.Embedding.sum_zsmul_honeycombReciprocalVector` : these integer combinations in the
  coordinates of the plane.

## iii. Table of contents

- A. The reciprocal primitive vectors
- B. The reciprocal lattice of graphene

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (2) (the reciprocal primitive vectors of graphene),
  <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open scoped Real RealInnerProductSpace

/-! ## A. The reciprocal primitive vectors -/

/-- The reciprocal primitive vectors of graphene with the carbon-carbon distance `a`. The first is
`b₁ = (2π/3a)(1, √3)` and the second is `b₂ = (2π/3a)(1, -√3)`, those of Eq. (2) of Castro Neto
et al. -/
noncomputable def honeycombReciprocalVector (a : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2 * π / (3 * a), 2 * π / (3 * a) * √3], !₂[2 * π / (3 * a), -(2 * π / (3 * a) * √3)]]

variable {a : ℝ}

/-- With the carbon-carbon distance `a`, the reciprocal primitive vector `b₁` is
`(2π/3a)(1, √3)`. -/
@[simp] lemma honeycombReciprocalVector_zero :
    honeycombReciprocalVector a 0 = !₂[2 * π / (3 * a), 2 * π / (3 * a) * √3] := rfl

/-- With the carbon-carbon distance `a`, the reciprocal primitive vector `b₂` is
`(2π/3a)(1, -√3)`. -/
@[simp] lemma honeycombReciprocalVector_one :
    honeycombReciprocalVector a 1 = !₂[2 * π / (3 * a), -(2 * π / (3 * a) * √3)] := rfl

/-- The vectors `b₁` and `b₂` are the reciprocal primitive vectors of the honeycomb lattice. -/
lemma isReciprocalBasis_honeycomb (ha : a ≠ 0) :
    (honeycomb a).IsReciprocalBasis (Pi.basisFun ℤ (Fin 2)) (honeycombReciprocalVector a) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [isReciprocalBasis_iff]
  intro i j
  rw [vector_honeycomb_basisFun]
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two] <;> field_simp <;> rw [h3] <;> ring

/-! ## B. The reciprocal lattice of graphene -/

/-- The reciprocal lattice vectors of graphene are exactly the integer combinations of its
reciprocal primitive vectors `b₁` and `b₂`. -/
lemma mem_reciprocalLattice_honeycomb_iff (ha : a ≠ 0) {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ (honeycomb a).reciprocalLattice ↔
      ∃ m : Fin 2 → ℤ, k = ∑ i, m i • honeycombReciprocalVector a i :=
  (isReciprocalBasis_honeycomb ha).mem_reciprocalLattice_iff_exists_sum
    (isSpaceFilling_honeycomb ha)

/-- With the carbon-carbon distance `a`, the integer combination of `b₁` and `b₂` with integer
coordinates `m` is the wave vector `(2π/3a)(m 0 + m 1, √3 (m 0 - m 1))`. -/
lemma sum_zsmul_honeycombReciprocalVector (m : Fin 2 → ℤ) :
    ∑ i, m i • honeycombReciprocalVector a i =
      !₂[2 * π / (3 * a) * (m 0 + m 1), 2 * π / (3 * a) * √3 * (m 0 - m 1)] := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ] <;> ring

/-- A displacement is a translation of the honeycomb lattice exactly when its scalar products
with both reciprocal primitive vectors are integer multiples of `2π`. -/
lemma mem_range_vector_honeycomb_iff (ha : a ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Set.range (honeycomb a).vector ↔
      ∀ i, ∃ m : ℤ, ⟪honeycombReciprocalVector a i, x⟫ = 2 * π * m :=
  (isReciprocalBasis_honeycomb ha).mem_range_vector_iff (isSpaceFilling_honeycomb ha)

/-- The reciprocal primitive vectors of graphene form a real basis of the plane. -/
lemma exists_basis_honeycombReciprocalVector (ha : a ≠ 0) :
    ∃ A : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ i, A i = honeycombReciprocalVector a i :=
  (isReciprocalBasis_honeycomb ha).exists_basis (isSpaceFilling_honeycomb ha)

end Physlib.CondensedMatter.Crystal.Embedding
