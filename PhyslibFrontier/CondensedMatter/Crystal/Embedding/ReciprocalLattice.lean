/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!

# The reciprocal lattice of a crystal

## i. Overview

A crystal in space repeats under its translations. A plane wave with wave vector `k` has the value
`exp (I * ⟪k, r⟫)` at the position `r`. The reciprocal lattice of the crystal consists of the wave
vectors whose plane waves repeat in the same way as the crystal. Equivalently, the inner product
of such a wave vector with the vector of every translation is an integer multiple of `2π`.

The reciprocal lattice depends only on the vectors of the translations. It does not depend on
where the sites sit within a unit cell. The honeycomb lattice of graphene, with two atoms per
cell, therefore has the same reciprocal lattice as its triangular Bravais lattice.

The primitive vectors of the crystal are the vectors of a basis of its translations. It is enough
to test a wave vector on them.

A plane wave picks up the phase `exp (I * ⟪k, R.vector a⟫)` under the translation `a` of the
crystal with embedding `R`. Wave vectors that differ by a reciprocal lattice vector give the same
phase for every translation. This is the origin of the Brillouin zone.

## ii. Key results

- `Crystal.Embedding.reciprocalLattice` : the wave vectors whose inner product with the vector of
  every translation is an integer multiple of `2π`.
- `Crystal.Embedding.mem_reciprocalLattice_iff_exp_position_vadd` : a wave vector is in the
  reciprocal lattice exactly when its plane wave has the periodicity of the crystal.
- `Crystal.Embedding.mem_reciprocalLattice_iff_of_basis` : membership can be tested on the
  primitive vectors.
- `Crystal.Embedding.mem_reciprocalLattice_ofVectors_iff` : the same test for a Bravais lattice.
- `Crystal.Embedding.mem_reciprocalLattice_ofVectors_const_iff` : the reciprocal lattice of a chain
  of sites with spacing `a` consists of the integer multiples of `2π / a`.

## iii. Table of contents

- A. The reciprocal lattice
- B. Plane waves with the periodicity of the crystal
- C. Testing on primitive vectors
- D. Bravais lattices

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A (the honeycomb lattice of graphene, its triangular Bravais
  lattice and its reciprocal lattice), <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>.
  [ref: castro_neto_graphene_2009]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 5 (the reciprocal lattice).
  [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open Complex
open scoped Real RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-! ## A. The reciprocal lattice -/

/-- The reciprocal lattice of a crystal in space. It consists of the wave vectors whose inner
product with the vector of every translation is an integer multiple of `2π`. -/
def reciprocalLattice : AddSubgroup E where
  carrier := {k | ∀ a : G, ∃ m : ℤ, ⟪k, R.vector a⟫ = 2 * π * m}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hk hk' a := by
    obtain ⟨m, hm⟩ := hk a
    obtain ⟨m', hm'⟩ := hk' a
    exact ⟨m + m', by rw [inner_add_left, hm, hm']; push_cast; ring⟩
  neg_mem' hk a := by
    obtain ⟨m, hm⟩ := hk a
    exact ⟨-m, by rw [inner_neg_left, hm]; push_cast; ring⟩

/-- A wave vector is in the reciprocal lattice exactly when its inner product with the vector of
every translation is an integer multiple of `2π`. -/
lemma mem_reciprocalLattice_iff {k : E} :
    k ∈ R.reciprocalLattice ↔ ∀ a : G, ∃ m : ℤ, ⟪k, R.vector a⟫ = 2 * π * m := Iff.rfl

/-! ## B. Plane waves with the periodicity of the crystal -/

/-- A wave vector is in the reciprocal lattice exactly when its plane wave returns to its value
after every translation of the crystal. -/
lemma mem_reciprocalLattice_iff_exp_eq_one {k : E} :
    k ∈ R.reciprocalLattice ↔ ∀ a : G, exp (I * ⟪k, R.vector a⟫) = 1 := by
  refine forall_congr' fun a => ?_
  rw [exp_eq_one_iff]
  refine exists_congr fun m => ?_
  rw [show (m : ℂ) * (2 * π * I) = I * ((2 * π * m : ℝ) : ℂ) by push_cast; ring,
    mul_right_inj' I_ne_zero, ofReal_inj]

/-- The limit of a sequence of reciprocal lattice vectors is again in the reciprocal lattice. -/
lemma isClosed_reciprocalLattice : IsClosed (R.reciprocalLattice : Set E) := by
  have h : (R.reciprocalLattice : Set E) = {k | ∀ a : G, exp (I * ⟪k, R.vector a⟫) = 1} :=
    Set.ext fun _ => R.mem_reciprocalLattice_iff_exp_eq_one
  rw [h, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const

/-- A wave vector is in the reciprocal lattice exactly when its plane wave has the periodicity of
the crystal, taking the same value at a site and at each of its translates. -/
lemma mem_reciprocalLattice_iff_exp_position_vadd {k : E} :
    k ∈ R.reciprocalLattice ↔ ∀ (a : G) (x : C.Site),
      exp (I * ⟪k, R.position (a +ᵥ x)⟫) = exp (I * ⟪k, R.position x⟫) := by
  have h (a : G) (x : C.Site) : exp (I * ⟪k, R.position (a +ᵥ x)⟫) =
      exp (I * ⟪k, R.vector a⟫) * exp (I * ⟪k, R.position x⟫) := by
    rw [position_vadd, inner_add_right, ofReal_add, mul_add, exp_add]
  rw [mem_reciprocalLattice_iff_exp_eq_one]
  refine ⟨fun hk a x => by rw [h, hk a, one_mul], fun hk a => ?_⟩
  obtain ⟨x⟩ : Nonempty C.Site := inferInstance
  exact mul_right_cancel₀ (exp_ne_zero _) ((h a x).symm.trans ((hk a x).trans (one_mul _).symm))

/-! ## C. Testing on primitive vectors -/

/-- A wave vector is in the reciprocal lattice exactly when its inner product with the vector of
each translation in a generating set is an integer multiple of `2π`. -/
lemma mem_reciprocalLattice_iff_of_closure {S : Set G} (hS : AddSubgroup.closure S = ⊤) {k : E} :
    k ∈ R.reciprocalLattice ↔ ∀ a ∈ S, ∃ m : ℤ, ⟪k, R.vector a⟫ = 2 * π * m := by
  refine ⟨fun hk a _ => hk a, fun hk a => ?_⟩
  induction hS ▸ AddSubgroup.mem_top a using AddSubgroup.closure_induction with
  | mem a ha => exact hk a ha
  | zero => exact ⟨0, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := ha'
    exact ⟨m + m', by rw [map_add, inner_add_right, hm, hm']; push_cast; ring⟩
  | neg a _ ha =>
    obtain ⟨m, hm⟩ := ha
    exact ⟨-m, by rw [map_neg, inner_neg_right, hm]; push_cast; ring⟩

/-- A wave vector is in the reciprocal lattice exactly when its inner product with each primitive
vector, the vector of a basis translation, is an integer multiple of `2π`. -/
lemma mem_reciprocalLattice_iff_of_basis {ι : Type*} (B : Module.Basis ι ℤ G) {k : E} :
    k ∈ R.reciprocalLattice ↔ ∀ i, ∃ m : ℤ, ⟪k, R.vector (B i)⟫ = 2 * π * m := by
  rw [R.mem_reciprocalLattice_iff_of_closure B.addSubgroupClosure_range_eq_top,
    Set.forall_mem_range]

/-! ## D. Bravais lattices -/

/-- A wave vector is in the reciprocal lattice of a Bravais lattice exactly when its inner product
with each primitive vector is an integer multiple of `2π`. -/
lemma mem_reciprocalLattice_ofVectors_iff {d : ℕ} {v : Fin d → E} {k : E} :
    k ∈ (ofVectors v).reciprocalLattice ↔ ∀ j, ∃ m : ℤ, ⟪k, v j⟫ = 2 * π * m := by
  simp_rw [(ofVectors v).mem_reciprocalLattice_iff_of_basis (Pi.basisFun ℤ (Fin d)),
    vector_ofVectors_basisFun]

/-- The reciprocal lattice of a chain of sites with spacing `a` consists of the integer multiples
of `2π / a`. -/
lemma mem_reciprocalLattice_ofVectors_const_iff {a : ℝ} (ha : a ≠ 0) {k : ℝ} :
    k ∈ (ofVectors fun _ : Fin 1 => a).reciprocalLattice ↔ ∃ m : ℤ, k = m * (2 * π / a) := by
  rw [mem_reciprocalLattice_ofVectors_iff, Fin.forall_fin_one]
  refine exists_congr fun m => ?_
  rw [RCLike.inner_apply', conj_trivial, mul_div_assoc', eq_div_iff ha, mul_comm (m : ℝ)]

end Physlib.CondensedMatter.Crystal.Embedding
