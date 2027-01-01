/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.CondensedMatter.Crystal.Bravais.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
/-!

# The sites and translation vectors of a Bravais lattice

## i. Overview

A Bravais lattice has a single site in each cell, so a site is determined by its cell.

The lattice of dimension `d` is placed in space by `d` primitive vectors. Its translations
are labelled by `d` integers. The vector of a translation is the combination of the primitive
vectors with these integers as coefficients. In particular the basis translations, with one
integer equal to `1` and the others `0`, move the lattice by the primitive vectors themselves.

In the hypercubic lattice the primitive vectors are orthogonal and all have the lattice spacing as
their length. The distance between two sites follows from their integer coordinates, and is never
smaller than the lattice spacing.

## ii. Key results

- `Crystal.bravais_site_ext_iff` : two sites are equal exactly when they lie in the same cell.
- `Crystal.exists_vadd_mem_and_succ_vadd_notMem` : a ray from inside a finite set leaves it.
- `Crystal.Embedding.vector_ofVectors` : the vector of a translation is the integer combination
  of the primitive vectors.
- `Crystal.Embedding.vector_ofVectors_basisFun` : the vector of a basis translation is the
  corresponding primitive vector.
- `Crystal.Embedding.le_dist_position_ofVectors` : on the hypercubic lattice, no two sites are
  closer than the lattice spacing.

## iii. Table of contents

- A. The sites
- B. The vector of a translation
- C. Distances between sites

## iv. References

* F. Göhmann, Introduction to Solid State Physics, lecture L3, Section 3.1, Eq. (3.1) (the
  Bravais lattice as the integer combinations of the primitive vectors),
  <https://arxiv.org/html/2101.01780#S3.SS1>. [ref: goehmann_solid_state_2021]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 4 (Bravais lattices, primitive
  vectors and the simple cubic lattice). [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

/-! ## A. The sites -/

/-- The unit cell of a Bravais lattice has a single site. -/
instance (d : ℕ) : Unique (bravais d).UnitCell := inferInstanceAs (Unique Unit)

/-- Two sites of a Bravais lattice are equal exactly when they lie in the same cell. -/
lemma bravais_site_ext_iff {d : ℕ} {x y : (bravais d).Site} : x = y ↔ x.cell = y.cell :=
  ⟨congrArg _, fun h => Site.ext h (Subsingleton.elim _ _)⟩

/-- A Bravais lattice of positive dimension has infinitely many sites. -/
instance (d : ℕ) [NeZero d] : Infinite (bravais d).Site :=
  Infinite.of_injective (fun n : ℤ => ⟨fun _ => n, default⟩) fun _ _ h =>
    congrFun (congrArg Site.cell h) 0

/-- A ray along a lattice axis starting inside a finite set of sites has a last site before it
first steps out of the set. -/
lemma exists_vadd_mem_and_succ_vadd_notMem {A : Finset (bravais d).Site} {x : (bravais d).Site}
    (hx : x ∈ A) (j : Fin d) (u : ℤˣ) :
    ∃ k : ℕ, (Pi.single j (k * u : ℤ) : Fin d → ℤ) +ᵥ x ∈ A ∧
      (Pi.single j ((k + 1 : ℕ) * u : ℤ) : Fin d → ℤ) +ᵥ x ∉ A := by
  classical
  let f (k : ℕ) : (bravais d).Site := (Pi.single j (k * u : ℤ) : Fin d → ℤ) +ᵥ x
  have hf : Function.Injective f := fun a b h => by
    have := congrFun (IsCancelVAdd.right_cancel _ _ x h) j
    simpa using this
  have hex : ∃ k, f (k + 1) ∉ A := by
    obtain ⟨N, hN⟩ := (A.finite_toSet.preimage hf.injOn).bddAbove
    refine ⟨N, fun h => ?_⟩
    have : N + 1 ≤ N := hN h
    omega
  have hmem : f (Nat.find hex) ∈ A := by
    cases h : Nat.find hex with
    | zero => simpa [f] using hx
    | succ m => exact not_not.1 (Nat.find_min hex (h ▸ Nat.lt_succ_self m))
  exact ⟨Nat.find hex, hmem, Nat.find_spec hex⟩

namespace Embedding

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-! ## B. The vector of a translation -/

/-- The vector of the translation `n` of the Bravais lattice with primitive vectors `v` is the
combination of the vectors `v j` with the integer coefficients `n j`. -/
lemma vector_ofVectors (v : Fin d → E) (n : Fin d → ℤ) :
    (ofVectors v).vector n = ∑ j, n j • v j := rfl

/-- The vector of the `j`-th basis translation of the Bravais lattice with primitive vectors `v`
is `v j`. -/
lemma vector_ofVectors_basisFun (v : Fin d → E) (j : Fin d) :
    (ofVectors v).vector (Pi.basisFun ℤ (Fin d) j) = v j := by
  simp [vector_ofVectors, Pi.single_apply]

/-! ## C. Distances between sites -/

section Distance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : Fin d → F} {a : ℝ}

/-- On the hypercubic lattice with lattice spacing `a` and axes along the orthonormal vectors `v`,
the squared distance between two sites is `a ^ 2` times the sum of the squared differences of
their integer coordinates. -/
lemma dist_position_ofVectors_sq (hv : Orthonormal ℝ v) (x y : (bravais d).Site) :
    dist ((ofVectors fun j => a • v j).position x)
      ((ofVectors fun j => a • v j).position y) ^ 2 =
      a ^ 2 * ((∑ j, (y.cell j - x.cell j) ^ 2 : ℤ) : ℝ) := by
  have h : (ofVectors fun j => a • v j).position y -
      (ofVectors fun j => a • v j).position x =
        ∑ j, (a * ((y.cell j - x.cell j : ℤ) : ℝ)) • v j := by
    simp only [position_ofVectors, ← Finset.sum_sub_distrib, ← sub_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
  rw [dist_comm, dist_eq_norm, h, ← real_inner_self_eq_norm_sq, hv.inner_sum]
  simp [Finset.mul_sum, mul_pow, ← sq]

/-- On the hypercubic lattice, different sites are at least the lattice spacing `a` apart. -/
lemma le_dist_position_ofVectors (hv : Orthonormal ℝ v) (ha : 0 < a) {x y : (bravais d).Site}
    (hxy : x ≠ y) :
    a ≤ dist ((ofVectors fun j => a • v j).position x)
      ((ofVectors fun j => a • v j).position y) := by
  rw [← sq_le_sq₀ ha.le dist_nonneg, dist_position_ofVectors_sq hv]
  refine le_mul_of_one_le_right (sq_nonneg a) (Int.cast_one_le_of_pos ?_)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mt bravais_site_ext_iff.2 hxy)
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hj))⟩

end Distance

end Embedding

end Physlib.CondensedMatter.Crystal
