/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Star.StarAlgHom
/-!

# Finite Kronecker products

## i. Overview

A finite family of square matrices acts on a tensor product indexed by tuples.
The empty product is the identity matrix on a singleton.

## ii. Key results

* `Matrix.kroneckerPi` forms the product of a family of matrices.
* `Matrix.kroneckerPiStarAlgHom` acts on one factor alone.

## iii. Table of contents

- A. Finite families of tensor factors
- B. The action on a single factor

## iv. References

* Wikipedia contributors, Kronecker product, section "Relations to other matrix operations",
  https://en.wikipedia.org/wiki/Kronecker_product#Relations_to_other_matrix_operations
  [ref: wikipedia_kronecker_product]

-/

@[expose] public section

namespace Matrix

/-! ## A. Finite families of tensor factors -/

variable {S ι κ : Type*} [CommSemiring S] [Fintype κ]

/-- The Kronecker product of a finite family of square matrices, indexed by tuples. -/
def kroneckerPi (A : κ → Matrix ι ι S) : Matrix (κ → ι) (κ → ι) S :=
  of fun i j => ∏ k, A k (i k) (j k)

lemma kroneckerPi_apply (A : κ → Matrix ι ι S) (i j : κ → ι) :
    kroneckerPi A i j = ∏ k, A k (i k) (j k) := rfl

variable [DecidableEq κ]

lemma kroneckerPi_mul [Fintype ι] (A B : κ → Matrix ι ι S) :
    kroneckerPi (fun k => A k * B k) = kroneckerPi A * kroneckerPi B := by
  ext i j
  simp only [kroneckerPi_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma trace_kroneckerPi [Fintype ι] (A : κ → Matrix ι ι S) :
    (kroneckerPi A).trace = ∏ k, (A k).trace := by
  simp only [trace, diag_apply, kroneckerPi_apply, Fintype.prod_sum]

omit [DecidableEq κ] in
lemma star_kroneckerPi [StarRing S] (A : κ → Matrix ι ι S) :
    star (kroneckerPi A) = kroneckerPi (fun k => star (A k)) := by
  ext i j
  simp [star_eq_conjTranspose, kroneckerPi_apply, star_prod]

variable [DecidableEq ι]

omit [DecidableEq κ] in
lemma kroneckerPi_diagonal (d : κ → ι → S) :
    kroneckerPi (fun k => diagonal (d k)) = diagonal (fun i => ∏ k, d k (i k)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [kroneckerPi_apply]
  rw [diagonal_apply_ne _ h, kroneckerPi_apply]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)

omit [DecidableEq κ] in
@[simp] lemma kroneckerPi_one :
    kroneckerPi (fun _ : κ => (1 : Matrix ι ι S)) = 1 := by
  simpa [← diagonal_one] using kroneckerPi_diagonal (fun _ : κ => fun _ : ι => (1 : S))

omit [DecidableEq κ] in
lemma kroneckerPi_single (i j : κ → ι) :
    kroneckerPi (fun k => single (i k) (j k) (1 : S)) = single i j 1 := by
  ext a b
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [kroneckerPi_apply]
  have hn : ¬ ∀ k, i k = a k ∧ j k = b k := fun e =>
    h ⟨funext fun k => (e k).1, funext fun k => (e k).2⟩
  obtain ⟨k, hk⟩ := not_forall.mp hn
  rw [single_apply, ite_eq_right h, kroneckerPi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [single_apply, ite_eq_right hk])

/-! ## B. The action on a single factor -/

lemma kroneckerPi_ite_apply (k : κ) (A : Matrix ι ι S) (i j : κ → ι) :
    kroneckerPi (fun l => if l = k then A else 1) i j =
      A (i k) (j k) * ∏ l ∈ Finset.univ.erase k, (1 : Matrix ι ι S) (i l) (j l) := by
  rw [kroneckerPi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.mem_erase.mp hl).1]

variable [Fintype ι] [StarRing S]

/-- The unital ⋆-homomorphism acting on one tensor factor and leaving all others unchanged. -/
def kroneckerPiStarAlgHom (k : κ) : Matrix ι ι S →⋆ₐ[S] Matrix (κ → ι) (κ → ι) S where
  toFun A := kroneckerPi (fun l => if l = k then A else 1)
  map_zero' := by ext; simp [kroneckerPi_ite_apply]
  map_one' := by simp
  map_add' A B := by ext; simp [kroneckerPi_ite_apply, add_mul]
  map_mul' A B := by
    rw [← kroneckerPi_mul]
    congr 1
    funext l
    split <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    have h := kroneckerPi_ite_apply k (1 : Matrix ι ι S) i j
    simp only [ite_self, kroneckerPi_one] at h
    rw [kroneckerPi_ite_apply, Matrix.smul_apply, Matrix.smul_apply, h, smul_mul_assoc]
  map_star' A := by
    rw [star_kroneckerPi]
    congr 1
    funext l
    split <;> simp

lemma kroneckerPiStarAlgHom_apply (k : κ) (A : Matrix ι ι S) :
    kroneckerPiStarAlgHom k A = kroneckerPi (fun l => if l = k then A else 1) := rfl

end Matrix
