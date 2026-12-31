/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
/-!

# Eigenvectors of linear isometries

## i. Overview

A linear isometry of a complex inner product space preserves inner products. So its eigenvalues
on nonzero vectors have modulus one, and eigenvectors with distinct eigenvalues are orthogonal.

## ii. Key results

- `LinearIsometry.norm_eq_one_of_apply_eq_smul` : an eigenvalue of a linear isometry on a nonzero
  vector has modulus one.
- `LinearIsometry.inner_eq_zero_of_apply_eq_smul_of_ne` : eigenvectors of a linear isometry with
  distinct eigenvalues are orthogonal.

## iii. Table of contents

- A. Eigenvectors of linear isometries

## iv. References

* Wikipedia, Unitary matrix, section Properties.
  <https://en.wikipedia.org/wiki/Unitary_matrix#Properties>. [ref: wikipedia_unitary_matrix]

-/

@[expose] public section

namespace LinearIsometry

variable {V : Type*}

/-!

## A. Eigenvectors of linear isometries

-/

/-- An eigenvalue of a linear isometry of a complex normed space on a nonzero vector has modulus
one. -/
lemma norm_eq_one_of_apply_eq_smul [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V →ₗᵢ[ℂ] V) {u : V} {a : ℂ} (hu : f u = a • u) (hu0 : ‖u‖ ≠ 0) : ‖a‖ = 1 := by
  have h := f.norm_map u
  rw [hu, norm_smul] at h
  exact (mul_eq_right₀ hu0).1 h

/-- Eigenvectors of a linear isometry of a complex inner product space with distinct eigenvalues
are orthogonal. -/
lemma inner_eq_zero_of_apply_eq_smul_of_ne [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : V →ₗᵢ[ℂ] V) {u v : V} {a b : ℂ} (hu : f u = a • u) (hv : f v = b • v) (hu0 : u ≠ 0)
    (hab : a ≠ b) : inner ℂ u v = 0 := by
  have hnorm := f.norm_eq_one_of_apply_eq_smul hu (norm_ne_zero_iff.2 hu0)
  have h := f.inner_map_map u v
  simp only [hu, hv, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  by_contra h'
  have h1 := (mul_eq_right₀ h').1 h
  have h2 : starRingEnd ℂ a * a = 1 := by
    rw [Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow]
  exact hab (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2)
    (h2.trans (h1.symm.trans (mul_comm _ _))))

end LinearIsometry
