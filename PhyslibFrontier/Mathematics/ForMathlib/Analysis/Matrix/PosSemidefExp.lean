/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
/-!

# The entrywise exponential of a positive semidefinite matrix

## i. Overview

The matrix with entries `e^{A i j}` is positive semidefinite when `A` is. The exponential series
writes it as a sum of entrywise powers of `A`, and each of these is positive semidefinite by the
Schur product theorem.

## ii. Key results

- `Matrix.PosSemidef.map_complex_exp` : the entrywise exponential is positive semidefinite.

## iii. Table of contents

- A. The entrywise exponential

## iv. References

* Wikipedia contributors, Schur product theorem.
  <https://en.wikipedia.org/wiki/Schur_product_theorem>. [ref: wikipedia_schur_product_theorem]

-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder

/-!

## A. The entrywise exponential

-/

variable {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}

/-- The matrix of the entrywise exponentials of a positive semidefinite complex matrix is positive
semidefinite. -/
lemma PosSemidef.map_complex_exp (hA : A.PosSemidef) : (A.map Complex.exp).PosSemidef := by
  have := Fintype.ofFinite ι
  have hpow (n : ℕ) : (of fun i j => A i j ^ n).PosSemidef := by
    induction n with
    | zero =>
      convert posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ))
      ext
      simp [vecMulVec_apply]
    | succ n ih =>
      convert ih.hadamard hA
      ext
      simp [pow_succ]
  refine .of_dotProduct_mulVec_nonneg (hA.isHermitian.map _ fun z => Complex.exp_conj z) fun c => ?_
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      (star c ⬝ᵥ (of fun i j => A i j ^ n) *ᵥ c)) (star c ⬝ᵥ (A.map Complex.exp) *ᵥ c) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
    have h := NormedSpace.expSeries_div_hasSum_exp (A i j)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine ((h.mul_right (c j)).mul_left (star c i)).congr_fun fun n => ?_
    simp only [of_apply, div_eq_inv_mul]
    ring
  exact hsum.nonneg fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    ((hpow n).dotProduct_mulVec_nonneg c)

end Matrix
