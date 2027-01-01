/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
/-!

# Continuity of the ordered eigenvalues of Hermitian matrices

## i. Overview

This module adds to Mathlib's spectral theory of Hermitian matrices. The ordered eigenvalues
`Matrix.IsHermitian.eigenvalues₀` of two Hermitian matrices differ by at most the operator norm of
the difference of the matrices. So they depend continuously on the matrix.

## ii. Key results

- `Matrix.IsHermitian.abs_eigenvalues₀_sub_le` : the ordered eigenvalues of two Hermitian matrices
  differ by at most the operator norm of the difference.
- `Matrix.IsHermitian.continuous_eigenvalues₀` : the ordered eigenvalues of a continuous family of
  Hermitian matrices are continuous.

## iii. Table of contents

- A. Comparing eigenvalues
- B. Continuity

## iv. References

* Wikipedia contributors, Weyl's inequality, section "Weyl's inequality about perturbation" (the
  inequality for ordered eigenvalues of Hermitian matrices and its corollary, spectral stability),
  <https://en.wikipedia.org/wiki/Weyl%27s_inequality#Weyl's_inequality_about_perturbation>.
  [ref: wikipedia_weyls_inequality]

-/

@[expose] public section

namespace Matrix.IsHermitian

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-! ## A. Comparing eigenvalues -/

/-- The ordered eigenvalues of a Hermitian matrix exceed those of another by at most the operator
norm of the difference of the matrices. -/
lemma eigenvalues₀_le_add_norm_sub (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i + ‖A - B‖ := by
  refine LinearMap.IsSymmetric.eigenvalues_le_add_of_re_inner_le
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace (fun x => ?_) i
  have h : RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin A x)) -
      RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin B x)) ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    rw [← map_sub, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    calc _ ≤ ‖inner 𝕜 x (Matrix.toEuclideanLin (A - B) x)‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A - B) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A - B‖ * ‖x‖) := by
        gcongr
        exact (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (A - B)).le_opNorm x
      _ = _ := by ring
  linarith

/-- The ordered eigenvalues of two Hermitian matrices differ by at most the operator norm of the
difference of the matrices. -/
lemma abs_eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) : |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ‖A - B‖ := by
  rw [abs_le]
  have h1 := eigenvalues₀_le_add_norm_sub hA hB i
  have h2 := eigenvalues₀_le_add_norm_sub hB hA i
  rw [← norm_neg (A - B), neg_sub] at *
  constructor <;> linarith

/-! ## B. Continuity -/

/-- The ordered eigenvalues of a continuous family of Hermitian matrices are continuous. -/
lemma continuous_eigenvalues₀ {X : Type*} [TopologicalSpace X] {M : X → Matrix n n 𝕜}
    (hM : Continuous M) (hH : ∀ x, (M x).IsHermitian) (i : Fin (Fintype.card n)) :
    Continuous fun x => (hH x).eigenvalues₀ i := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => ?_)
    (tendsto_iff_dist_tendsto_zero.1 (hM.tendsto x)))
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_eigenvalues₀_sub_le (hH y) (hH x) i

end Matrix.IsHermitian
