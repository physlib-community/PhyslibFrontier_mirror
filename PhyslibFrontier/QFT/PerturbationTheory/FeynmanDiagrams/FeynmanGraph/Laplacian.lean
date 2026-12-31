/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.KirchhoffPolynomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!

# The weighted Laplacian of a Feynman graph

## i. Overview

The Laplacian records the total weight of the propagators joining each pair of distinct
vertices. Parallel propagators contribute separately and self-loops do not contribute.
Its rows sum to zero, so the matrix-tree formula uses a principal minor rather than the
full determinant. For the kite we compute one such minor and recover the first Symanzik
polynomial by reciprocal substitution.

## ii. Key results

- `FeynmanGraph.laplacian` : the vertex matrix for arbitrary internal edge weights.
- `FeynmanGraph.sum_laplacian_row` : every row sums to zero.
- `FeynmanGraph.laplacian_kite` : the weighted matrix for the kite.
- `FeynmanGraph.det_laplacian_kite_submatrix_castSucc` : the matrix-tree formula for the kite.

## iii. Table of contents

- A. The weighted Laplacian
- B. The kite and its principal minor
- C. Banana graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 5, eqs. (35)–(37).
  <https://arxiv.org/pdf/1002.3458#page=12>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph

variable {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
  (G : FeynmanGraph V E) (w : E → R)

/-!

## A. The weighted Laplacian

-/

/-- The weighted Laplacian of a Feynman graph. The diagonal counts incident edge weights
excluding self-loops. Off the diagonal each propagator contributes minus its weight. -/
def laplacian : Matrix V V R :=
  Matrix.of fun i j => if i = j then
    ∑ k ∈ Finset.univ.erase i, ∑ e with G.ends e = s(i, k), w e
  else -(∑ e with G.ends e = s(i, j), w e)

/-- The diagonal of the Laplacian gives the weighted vertex degrees excluding self-loops. -/
lemma laplacian_apply_self (i : V) :
    G.laplacian w i i = ∑ k ∈ Finset.univ.erase i, ∑ e with G.ends e = s(i, k), w e := by
  simp [laplacian]

/-- An off-diagonal entry of the Laplacian is minus the total weight of the propagators
joining the two vertices. -/
lemma laplacian_apply_of_ne {i j : V} (h : i ≠ j) :
    G.laplacian w i j = -(∑ e with G.ends e = s(i, j), w e) := by
  simp [laplacian, h]

/-- The weighted Laplacian of a Feynman graph is symmetric. -/
lemma transpose_laplacian : (G.laplacian w).transpose = G.laplacian w := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h : i = j
  · rw [h]
  rw [laplacian_apply_of_ne _ _ (Ne.symm h), laplacian_apply_of_ne _ _ h, Sym2.eq_swap]

/-- Every row of the weighted Laplacian sums to zero. -/
lemma sum_laplacian_row (i : V) : ∑ j, G.laplacian w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), laplacian_apply_self, add_eq_zero_iff_eq_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [laplacian_apply_of_ne _ _ (Finset.mem_erase.mp hj).1.symm, neg_neg]

/-- Every column of the weighted Laplacian sums to zero. -/
lemma sum_laplacian_column (j : V) : ∑ i, G.laplacian w i j = 0 := by
  simpa only [← Matrix.transpose_apply (G.laplacian w) j, transpose_laplacian]
    using G.sum_laplacian_row w j

lemma map_laplacian {S : Type*} [CommRing S] (f : R →+* S) :
    (G.laplacian w).map f = G.laplacian (f ∘ w) := by
  ext i j
  by_cases h : i = j
  · simp [h, laplacian_apply_self, map_sum]
  simp [laplacian_apply_of_ne _ _ h, map_sum]

/-- If a principal minor of the weighted Laplacian gives the Kirchhoff polynomial, the first
Symanzik polynomial at the original parameters is their product times that minor at reciprocal
weights. -/
lemma eval_firstSymanzikPolynomial_of_det_laplacian_submatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V)
    (h : ((G.laplacian (X : E → MvPolynomial E ℝ)).submatrix v v).det =
      G.kirchhoffPolynomial) {x : E → ℝ} (hx : ∀ e, x e ≠ 0) :
    eval x G.firstSymanzikPolynomial =
      (∏ e, x e) * ((G.laplacian (fun e => (x e)⁻¹)).submatrix v v).det := by
  rw [eval_firstSymanzikPolynomial_eq_prod_mul_eval_kirchhoffPolynomial hx, ← h,
    RingHom.map_det_submatrix, map_laplacian]
  simp [Function.comp_def]

/-!

## B. The kite and its principal minor

-/

/-- The weighted Laplacian of the kite includes the diagonal propagator at the two
vertices without external legs. -/
lemma laplacian_kite (x : Fin 5 → R) :
    kite.laplacian x =
      !![x 0 + x 3, -x 0, 0, -x 3;
        -x 0, x 0 + x 1 + x 4, -x 1, -x 4;
        0, -x 1, x 1 + x 2, -x 2;
        -x 3, -x 4, -x 2, x 2 + x 3 + x 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [laplacian_apply_self, laplacian_apply_of_ne,
      Finset.sum_filter,
      Fin.sum_univ_succ] <;> simp +decide [kite_ends, add_assoc, Finset.sum_add_distrib]

/-- Deleting the last row and column of the kite Laplacian gives a determinant equal to
its Kirchhoff polynomial. -/
lemma det_laplacian_kite_submatrix_castSucc :
    ((kite.laplacian (X : Fin 5 → MvPolynomial (Fin 5) ℝ)).submatrix
      (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc).det = kite.kirchhoffPolynomial := by
  rw [laplacian_kite, kirchhoffPolynomial_kite, Matrix.det_fin_three]
  simp [Matrix.submatrix_apply]
  ring

/-- The first Symanzik polynomial of the kite at the original parameters is their product times
one principal minor of the Laplacian with reciprocal weights. -/
lemma eval_firstSymanzikPolynomial_kite_eq_prod_mul_det {x : Fin 5 → ℝ}
    (hx : ∀ e, x e ≠ 0) :
    eval x kite.firstSymanzikPolynomial = (∏ e, x e) *
      ((kite.laplacian (fun e => (x e)⁻¹)).submatrix
        (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc).det :=
  kite.eval_firstSymanzikPolynomial_of_det_laplacian_submatrix _
    det_laplacian_kite_submatrix_castSucc hx

/-!

## C. Banana graphs

-/

/-- Both weighted degrees of a banana graph equal the total weight of its propagators. -/
lemma laplacian_banana_apply_self (w : E → R) (i : Fin 2) :
    (banana E).laplacian w i i = ∑ e, w e := by
  rw [laplacian_apply_self]
  fin_cases i <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two, banana_ends]

/-- Either principal cofactor of the banana Laplacian gives the Kirchhoff polynomial. -/
lemma det_laplacian_banana_submatrix (i : Fin 2) :
    (((banana E).laplacian (X : E → MvPolynomial E ℝ)).submatrix
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)).det = (banana E).kirchhoffPolynomial := by
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, laplacian_banana_apply_self,
    kirchhoffPolynomial_banana]

end FeynmanGraph
