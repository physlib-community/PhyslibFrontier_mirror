/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.InclStandardModel
/-!

# The X and Y boson generators of the Georgi–Glashow gauge algebra

## i. Overview

The gauge algebra `su(5)` of the Georgi–Glashow model has `24` generators. Twelve of them belong to
the gluons, the weak bosons and the hypercharge boson of the Standard Model. The other twelve belong
to the X and Y bosons. These bosons turn quarks into leptons, and so would let the proton decay.

The Standard Model generators are block diagonal. They do not mix the three color indices of the
`5` with the two weak indices. The X and Y boson generators are the hermitian matrices that only mix
the two. Such a matrix is fixed by its block `B` of three rows and two columns. The block can be any
complex matrix. Every generator of `su(5)` is the sum of a Standard Model generator and an X and Y
boson generator.

Under the Standard Model gauge algebra the block `B` transforms in the `(3, 2)_{-5/6}`, written
`(color, weak)_hypercharge`.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra.xyBosonGenerator` : the generator of the X and Y bosons with a given
  block.
- `GeorgiGlashow.GaugeAlgebra.exists_eq_inclStandardModel_add_xyBosonGenerator` : every generator
  of `su(5)` is a Standard Model generator plus an X and Y boson generator.
- `GeorgiGlashow.GaugeAlgebra.inclStandardModel_lie_xyBosonGenerator` : the X and Y bosons are in
  the `(3, 2)_{-5/6}` of the Standard Model.

## iii. Table of contents

- A. The generators of the X and Y bosons
- B. Splitting off the Standard Model generators
- C. The Standard Model charges of the X and Y bosons

## iv. References

* Wikipedia contributors, X and Y bosons, section Origin (the X and Y bosons are the
  `(3, 2)_{-5/6} ⊕ (3̄, 2)_{5/6}` in the adjoint `24` of `SU(5)`).
  <https://en.wikipedia.org/wiki/X_and_Y_bosons#Origin>. [ref: wikipedia_x_and_y_bosons]

-/

@[expose] public section

open Matrix

namespace GeorgiGlashow

namespace GaugeAlgebra

/-!

## A. The generators of the X and Y bosons

-/

/-- The generator of the X and Y bosons with block `B`. It is the hermitian `5 × 5` matrix with `B`
  between the three color indices and the two weak indices of the `5`. The conjugate transpose of
  `B` is between the weak and the color indices, and the other entries are zero. -/
noncomputable def xyBosonGenerator : Matrix (Fin 3) (Fin 2) ℂ →ₗ[ℝ] GaugeAlgebra where
  toFun B := SULieAlgebra.ofMatrix (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 B Bᴴ 0))
    (by rw [star_eq_conjTranspose, conjTranspose_reindex, fromBlocks_conjTranspose]; simp)
    ((finSumFinEquiv.symm.sum_comp fun i => fromBlocks 0 B Bᴴ 0 i i).trans (by simp))
  map_add' B C := Subtype.ext <| congrArg (reindex finSumFinEquiv finSumFinEquiv)
    (by simp [fromBlocks_add] : fromBlocks 0 (B + C) (B + C)ᴴ 0 =
      fromBlocks 0 B Bᴴ 0 + fromBlocks 0 C Cᴴ 0)
  map_smul' r B := Subtype.ext <| congrArg (reindex finSumFinEquiv finSumFinEquiv)
    (by simp [fromBlocks_smul] : fromBlocks 0 (r • B) (r • B)ᴴ 0 = r • fromBlocks 0 B Bᴴ 0)

/-- An X and Y boson generator does not act between two color indices. -/
@[simp]
lemma val_xyBosonGenerator_castAdd_castAdd (B : Matrix (Fin 3) (Fin 2) ℂ) (c d : Fin 3) :
    (xyBosonGenerator B).1 (Fin.castAdd 2 c) (Fin.castAdd 2 d) = 0 :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_castAdd c)
    (finSumFinEquiv_symm_apply_castAdd d)

/-- Between a color index and a weak index, an X and Y boson generator is its block. -/
@[simp]
lemma val_xyBosonGenerator_castAdd_natAdd (B : Matrix (Fin 3) (Fin 2) ℂ) (c : Fin 3)
    (k : Fin 2) : (xyBosonGenerator B).1 (Fin.castAdd 2 c) (Fin.natAdd 3 k) = B c k :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_castAdd c)
    (finSumFinEquiv_symm_apply_natAdd k)

/-- An X and Y boson generator does not act between two weak indices. -/
@[simp]
lemma val_xyBosonGenerator_natAdd_natAdd (B : Matrix (Fin 3) (Fin 2) ℂ) (k l : Fin 2) :
    (xyBosonGenerator B).1 (Fin.natAdd 3 k) (Fin.natAdd 3 l) = 0 :=
  congrArg₂ (fromBlocks 0 B Bᴴ 0) (finSumFinEquiv_symm_apply_natAdd k)
    (finSumFinEquiv_symm_apply_natAdd l)

/-!

## B. Splitting off the Standard Model generators

-/

/-- Every generator of `su(5)` is the sum of a Standard Model generator and an X and Y boson
  generator. -/
lemma exists_eq_inclStandardModel_add_xyBosonGenerator (X : GaugeAlgebra) :
    ∃ (a : StandardModel.GaugeAlgebra) (B : Matrix (Fin 3) (Fin 2) ℂ),
      X = inclStandardModel a + xyBosonGenerator B := by
  set P : Matrix (Fin 3) (Fin 3) ℂ := X.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
  set Q : Matrix (Fin 2) (Fin 2) ℂ := X.1.submatrix (Fin.natAdd 3) (Fin.natAdd 3)
  have hP : star P = P := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose, X.star_val_eq]
  have hQ : star Q = Q := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose, X.star_val_eq]
  have hPQ : P.trace + Q.trace = 0 := by
    rw [← X.trace_val_eq_zero]
    exact (Fin.sum_univ_add (a := 3) (b := 2) fun i => X.1 i i).symm
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : ℂ) = Q.trace := by
    refine ⟨_, Complex.conj_eq_iff_re.mp ?_⟩
    rw [starRingEnd_apply, ← trace_conjTranspose, ← star_eq_conjTranspose, hQ]
  refine ⟨(SULieAlgebra.ofMatrix (P + (y / 3 : ℝ) • 1) ?_ ?_,
    SULieAlgebra.ofMatrix (Q - (y / 2 : ℝ) • 1) ?_ ?_, U1LieAlgebra.toReal.symm y),
    X.1.submatrix (Fin.castAdd 2) (Fin.natAdd 3), ext_castAdd_natAdd (fun c d => ?_)
    (fun k l => ?_) (fun c k => ?_)⟩
  · rw [star_add, star_smul, star_one, hP, star_trivial]
  · rw [trace_add, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    linear_combination hPQ + hy
  · rw [star_sub, star_smul, star_one, hQ, star_trivial]
  · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    linear_combination -hy
  · simp [val_inclStandardModel_castAdd_castAdd, P]
  · simp [val_inclStandardModel_natAdd_natAdd, Q]
  · simp [val_inclStandardModel_castAdd_natAdd]

/-!

## C. The Standard Model charges of the X and Y bosons

-/

/-- The X and Y bosons are in the `(3, 2)_{-5/6}` of the Standard Model. The color matrix `a.1.1` of
  a Standard Model generator `a` acts on the rows of the block `B`. Its weak matrix `a.2.1.1` acts
  on the columns. Its hypercharge component `a.2.2` acts by the hypercharge `-5/6`. -/
lemma inclStandardModel_lie_xyBosonGenerator (a : StandardModel.GaugeAlgebra)
    (B : Matrix (Fin 3) (Fin 2) ℂ) : ⁅inclStandardModel a, xyBosonGenerator B⁆ =
      xyBosonGenerator (Complex.I • (a.1.1 * B - B * a.2.1.1 +
        (U1LieAlgebra.toReal a.2.2 * (-5 / 6) : ℂ) • B)) := by
  have hsum (f : Fin 5 → ℂ) : ∑ i, f i =
      ∑ c : Fin 3, f (Fin.castAdd 2 c) + ∑ k : Fin 2, f (Fin.natAdd 3 k) :=
    Fin.sum_univ_add (a := 3) (b := 2) f
  refine ext_castAdd_natAdd (fun c d => ?_) (fun k l => ?_) (fun c k => ?_) <;>
  simp only [SULieAlgebra.val_bracket, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    hsum, val_xyBosonGenerator_castAdd_castAdd, val_xyBosonGenerator_castAdd_natAdd,
    val_xyBosonGenerator_natAdd_natAdd, val_inclStandardModel_castAdd_natAdd,
    val_inclStandardModel_natAdd_castAdd, val_inclStandardModel_castAdd_castAdd,
    val_inclStandardModel_natAdd_natAdd]
  · simp
  · simp
  · simp [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Matrix.one_apply,
      Matrix.mul_apply, -Fin.sum_univ_two]
    ring

end GaugeAlgebra

end GeorgiGlashow
