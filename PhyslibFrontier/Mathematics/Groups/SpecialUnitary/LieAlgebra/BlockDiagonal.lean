/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Tactic.LinearCombination
public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Lie.Semisimple
public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.OffDiagonal
/-!

# The block diagonal subalgebra of `su(m + n)`

## i. Overview

The block diagonal generators of `su(m + n)` do not mix the first `m` indices with the last `n`.
They form the subalgebra `su(m) ⊕ su(n) ⊕ u(1)`. In unified gauge theories such a subalgebra is
often what is left of a larger gauge algebra. For `su(5)` it is the Standard Model gauge algebra
`su(3) ⊕ su(2) ⊕ u(1)`. For the four colors of `su(4)` it is `su(3) ⊕ u(1)`.

This subalgebra is maximal. No subalgebra lies strictly between it and `su(m + n)`. It is not
semisimple, because of the `u(1)`. So a semisimple subalgebra that contains it is all of
`su(m + n)`.

## ii. Key results

- `SULieAlgebra.blockDiagonal` : the subalgebra of block diagonal generators.
- `SULieAlgebra.offDiagonalBlocks` : the blocks of the block off-diagonal generators in a subalgebra
  that contains the block diagonal subalgebra.
- `SULieAlgebra.isCoatom_blockDiagonal` : the block diagonal subalgebra is a maximal subalgebra of
  `su(m + n)`.
- `SULieAlgebra.surjective_of_blockDiagonal_le_range` : a semisimple Lie algebra whose image in
  `su(m + n)` contains the block diagonal subalgebra maps onto `su(m + n)`.

## iii. Table of contents

- A. The block diagonal subalgebra
- B. The block diagonal subalgebra is maximal
- C. Semisimple Lie algebras above the block diagonal subalgebra

## iv. References

* Wikipedia contributors, Special unitary group, section Important subgroups (the subgroup
  `SU(p) × SU(n - p) × U(1)` of `SU(n)`).
  <https://en.wikipedia.org/wiki/Special_unitary_group#Important_subgroups>.
  [ref: wikipedia_special_unitary_group]

-/

@[expose] public section

open Matrix

namespace SULieAlgebra

variable {m n : ℕ}

/-!

## A. The block diagonal subalgebra

-/

variable (m n) in
/-- The block diagonal generators of `su(m + n)`, which do not mix the first `m` indices with the
  last `n`. They form the subalgebra `su(m) ⊕ su(n) ⊕ u(1)`. -/
def blockDiagonal : LieSubalgebra ℝ (SULieAlgebra (m + n) ℂ) where
  carrier := {X | ∀ (c : Fin m) (k : Fin n), X.1 (Fin.castAdd n c) (Fin.natAdd m k) = 0}
  zero_mem' _ _ := rfl
  add_mem' hX hY c k := by simp [hX c k, hY c k]
  smul_mem' r X hX c k := by simp [hX c k]
  lie_mem' {X Y} hX hY c k := by
    simp [Matrix.mul_apply, Fin.sum_univ_add, hX c, hY c, hX _ k, hY _ k]

/-- A generator is block diagonal exactly when its upper right block is zero. -/
lemma mem_blockDiagonal {X : SULieAlgebra (m + n) ℂ} : X ∈ blockDiagonal m n ↔
    ∀ (c : Fin m) (k : Fin n), X.1 (Fin.castAdd n c) (Fin.natAdd m k) = 0 := Iff.rfl

/-- Two hermitian matrices whose traces sum to zero are the diagonal blocks of a block diagonal
  generator. -/
lemma exists_mem_blockDiagonal {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : star P = P) (hQ : star Q = Q) (hPQ : P.trace + Q.trace = 0) :
    ∃ X ∈ blockDiagonal m n, X.1.submatrix (Fin.castAdd n) (Fin.castAdd n) = P ∧
      X.1.submatrix (Fin.natAdd m) (Fin.natAdd m) = Q := by
  refine ⟨ofMatrix (reindex finSumFinEquiv finSumFinEquiv (fromBlocks P 0 0 Q)) ?_ ?_,
    fun c k => ?_, ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_reindex, fromBlocks_conjTranspose,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, hP, hQ, conjTranspose_zero,
      conjTranspose_zero]
  · exact (finSumFinEquiv.symm.sum_comp fun i => fromBlocks P 0 0 Q i i).trans
      ((trace_fromBlocks P 0 0 Q).trans hPQ)
  · simp
  · ext; simp
  · ext; simp

/-- Every generator is the sum of a block diagonal one and a block off-diagonal one. -/
lemma sub_offDiagonal_mem_blockDiagonal (X : SULieAlgebra (m + n) ℂ) :
    X - offDiagonal (X.1.submatrix (Fin.castAdd n) (Fin.natAdd m)) ∈ blockDiagonal m n :=
  fun c k => by simp

/-!

## B. The block diagonal subalgebra is maximal

-/

variable {H : LieSubalgebra ℝ (SULieAlgebra (m + n) ℂ)}

/-- A subalgebra that contains the block diagonal generators and the block off-diagonal generator
  with block `B` also contains the one with block `i (P B - B Q)`, for hermitian `P` and `Q` whose
  traces sum to zero. -/
lemma offDiagonal_smul_sub_mem (hH : blockDiagonal m n ≤ H) {B : Matrix (Fin m) (Fin n) ℂ}
    (hB : offDiagonal B ∈ H) {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : star P = P) (hQ : star Q = Q) (hPQ : P.trace + Q.trace = 0) :
    offDiagonal (Complex.I • (P * B - B * Q)) ∈ H := by
  obtain ⟨X, hX, rfl, rfl⟩ := exists_mem_blockDiagonal hP hQ hPQ
  exact lie_offDiagonal hX B ▸ H.lie_mem (hH hX) hB

variable [NeZero m] [NeZero n]

/-- A subalgebra that contains the block diagonal generators and the block off-diagonal generator
  with block `B` contains the one with block `i B`. -/
lemma offDiagonal_I_smul_mem (hH : blockDiagonal m n ≤ H) {B : Matrix (Fin m) (Fin n) ℂ}
    (hB : offDiagonal B ∈ H) : offDiagonal (Complex.I • B) ∈ H := by
  have hmn : ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) ≠ 0 := by positivity [NeZero.pos m, NeZero.pos n]
  have h := offDiagonal_smul_sub_mem hH hB (P := (m : ℝ)⁻¹ • 1) (Q := (-(n : ℝ)⁻¹) • 1)
    (by simp) (by simp) (by simp [NeZero.ne])
  refine (H.toSubmodule.smul_mem_iff hmn).mp ?_
  simpa [smul_comm Complex.I, add_smul] using h

/-- The blocks of the block off-diagonal generators in a subalgebra that contains the block diagonal
  ones. They form a complex vector space. -/
noncomputable def offDiagonalBlocks (hH : blockDiagonal m n ≤ H) :
    Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) where
  carrier := {B | offDiagonal B ∈ H}
  zero_mem' := by simp
  add_mem' hB hC := by simpa using H.add_mem hB hC
  smul_mem' z B hB := by
    have hz : z • B = z.re • B + z.im • Complex.I • B := by
      ext c k
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination -(B c k) * Complex.re_add_im z
    rw [Set.mem_ofPred_eq, hz, map_add, map_smul, map_smul]
    exact H.add_mem (H.smul_mem _ hB) (H.smul_mem _ (offDiagonal_I_smul_mem hH hB))

/-- A block belongs to `offDiagonalBlocks` exactly when the subalgebra contains its block
  off-diagonal generator. -/
lemma mem_offDiagonalBlocks (hH : blockDiagonal m n ≤ H) (B : Matrix (Fin m) (Fin n) ℂ) :
    B ∈ offDiagonalBlocks hH ↔ offDiagonal B ∈ H := Iff.rfl

/-- The space of blocks is closed under multiplication by any matrix on the left. -/
lemma mul_mem_offDiagonalBlocks (hH : blockDiagonal m n ≤ H) {B : Matrix (Fin m) (Fin n) ℂ}
    (hB : B ∈ offDiagonalBlocks hH) (M : Matrix (Fin m) (Fin m) ℂ) :
    M * B ∈ offDiagonalBlocks hH := by
  refine Submodule.eq_top_iff'.mp (submodule_eq_top_of_one_mem_of_val_mem
    (W := (offDiagonalBlocks hH).comap (mulRightLinearMap (Fin m) ℂ B)) (by simpa using hB)
      fun X => ?_) M
  refine ((offDiagonalBlocks hH).smul_mem_iff Complex.I_ne_zero).mp ?_
  simpa [mem_offDiagonalBlocks] using offDiagonal_smul_sub_mem hH hB (Q := 0) X.star_val_eq
    (star_zero _) (by simp [X.trace_val_eq_zero])

/-- The space of blocks is closed under multiplication by any matrix on the right. -/
lemma mul_mem_offDiagonalBlocks_right (hH : blockDiagonal m n ≤ H)
    {B : Matrix (Fin m) (Fin n) ℂ} (hB : B ∈ offDiagonalBlocks hH)
    (N : Matrix (Fin n) (Fin n) ℂ) : B * N ∈ offDiagonalBlocks hH := by
  refine Submodule.eq_top_iff'.mp (submodule_eq_top_of_one_mem_of_val_mem
    (W := (offDiagonalBlocks hH).comap (mulLeftLinearMap (Fin n) ℂ B)) (by simpa using hB)
      fun X => ?_) N
  refine ((offDiagonalBlocks hH).smul_mem_iff (neg_ne_zero.mpr Complex.I_ne_zero)).mp ?_
  simpa [mem_offDiagonalBlocks] using offDiagonal_smul_sub_mem hH hB (P := 0) (star_zero _)
    X.star_val_eq (by simp [X.trace_val_eq_zero])

/-- A subalgebra that contains the block diagonal generators and one nonzero block off-diagonal
  generator contains all the block off-diagonal generators. -/
lemma offDiagonal_mem_of_blockDiagonal_le (hH : blockDiagonal m n ≤ H)
    {B : Matrix (Fin m) (Fin n) ℂ} (hB : B ≠ 0) (hBH : offDiagonal B ∈ H)
    (C : Matrix (Fin m) (Fin n) ℂ) : offDiagonal C ∈ H := by
  obtain ⟨c, k, hck⟩ : ∃ c k, B c k ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  rw [← mem_offDiagonalBlocks hH, matrix_eq_sum_single C]
  refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun l _ => ?_
  have h := mul_mem_offDiagonalBlocks_right hH
    (mul_mem_offDiagonalBlocks hH ((mem_offDiagonalBlocks hH B).mpr hBH) (single d c (C d l)))
    (single k l (B c k)⁻¹)
  rwa [single_mul_mul_single, mul_inv_cancel_right₀ hck] at h

variable (m n) in
/-- The block diagonal subalgebra `su(m) ⊕ su(n) ⊕ u(1)` is a maximal subalgebra of
  `su(m + n)`. -/
lemma isCoatom_blockDiagonal : IsCoatom (blockDiagonal m n) := by
  refine ⟨fun h => ?_, fun H hH => ?_⟩
  · have h0 : offDiagonal (single 0 0 1) ∈ blockDiagonal m n := h ▸ LieSubalgebra.mem_top _
    simpa using h0 0 0
  · obtain ⟨X, hXH, hX⟩ := Set.exists_of_ssubset hH
    have hoff (Y : SULieAlgebra (m + n) ℂ) := hH.le (sub_offDiagonal_mem_blockDiagonal Y)
    set B := X.1.submatrix (Fin.castAdd n) (Fin.natAdd m) with hBX
    have hB : B ≠ 0 := fun h => hX (mem_blockDiagonal.mpr (congrFun₂ h))
    have hBH : offDiagonal B ∈ H := by simpa using H.sub_mem hXH (hoff X)
    exact eq_top_iff.mpr fun Y _ => sub_add_cancel Y (offDiagonal _) ▸
      H.add_mem (hoff Y) (offDiagonal_mem_of_blockDiagonal_le hH.le hB hBH _)

/-!

## C. Semisimple Lie algebras above the block diagonal subalgebra

On the block diagonal subalgebra, the trace of the first block vanishes on every bracket. It does
not vanish on the `u(1)`, so this subalgebra is not semisimple.

-/

/-- A semisimple Lie algebra whose image in `su(m + n)` contains the block diagonal subalgebra maps
  onto `su(m + n)`. -/
lemma surjective_of_blockDiagonal_le_range {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    [LieAlgebra.IsSemisimple ℝ G] {f : G →ₗ⁅ℝ⁆ SULieAlgebra (m + n) ℂ}
    (hf : blockDiagonal m n ≤ f.range) : Function.Surjective f := by
  refine (LieHom.range_eq_top f).mp (((isCoatom_blockDiagonal m n).le_iff.mp hf).resolve_right
    fun hrange => ?_)
  have hblock (x : G) : f x ∈ blockDiagonal m n := hrange ▸ f.mem_range_self x
  let φ : G →ₗ[ℝ] ℂ := ∑ c : Fin m, entryLinearMap ℝ ℂ (Fin.castAdd n c) (Fin.castAdd n c) ∘ₗ
    (submodule (m + n) ℂ).subtype ∘ₗ (f : G →ₗ[ℝ] SULieAlgebra (m + n) ℂ)
  have hφ (x : G) : φ x = ((f x).1.submatrix (Fin.castAdd n) (Fin.castAdd n)).trace := by
    simp [φ, trace]
  have hφ0 : φ = 0 := LieAlgebra.IsSemisimple.linearMap_eq_zero_of_forall_lie φ fun x y => by
    have h : (f ⁅x, y⁆).1.submatrix (Fin.castAdd n) (Fin.castAdd n) =
        Complex.I • ((f x).1.submatrix (Fin.castAdd n) (Fin.castAdd n) *
          (f y).1.submatrix (Fin.castAdd n) (Fin.castAdd n) -
            (f y).1.submatrix (Fin.castAdd n) (Fin.castAdd n) *
              (f x).1.submatrix (Fin.castAdd n) (Fin.castAdd n)) := by
      ext c d
      simp [Matrix.mul_apply, Fin.sum_univ_add, hblock x c, hblock y c]
    rw [hφ, h, trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]
  obtain ⟨X, hX, hP, -⟩ := exists_mem_blockDiagonal
    (P := ((m : ℝ)⁻¹ • 1 : Matrix (Fin m) (Fin m) ℂ))
    (Q := ((-(n : ℝ)⁻¹) • 1 : Matrix (Fin n) (Fin n) ℂ)) (by simp) (by simp) (by simp [NeZero.ne])
  obtain ⟨x, rfl⟩ := hf hX
  have h := hφ x
  simp [hφ0, show (f x).1.submatrix _ _ = _ from hP, NeZero.ne] at h

end SULieAlgebra
