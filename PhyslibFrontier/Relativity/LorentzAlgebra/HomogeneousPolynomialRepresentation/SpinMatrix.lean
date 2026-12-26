/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.HomogeneousPolynomialRepresentation.Basic
/-!

# The spin matrices of a particle of spin `n / 2`

## i. Overview

A particle of spin `j = n / 2` has `n + 1` spin states. The state with index `k = 0, 1, …, n` in the
orthonormal basis `Lorentz.SL2C.spinStateBasis n` has the spin component `m = n / 2 - k` along the
z axis. In this basis the spin component along each coordinate axis is a matrix with `n + 1` rows
and columns. This is the spin matrix `spinMatrix n i` along the axis `i`. It is in units of `ℏ`.
The axes `0`, `1` and `2` are the x, y and z axes.

Spin generates rotations. The spin matrix along an axis is therefore the imaginary unit `I` times
the matrix of the rotation generator about this axis, in the representation
`lorentzAlgebra.homogeneousPolynomialRepresentation n` of the Lorentz algebra.

The spin matrix along the z axis is diagonal, with the spin components `m` as its entries. Those
along the x and y axes only connect states whose spin components `m` and `m'` differ by one. Their
entries contain the square root `√(j (j + 1) - m m')`. The spin matrices are Hermitian, so they are
observables.

## ii. Key results

- `lorentzAlgebra.spinMatrix` : the spin matrix along a coordinate axis.
- `lorentzAlgebra.spinMatrix_zero_apply` : the entries of the spin matrix along the x axis.
- `lorentzAlgebra.spinMatrix_one_apply` : the entries of the spin matrix along the y axis.
- `lorentzAlgebra.spinMatrix_two` : the spin matrix along the z axis is diagonal, with the
  spin components as entries.
- `lorentzAlgebra.isHermitian_spinMatrix` : the spin matrices are Hermitian.

## iii. Table of contents

- A. The spin matrices
- B. The entries of the spin matrices
- C. The spin matrices are Hermitian

## iv. References

* Wikipedia contributors, Spin (physics), section Higher spins (the entries `(S_x)_{ab}`,
  `(S_y)_{ab}` and `(S_z)_{ab}` of the spin matrices for spin `s`, with `ħ = 1`; the row `l` and
  the column `k` here are `a = l + 1` and `b = k + 1`).
  <https://en.wikipedia.org/wiki/Spin_(physics)#Higher_spins>. [ref: wikipedia_spin_physics]

-/

@[expose] public section

open Matrix Complex PauliMatrix

namespace lorentzAlgebra

/-!

## A. The spin matrices

-/

/-- The spin matrix of a particle of spin `n / 2` along the coordinate axis `i`, in units of `ℏ` and
in the orthonormal basis of spin states. It is the imaginary unit times the matrix of the rotation
generator about this axis. -/
noncomputable def spinMatrix (n : ℕ) (i : Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  I • LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
    (homogeneousPolynomialRepresentation n (rotation i))

/-!

## B. The entries of the spin matrices

-/

/-- The entries of the spin matrix along the x axis for spin `j = n / 2`. The spin states with
indices `k` and `l` have the spin components `m = n / 2 - k` and `m' = n / 2 - l` along the z axis.
The entry between them is `(1 / 2) √(j (j + 1) - m m')` when `m` and `m'` differ by one. Otherwise
it is zero. -/
lemma spinMatrix_zero_apply (n : ℕ) (l k : Fin (n + 1)) :
    spinMatrix n 0 l k =
      if (l : ℕ) + 1 = k ∨ (k : ℕ) + 1 = l then
        (1 / 2 : ℂ) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else 0 := by
  rw [spinMatrix, Matrix.smul_apply, toMatrix_homogeneousPolynomialRepresentation_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_zero]
  split_ifs <;> simp_all
  all_goals
    linear_combination
      (-1 / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq

/-- The entries of the spin matrix along the y axis for spin `j = n / 2`. The spin states with
indices `k` and `l` have the spin components `m = n / 2 - k` and `m' = n / 2 - l` along the z axis.
The entry in row `l` and column `k` is `-(I / 2) √(j (j + 1) - m m')` when `m' = m + 1`, with `I`
the imaginary unit. It is minus this when `m' = m - 1`. Otherwise it is zero. -/
lemma spinMatrix_one_apply (n : ℕ) (l k : Fin (n + 1)) :
    spinMatrix n 1 l k =
      if (l : ℕ) + 1 = k then
        -(I / 2) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else if (k : ℕ) + 1 = l then
        (I / 2) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else 0 := by
  rw [spinMatrix, Matrix.smul_apply, toMatrix_homogeneousPolynomialRepresentation_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_one]
  split_ifs <;> try simp_all
  · linear_combination
      (I / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq
  · linear_combination
      (-I / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq

/-- The spin matrix along the z axis for spin `n / 2` is diagonal. Its entry for the spin state
with index `k` is the spin component `n / 2 - k` of this state along the z axis. -/
lemma spinMatrix_two (n : ℕ) :
    spinMatrix n 2 = diagonal fun k : Fin (n + 1) => (n / 2 - k : ℂ) := by
  ext l k
  rw [spinMatrix, Matrix.smul_apply, toMatrix_homogeneousPolynomialRepresentation_apply,
    diagonal_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_two]
  split_ifs with h
  · subst h
    linear_combination (-(n / 2 - l) : ℂ) * I_sq
  · rfl

/-!

## C. The spin matrices are Hermitian

-/

/-- The spin matrices of a particle of spin `n / 2` are Hermitian, so the spin component along each
coordinate axis is an observable. -/
lemma isHermitian_spinMatrix (n : ℕ) (i : Fin 3) : (spinMatrix n i).IsHermitian := by
  ext l k
  rw [conjTranspose_apply]
  match i with
  | 0 =>
    rw [spinMatrix_zero_apply, spinMatrix_zero_apply, mul_comm (_ - (k : ℝ))]
    split_ifs <;> (try omega) <;> simp
  | 1 =>
    rw [spinMatrix_one_apply, spinMatrix_one_apply, mul_comm (_ - (k : ℝ))]
    split_ifs <;> (try omega) <;> simp <;> ring
  | 2 =>
    rw [spinMatrix_two, diagonal_apply, diagonal_apply]
    rcases eq_or_ne l k with rfl | h
    · simp
    · simp [h, h.symm]

end lorentzAlgebra
