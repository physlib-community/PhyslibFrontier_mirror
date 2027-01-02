/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.HomogeneousPolynomialRepresentation.Basic
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.RestMomentum
public import PhyslibFrontier.Relativity.SL2C.AxisAngleRotation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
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
entries contain the square root `√(j (j + 1) - m m')`. Reversing the order of the spin states
sends `m` to `-m`. It turns each spin matrix into minus its complex conjugate, up to signs. The
spin matrices are Hermitian, so they are observables.

The spin matrices obey the angular momentum commutation relations. The commutator of the spin
matrices along the axes `i` and `i + 1` is `I` times the spin matrix along the axis `i + 2`. The
square of the total spin is the sum of the squares of the three spin matrices. It is `j (j + 1)`
times the identity. The raising matrix `spinMatrix n 0 + I • spinMatrix n 1` raises the spin
component `m` along the z axis by one. The lowering matrix `spinMatrix n 0 - I • spinMatrix n 1`
lowers it by one. For spin one-half the spin matrices are half the Pauli matrices.

The spin matrix along the z axis generates the rotations about this axis. The spin `n / 2`
representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` of `SL(2, ℂ)` sends the lifted
rotation by the angle `θ` about the z axis to the matrix `exp (-(θ * I) • spinMatrix n 2)`. At
rest, the spatial components of the Pauli–Lubanski vector are the mass times the speed of light
times the spin.

The spin is a vector. Conjugating the spin matrices by the matrix of a spin rotation `A`, an
element of `SU(2)`, rotates them by the rotation of `A`. A rotation that turns the z axis into
another axis therefore turns the spin matrix along the z axis into the spin matrix along that axis.
With the lifted rotations by `π / 2` about the y axis and by `-π / 2` about the x axis, this shows
that the spin matrix along every coordinate axis generates the rotations about it. The lifted
rotation by `θ` about the axis `i` acts on the spin states by `exp (-(θ * I) • spinMatrix n i)`.

The spin component along any unit vector `u` is `∑ i, (u i : ℂ) • spinMatrix n i`. A rotation
turning the z axis into `u` conjugates it into the spin matrix along the z axis. So it has the same
characteristic polynomial, with roots `n / 2 - k` for `k = 0, 1, …, n`, and these are its possible
values. For each
value, the Lagrange basis polynomial of this value, applied to the spin component along `u`, is the
projection onto this value. It is not zero, since the value occurs.

## ii. Key results

- `lorentzAlgebra.spinMatrix` : the spin matrix along a coordinate axis.
- `lorentzAlgebra.spinMatrix_zero_apply` : the entries of the spin matrix along the x axis.
- `lorentzAlgebra.spinMatrix_one_apply` : the entries of the spin matrix along the y axis.
- `lorentzAlgebra.spinMatrix_two` : the spin matrix along the z axis is diagonal, with the
  spin components as entries.
- `lorentzAlgebra.spinMatrix_apply_rev_rev` : reversing the order of the spin states turns each
  spin matrix into minus its complex conjugate, up to signs.
- `lorentzAlgebra.isHermitian_spinMatrix` : the spin matrices are Hermitian.
- `lorentzAlgebra.spinMatrix_mul_spinMatrix_sub_spinMatrix_mul_spinMatrix` : the angular
  momentum commutation relations.
- `lorentzAlgebra.sum_spinMatrix_mul_self` : the square of the total spin is `j (j + 1)`.
- `lorentzAlgebra.spinMatrix_zero_add_I_smul_spinMatrix_one_apply` and
  `lorentzAlgebra.spinMatrix_zero_sub_I_smul_spinMatrix_one_apply` : the entries of the raising
  and lowering matrices.
- `lorentzAlgebra.spinMatrix_eq_half_smul_pauliMatrix` : for spin one-half the spin matrices are
  half the Pauli matrices.
- `lorentzAlgebra.sum_smul_spinMatrix_one_mul_self` : for spin one-half the square of the spin
  component along a vector `u` is a quarter of the squared length of `u`.
- `lorentzAlgebra.exp_neg_mul_I_smul_spinMatrix_two` : the spin matrix along the z axis
  generates the rotations about this axis.
- `lorentzAlgebra.sum_toLorentzGroup_smul_spinMatrix` : the spin matrices transform as a vector
  under spin rotations.
- `lorentzAlgebra.exp_neg_mul_I_smul_spinMatrix` : the spin matrix along each coordinate axis
  generates the rotations about this axis.
- `lorentzAlgebra.injective_diag_spinMatrix_two` : the `n + 1` spin components along the z axis
  are all different.
- `lorentzAlgebra.charpoly_sum_smul_spinMatrix` : the characteristic polynomial of the spin
  component along a unit vector.
- `lorentzAlgebra.spectrum_sum_smul_spinMatrix` : the spin component along a unit vector takes the
  values `n / 2 - k`, for `k = 0, 1, …, n`.
- `lorentzAlgebra.aeval_sum_smul_spinMatrix_basis_ne_zero` : the projection onto each of these
  values is not zero.

## iii. Table of contents

- A. The spin matrices
- B. The entries of the spin matrices
- C. The spin matrices are Hermitian
- D. The commutation relations and the total spin
- E. The raising and lowering matrices
- F. Spin one-half
- G. Rotations and the Pauli–Lubanski vector
- H. Spin rotations of the spin matrices
- I. The spin component along a unit vector

## iv. References

* Wikipedia contributors, Spin (physics), section Higher spins (the entries `(S_x)_{ab}`,
  `(S_y)_{ab}` and `(S_z)_{ab}` of the spin matrices for spin `s`, with `ħ = 1`; the row `l` and
  the column `k` here are `a = l + 1` and `b = k + 1`).
  <https://en.wikipedia.org/wiki/Spin_(physics)#Higher_spins>. [ref: wikipedia_spin_physics]
* Wikipedia contributors, Angular momentum operator, section Commutation relations (the
  commutation relations of the components), section Quantization, subsection Derivation using
  ladder operators (the raising and lowering operators, `J² = ħ² j (j + 1)`), and section Angular
  momentum as the generator of rotations (the rotation `exp(-I φ J_n / ħ)`).
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Commutation_relations>,
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Derivation_using_ladder_operators>,
  <https://en.wikipedia.org/wiki/Angular_momentum_operator#Angular_momentum_as_the_generator_of_rotations>.
  [ref: wikipedia_angular_momentum_operator]
* Wikipedia contributors, Frobenius covariant, section Formal definition (the projections onto the
  eigenspaces of a matrix as Lagrange polynomials with the matrix as argument).
  <https://en.wikipedia.org/wiki/Frobenius_covariant#Formal_definition>.
  [ref: wikipedia_frobenius_covariant]
* Wikipedia contributors, Cayley–Hamilton theorem (every square matrix solves its characteristic
  equation). <https://en.wikipedia.org/wiki/Cayley%E2%80%93Hamilton_theorem>.
  [ref: wikipedia_cayley_hamilton_theorem]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Complex PauliMatrix MatrixGroups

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

/-- Reversing the order of the spin states of a particle of spin `n / 2` turns each spin matrix into
minus its complex conjugate, up to alternating signs. -/
lemma spinMatrix_apply_rev_rev (n : ℕ) (i : Fin 3) (l k : Fin (n + 1)) :
    spinMatrix n i l.rev k.rev = -((-1 : ℂ) ^ ((l : ℕ) + k) * star (spinMatrix n i l k)) := by
  have hl : (l.rev : ℕ) = n - l := by rw [Fin.val_rev]; omega
  have hk : (k.rev : ℕ) = n - k := by rw [Fin.val_rev]; omega
  have hlk : ((n : ℝ) / 2 - (n - k)) * (n / 2 - (n - l)) = (n / 2 - k) * (n / 2 - l) := by ring
  match i with
  | 0 =>
    rw [spinMatrix_zero_apply, spinMatrix_zero_apply, hl, hk, Nat.cast_sub l.is_le,
      Nat.cast_sub k.is_le, hlk]
    split_ifs with h1 h2 h2 <;> try omega
    · rw [(Nat.odd_iff.2 (by omega) : Odd ((l : ℕ) + k)).neg_one_pow]
      simp
    · simp
  | 1 =>
    rw [spinMatrix_one_apply, spinMatrix_one_apply, hl, hk, Nat.cast_sub l.is_le,
      Nat.cast_sub k.is_le, hlk]
    split_ifs with h1 h2 h3 h2 h3 h2 h3 <;> try omega
    · rw [(Nat.odd_iff.2 (by omega) : Odd ((l : ℕ) + k)).neg_one_pow]
      simp only [neg_mul, star_mul', star_div₀, RCLike.star_def, conj_I, star_ofNat, conj_ofReal,
        one_mul, neg_neg]
      ring
    · rw [(Nat.odd_iff.2 (by omega) : Odd ((l : ℕ) + k)).neg_one_pow]
      simp only [neg_mul, star_neg, star_mul', star_div₀, RCLike.star_def, conj_I, star_ofNat,
        conj_ofReal, mul_neg, one_mul, neg_neg]
      ring
    · simp
  | 2 =>
    rw [spinMatrix_two, diagonal_apply, diagonal_apply]
    by_cases h : l = k
    · subst h
      simp only [↓reduceIte]
      rw [hl, Nat.cast_sub l.is_le, ← two_mul, pow_mul]
      simp only [even_two, Even.neg_pow, one_pow, star_sub, star_div₀, star_natCast, star_ofNat,
        one_mul, neg_sub]
      ring
    · simp [h]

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

/-!

## D. The commutation relations and the total spin

-/

/-- The spin matrices of a particle of spin `n / 2` obey the angular momentum commutation
relations. The commutator of the spin matrices along the axes `i` and `i + 1` is the imaginary unit
`I` times the spin matrix along the axis `i + 2`. -/
lemma spinMatrix_mul_spinMatrix_sub_spinMatrix_mul_spinMatrix (n : ℕ) (i : Fin 3) :
    spinMatrix n i * spinMatrix n (i + 1) - spinMatrix n (i + 1) * spinMatrix n i =
      I • spinMatrix n (i + 2) := by
  have h := congrArg (LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n)
    (Lorentz.SL2C.spinStateBasis n))
    ((homogeneousPolynomialRepresentation n).map_lie (rotation i) (rotation (i + 1)))
  rw [lie_rotation_rotation, Ring.lie_def, map_sub, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul] at h
  rw [spinMatrix, spinMatrix, spinMatrix, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub,
    ← h, smul_smul, I_mul_I]

/-- The square of the total spin of a particle of spin `j = n / 2`, the sum of the squares of the
spin matrices along the three coordinate axes, is `j (j + 1)` times the identity. -/
lemma sum_spinMatrix_mul_self (n : ℕ) :
    ∑ i, spinMatrix n i * spinMatrix n i = ((n / 2 : ℂ) * (n / 2 + 1)) • 1 := by
  have h := congrArg (LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n)
    (Lorentz.SL2C.spinStateBasis n)) (sum_homogeneousPolynomialRepresentation_rotation_mul_self n)
  simp only [map_sum, LinearMap.toMatrix_mul, map_smul, LinearMap.toMatrix_one] at h
  simp only [spinMatrix, smul_mul_smul_comm, I_mul_I, ← Finset.smul_sum, h, smul_smul]
  congr 1
  ring

/-!

## E. The raising and lowering matrices

-/

/-- The raising matrix `spinMatrix n 0 + I • spinMatrix n 1` raises the spin component along the
z axis by one. The spin states with indices `k` and `l` have the spin components `m = n / 2 - k`
and `m' = n / 2 - l`. The entry between them is `√(j (j + 1) - m m')` when `m' = m + 1`, with
`j = n / 2`. Otherwise it is zero. -/
lemma spinMatrix_zero_add_I_smul_spinMatrix_one_apply (n : ℕ) (l k : Fin (n + 1)) :
    (spinMatrix n 0 + I • spinMatrix n 1) l k =
      if (l : ℕ) + 1 = k then
        (√((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ)
      else 0 := by
  rw [Matrix.add_apply, Matrix.smul_apply, spinMatrix_zero_apply, spinMatrix_one_apply, smul_eq_mul]
  split_ifs <;> (try omega) <;> simp_all
  all_goals first
    | linear_combination (norm := ring1)
        (-1 / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq
    | linear_combination (norm := ring1)
        (1 / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq

/-- The lowering matrix `spinMatrix n 0 - I • spinMatrix n 1` lowers the spin component along the
z axis by one. The spin states with indices `k` and `l` have the spin components `m = n / 2 - k`
and `m' = n / 2 - l`. The entry between them is `√(j (j + 1) - m m')` when `m' = m - 1`, with
`j = n / 2`. Otherwise it is zero. -/
lemma spinMatrix_zero_sub_I_smul_spinMatrix_one_apply (n : ℕ) (l k : Fin (n + 1)) :
    (spinMatrix n 0 - I • spinMatrix n 1) l k =
      if (k : ℕ) + 1 = l then
        (√((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ)
      else 0 := by
  rw [Matrix.sub_apply, Matrix.smul_apply, spinMatrix_zero_apply, spinMatrix_one_apply, smul_eq_mul]
  split_ifs <;> (try omega) <;> simp_all
  all_goals first
    | linear_combination (norm := ring1)
        (1 / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq
    | linear_combination (norm := ring1)
        (-1 / 2 * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) : ℂ) * I_sq

/-!

## F. Spin one-half

-/

/-- For spin one-half, `n = 1`, the spin matrix along the axis `i` is half the Pauli matrix
`σ (Sum.inr i)` of this axis. -/
lemma spinMatrix_eq_half_smul_pauliMatrix (i : Fin 3) :
    spinMatrix 1 i = (1 / 2 : ℂ) • σ (Sum.inr i) := by
  ext l k
  match i with
  | 0 =>
    rw [spinMatrix_zero_apply, Matrix.smul_apply, pauliMatrix_inr_zero]
    fin_cases l <;> fin_cases k <;> norm_num
  | 1 =>
    rw [spinMatrix_one_apply, Matrix.smul_apply, pauliMatrix_inr_one]
    fin_cases l <;> fin_cases k <;> norm_num <;> ring
  | 2 =>
    rw [spinMatrix_two, Matrix.smul_apply, pauliMatrix_inr_two]
    fin_cases l <;> fin_cases k <;> norm_num

/-- For spin one-half, the square of the spin component along a real three-vector `u` is a quarter
of the squared length of `u`. -/
lemma sum_smul_spinMatrix_one_mul_self (u : Fin 3 → ℝ) :
    (∑ i, (u i : ℂ) • spinMatrix 1 i) * (∑ i, (u i : ℂ) • spinMatrix 1 i) =
      ((∑ i, u i ^ 2) / 4 : ℂ) • 1 := by
  have h : ∑ i, (u i : ℂ) • spinMatrix 1 i = (1 / 2 : ℂ) • vectorMatrix u := by
    simp only [spinMatrix_eq_half_smul_pauliMatrix, smul_comm (u _ : ℂ) (1 / 2 : ℂ),
      ← Finset.smul_sum, vectorMatrix_eq_sum]
  rw [h, Matrix.smul_mul, Matrix.mul_smul, vectorMatrix_sq, smul_smul, ← Complex.coe_smul,
    smul_smul]
  push_cast
  ring_nf

/-!

## G. Rotations and the Pauli–Lubanski vector

-/

/-- The spin matrix along the z axis generates the rotations about this axis. The exponential
`exp (-(θ * I) • spinMatrix n 2)`, with `I` the imaginary unit, is the matrix of the lifted rotation
by the angle `θ` about the z axis on the spin states of spin `n / 2`. -/
lemma exp_neg_mul_I_smul_spinMatrix_two (n : ℕ) (θ : ℝ) :
    NormedSpace.exp (-(θ * I) • spinMatrix n 2) =
      LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
        (Lorentz.SL2C.homogeneousPolynomialRepresentation n (Lorentz.SL2C.rotationAxis 2 θ)) := by
  rw [spinMatrix_two, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  ext l k
  rw [LinearMap.toMatrix_apply,
    Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_spinStateBasis, map_smul,
    Module.Basis.repr_self, _root_.smul_apply, Finsupp.single_apply, diagonal_apply]
  rcases eq_or_ne k l with rfl | h
  · simp only [↓reduceIte, smul_eq_mul, mul_one, Pi.smul_apply, ← Complex.exp_eq_exp_ℂ]
    congr 1
    push_cast
    ring
  · simp [h.symm]

/-- At rest, the spatial components of the Pauli–Lubanski vector are the mass times the speed of
light times the spin. For a particle of spin `n / 2`, mass `m` and the speed of light `c`, the
imaginary unit `I` times the matrix of the Pauli–Lubanski component along the axis `i` is
`m * c.val` times the spin matrix along this axis. -/
lemma I_smul_toMatrix_homogeneousPolynomialRepresentation_pauliLubanski_restMomentum_inr
    (n : ℕ) (c : SpeedOfLight) (m : ℝ) (i : Fin 3) :
    I • LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
        (homogeneousPolynomialRepresentation n
          (pauliLubanski (Lorentz.Vector.restMomentum c m) (Sum.inr i))) =
      (m * c.val : ℂ) • spinMatrix n i := by
  rw [pauliLubanski_restMomentum_inr, map_smul, LinearMapClass.map_smul_of_tower, spinMatrix,
    smul_comm, ← Complex.coe_smul]
  push_cast
  rfl

/-!

## H. Spin rotations of the spin matrices

-/
/-- The spin matrices of a particle of spin `n / 2` transform as a vector under spin rotations. Let
`A` be an `SL(2, ℂ)` matrix in `SU(2)`. The sum over the axes `j` of the entry in row `j` and column
`i` of its rotation times the spin matrix along the axis `j` is the spin matrix along the axis `i`
conjugated by the matrix of `A` on the spin states. -/
lemma sum_toLorentzGroup_smul_spinMatrix (n : ℕ) {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    ∑ j, ((Lorentz.SL2C.toLorentzGroup A).1 (Sum.inr j) (Sum.inr i) : ℂ) • spinMatrix n j =
      LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
          (Lorentz.SL2C.homogeneousPolynomialRepresentation n A) * spinMatrix n i *
        LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
          (Lorentz.SL2C.homogeneousPolynomialRepresentation n A⁻¹) := by
  have h := congrArg (LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n)
    (Lorentz.SL2C.spinStateBasis n))
    ((homogeneousPolynomialRepresentation_adjointAction n A (rotation i)).symm.trans
      (homogeneousPolynomialRepresentation_adjointAction_rotation n hA i))
  simp only [LinearMap.toMatrix_mul, map_sum] at h
  rw [spinMatrix, Matrix.mul_smul, Matrix.smul_mul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [spinMatrix, smul_comm, Complex.coe_smul, LinearMapClass.map_smul_of_tower]

/-- The spin component along a turned z axis generates the rotations about that axis. Let `A` be
an `SL(2, ℂ)` matrix in `SU(2)`. Its rotation turns the z axis into the axis given by the column
`2` of the rotation. Take the exponential of `-(θ * I)` times the spin matrix along this axis, with
`I` the imaginary unit. It is the matrix on the spin states of the lifted rotation by the angle
`θ` about the z axis, conjugated by `A`. -/
lemma exp_neg_mul_I_smul_sum_toLorentzGroup_smul_spinMatrix (n : ℕ) {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (θ : ℝ) :
    NormedSpace.exp (-(θ * I) • ∑ j, ((Lorentz.SL2C.toLorentzGroup A).1 (Sum.inr j) (Sum.inr 2) :
        ℂ) • spinMatrix n j) =
      LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
        (Lorentz.SL2C.homogeneousPolynomialRepresentation n
          (A * Lorentz.SL2C.rotationAxis 2 θ * A⁻¹)) := by
  have hU := Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_mul_inv n A
  rw [sum_toLorentzGroup_smul_spinMatrix n hA, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.inv_eq_right_inv hU, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ hU),
    Matrix.inv_eq_right_inv hU, exp_neg_mul_I_smul_spinMatrix_two, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul, ← map_mul, ← map_mul]

/-- The spin matrix along each coordinate axis generates the rotations about that axis. The
exponential `exp (-(θ * I) • spinMatrix n i)`, with `I` the imaginary unit, is the matrix of the
lifted rotation by the angle `θ` about the axis `i` on the spin states of spin `n / 2`. -/
lemma exp_neg_mul_I_smul_spinMatrix (n : ℕ) (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp (-(θ * I) • spinMatrix n i) =
      LinearMap.toMatrix (Lorentz.SL2C.spinStateBasis n) (Lorentz.SL2C.spinStateBasis n)
        (Lorentz.SL2C.homogeneousPolynomialRepresentation n (Lorentz.SL2C.rotationAxis i θ)) := by
  match i with
  | 0 =>
    have h := exp_neg_mul_I_smul_sum_toLorentzGroup_smul_spinMatrix n
      (Lorentz.SL2C.rotationAxis_mem_specialUnitaryGroup 1 (Real.pi / 2)) θ
    simpa [Lorentz.SL2C.toLorentzGroup_rotationAxis_inr_inr, Fin.sum_univ_three,
      Lorentz.SL2C.rotationAxis_one_mul_rotationAxis_two_mul_inv] using h
  | 1 =>
    have h := exp_neg_mul_I_smul_sum_toLorentzGroup_smul_spinMatrix n
      (Lorentz.SL2C.rotationAxis_mem_specialUnitaryGroup 0 (-(Real.pi / 2))) θ
    simpa [Lorentz.SL2C.toLorentzGroup_rotationAxis_inr_inr, Fin.sum_univ_three,
      Lorentz.SL2C.rotationAxis_zero_mul_rotationAxis_two_mul_inv] using h
  | 2 => exact exp_neg_mul_I_smul_spinMatrix_two n θ

/-!

## I. The spin component along a unit vector

-/

/-- The diagonal entries of the spin matrix along the z axis for spin `n / 2` are the spin
components `n / 2 - k`, for `k = 0, 1, …, n`, of the spin states along the z axis. -/
lemma diag_spinMatrix_two (n : ℕ) :
    (spinMatrix n 2).diag = fun k : Fin (n + 1) => (n / 2 : ℂ) - k := by
  rw [spinMatrix_two, diag_diagonal]

/-- The `n + 1` spin components along the z axis of the spin states of a particle of spin `n / 2`
are all different. -/
lemma injective_diag_spinMatrix_two (n : ℕ) : Function.Injective (spinMatrix n 2).diag := by
  rw [diag_spinMatrix_two]
  exact fun a b h => Fin.ext (by simpa using h)

/-- The spin component of a particle of spin `n / 2` along any unit vector `u` has the same
characteristic polynomial as the spin component along the z axis, with roots `n / 2 - k`, for
`k = 0, 1, …, n`. -/
lemma charpoly_sum_smul_spinMatrix (n : ℕ) {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, (u i : ℂ) • spinMatrix n i).charpoly =
      ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k)) := by
  obtain ⟨A, hA, hu', -⟩ := Lorentz.SL2C.exists_mul_rotationAxis_two_mul_inv_eq u hu 0
  have h := sum_toLorentzGroup_smul_spinMatrix n hA 2
  simp only [hu'] at h
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_inv_mul, Matrix.one_mul,
    spinMatrix_two, Matrix.charpoly_diagonal]

/-- The spin component of a particle of spin `n / 2` along a unit vector `u` solves its
characteristic equation. -/
lemma aeval_sum_smul_spinMatrix_prod_eq_zero (n : ℕ) {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    Polynomial.aeval (∑ i, (u i : ℂ) • spinMatrix n i)
      (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k))) = 0 := by
  rw [← charpoly_sum_smul_spinMatrix n hu]
  exact Matrix.aeval_self_charpoly _

/-- The possible values of the spin component of a particle of spin `n / 2` along any unit vector
are `n / 2 - k`, for `k = 0, 1, …, n`, as along the z axis. -/
lemma spectrum_sum_smul_spinMatrix (n : ℕ) {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    spectrum ℂ (∑ i, (u i : ℂ) • spinMatrix n i) =
      Set.range fun k : Fin (n + 1) => (n / 2 : ℂ) - k := by
  ext a
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_sum_smul_spinMatrix n hu,
    Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- For a particle of spin `n / 2`, the projection onto each spin component `n / 2 - l` along a unit
vector `u`, for `l = 0, 1, …, n`, is not zero. -/
lemma aeval_sum_smul_spinMatrix_basis_ne_zero (n : ℕ) {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (l : Fin (n + 1)) :
    Polynomial.aeval (∑ i, (u i : ℂ) • spinMatrix n i)
      (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l) ≠ 0 := by
  intro h
  have hl : (n / 2 : ℂ) - l ∈ spectrum ℂ (∑ i, (u i : ℂ) • spinMatrix n i) := by
    rw [spectrum_sum_smul_spinMatrix n hu]
    exact ⟨l, rfl⟩
  have h1 := spectrum.subset_polynomial_aeval _
    (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l) ⟨_, hl, rfl⟩
  rw [h, spectrum.zero_eq, Set.mem_singleton_iff] at h1
  beta_reduce at h1
  rw [Lagrange.eval_basis_self (v := fun k : Fin (n + 1) => (n / 2 : ℂ) - k)
    (diag_spinMatrix_two n ▸ injective_diag_spinMatrix_two n).injOn (Finset.mem_univ l)] at h1
  exact one_ne_zero h1

end lorentzAlgebra
