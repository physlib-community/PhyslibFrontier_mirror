/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Mathematics.Modules.SphericalBasisMatrix
/-!

# The Pauli vector

## i. Overview

Physlib's `PauliMatrix.vectorMatrix` is the Pauli vector `a⃗·σ⃗` of a real three-vector `a⃗`, the
sum of the spatial Pauli matrices weighted by the components of `a⃗`. With the identity Pauli
matrix it writes a four-vector as a two by two complex matrix.

In this module we record that the Pauli vector is linear in the three-vector, traceless and
Hermitian, and that the Pauli vector of a unit vector along an axis is the Pauli matrix of that
axis. Together with Physlib's commutator and anticommutator of Pauli vectors, these facts give
the representation of the Lorentz algebra on left-handed Weyl spinors. It is in
`PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation`. We also show that
contracting the components `v μ` of a four-vector with all four Pauli matrices `σ μ` gives `v⁰`
times the identity plus the Pauli vector of its spatial components, the matrix `v⁰ + v⃗·σ⃗`. With
Physlib's `vectorMatrix_sq` this gives the determinant of the matrix of a four-vector, in
`PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.ToHermitianMatrix`.

The product of the Pauli matrices of two consecutive axes, taken in cyclic order, is the
imaginary unit times the Pauli matrix of the third axis: `σ_x σ_y = I σ_z` and its cyclic
permutations. It gives the rotation generators on Dirac spinors as products of two spatial gamma
matrices, in `PhyslibFrontier.Relativity.LorentzAlgebra.DiracRepresentation`.

Each Pauli matrix squares to the identity, so its cube is itself. The exponential of a real
multiple of a Pauli matrix then collects into a hyperbolic cosine and sine: these are the boosts
of Weyl spinors. The exponential of the imaginary unit `I` times a real multiple collects into a
cosine and sine: these are the spin rotations. Both are in
`PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation`. We also write the three
spatial Pauli matrices out explicitly. They are used to write the lifted rotations and boosts
with the Pauli matrix of their axis
(`Lorentz.SL2C.coe_rotationAxis_eq_smul_one_sub_smul_pauliMatrix` and
`Lorentz.SL2C.coe_boostAxis_eq_smul_one_add_smul_pauliMatrix`).

A complex polarization vector `u` of a massive spin-one particle at rest gives the matrix
`(I / 2) • ((∑ i, u i • σ (Sum.inr i)) * σ (Sum.inr 1))`, with `I` the imaginary unit. It is a
symmetric spinor with two left-handed indices. Its entries are the spherical components
`Matrix.sphericalBasisMatrix *ᵥ u` of `u`. The first and last spherical components, divided by
`√2`, are on its diagonal. The middle one, divided by `2`, is off the diagonal. This matches the
spin-one representation on polarization vectors with the spin `1` representation on spin states,
in `Lorentz.Vector.spinOneEquiv`.

## ii. Key results

- `PauliMatrix.vectorMatrix_zero` : the Pauli vector of the zero three-vector is zero.
- `PauliMatrix.vectorMatrix_add`, `PauliMatrix.vectorMatrix_sub` and
  `PauliMatrix.vectorMatrix_smul` : the Pauli vector is linear in the three-vector.
- `PauliMatrix.vectorMatrix_single` : the Pauli vector of a unit vector is a Pauli matrix.
- `PauliMatrix.trace_vectorMatrix` : the Pauli vector is traceless.
- `PauliMatrix.conjTranspose_vectorMatrix` : the Pauli vector is Hermitian.
- `PauliMatrix.sum_pauliMatrix_eq_smul_one_add_vectorMatrix` : `v⁰ + v⃗·σ⃗` written with
  Physlib's Pauli vector `vectorMatrix`.
- `PauliMatrix.pauliMatrix_inr_add_one_mul_inr_add_two` : `σ_x σ_y = I σ_z` and its cyclic
  permutations.
- `PauliMatrix.pauliMatrix_pow_three` : the cube of a Pauli matrix is the Pauli matrix.
- `PauliMatrix.smul_sum_pauliMatrix_mul_pauliMatrix_inr_one` : the spinor of a polarization
  vector in terms of its spherical components.

## iii. Table of contents

- A. The Pauli vector of a three-vector
- B. Contractions with four-vector components
- C. Products of Pauli matrices
- D. The explicit spatial Pauli matrices and their cubes
- E. The spinor of a polarization vector

## iv. References

* Wikipedia, Pauli matrices, section Pauli vectors, for the Pauli vector `a⃗·σ⃗` and, in its
  subsection Pauli 4-vector, for writing a four-vector with all four Pauli matrices.
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]
* Wikipedia, Spherical basis, section "Basis definition", for the spherical components of a
  polarization vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public section

open Matrix

namespace PauliMatrix

/-!

## A. The Pauli vector of a three-vector

-/

/-- Physlib's Pauli vector `a⃗·σ⃗` of the zero three-vector is the zero matrix. -/
@[simp]
lemma vectorMatrix_zero : vectorMatrix 0 = 0 := by
  simp [vectorMatrix]

/-- The Pauli vector of a sum of two three-vectors is the sum of their Pauli vectors. -/
lemma vectorMatrix_add (a b : Fin 3 → ℝ) :
    vectorMatrix (a + b) = vectorMatrix a + vectorMatrix b := by
  simp [vectorMatrix, Finset.sum_add_distrib, add_smul]

/-- The Pauli vector of a difference of two three-vectors is the difference of their Pauli
vectors. -/
lemma vectorMatrix_sub (a b : Fin 3 → ℝ) :
    vectorMatrix (a - b) = vectorMatrix a - vectorMatrix b := by
  simp [vectorMatrix, Finset.sum_sub_distrib, sub_smul]

/-- Rescaling a three-vector by a real number rescales its Pauli vector by the same number. -/
lemma vectorMatrix_smul (r : ℝ) (a : Fin 3 → ℝ) :
    vectorMatrix (r • a) = (r : ℂ) • vectorMatrix a := by
  simp only [vectorMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- The Pauli vector of the unit three-vector along the axis `i` is the Pauli matrix of that
axis. -/
lemma vectorMatrix_single (i : Fin 3) : vectorMatrix (Pi.single i 1) = σ (Sum.inr i) := by
  simp [vectorMatrix, Pi.single_apply]

/-- The Pauli vector of a three-vector is traceless, since each spatial Pauli matrix is. -/
lemma trace_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a).trace = 0 := by
  have h (i : Fin 3) : (σ (Sum.inr i)).trace = 0 := by
    rw [← one_mul (σ (Sum.inr i)), ← pauliMatrix_inl_zero_eq_one]
    fin_cases i
    · exact σ0_σ1_trace
    · exact σ0_σ2_trace
    · exact σ0_σ3_trace
  simp [vectorMatrix, Matrix.trace_sum, Matrix.trace_smul, h]

/-- The Pauli vector of a real three-vector is a Hermitian matrix, since each Pauli matrix is. -/
lemma conjTranspose_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a)ᴴ = vectorMatrix a := by
  simp [vectorMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    pauliMatrix_selfAdjoint]

/-!

## B. Contractions with four-vector components

-/

/-- The matrix `v⁰ + v⃗·σ⃗`, built from the components `v μ` of a four-vector, is `v⁰` times the
identity plus Physlib's Pauli vector `vectorMatrix` of the spatial components. -/
lemma sum_pauliMatrix_eq_smul_one_add_vectorMatrix (v : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, v μ • σ μ = v (Sum.inl 0) • 1 + vectorMatrix (fun i => v (Sum.inr i)) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    pauliMatrix_inl_zero_eq_one, vectorMatrix, Complex.coe_smul]

/-!

## C. Products of Pauli matrices

-/

/-- The Pauli matrices of two consecutive axes, in the cyclic order `x, y, z`, multiply to the
imaginary unit `I` times the Pauli matrix of the remaining axis. The axis `i` is that remaining
axis. So `σ_x σ_y = I σ_z`, `σ_y σ_z = I σ_x` and `σ_z σ_x = I σ_y`. -/
lemma pauliMatrix_inr_add_one_mul_inr_add_two (i : Fin 3) :
    σ (Sum.inr (i + 1)) * σ (Sum.inr (i + 2)) = Complex.I • σ (Sum.inr i) := by
  rw [← vectorMatrix_single, ← vectorMatrix_single, ← vectorMatrix_single,
    vectorMatrix_mul_vectorMatrix]
  have hd : (Pi.single (i + 1) (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single (i + 2) 1 = 0 := by
    fin_cases i <;> simp [dotProduct, Pi.single_apply]
  have hc : (Pi.single (i + 1) (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single (i + 2) 1 = Pi.single i 1 := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [cross_apply]
  rw [hd, hc]
  simp

/-!

## D. The explicit spatial Pauli matrices and their cubes

-/

/-- The Pauli matrix of the `x` axis is `!![0, 1; 1, 0]`. -/
lemma pauliMatrix_inr_zero : σ (Sum.inr 0) = !![0, 1; 1, 0] := rfl

/-- The Pauli matrix of the `y` axis is `!![0, -I; I, 0]`, with `I` the imaginary unit. -/
lemma pauliMatrix_inr_one : σ (Sum.inr 1) = !![0, -Complex.I; Complex.I, 0] := rfl

/-- The Pauli matrix of the `z` axis is `!![1, 0; 0, -1]`. -/
lemma pauliMatrix_inr_two : σ (Sum.inr 2) = !![1, 0; 0, -1] := rfl

/-- The cube of a Pauli matrix is the Pauli matrix itself, since its square is the identity. So the
exponential of a real multiple of a spatial Pauli matrix is a hyperbolic cosine and sine, a boost
of spinors. -/
lemma pauliMatrix_pow_three (μ : Fin 1 ⊕ Fin 3) : σ μ ^ 3 = σ μ := by
  rw [pow_succ, sq, pauliMatrix_mul_self, one_mul]

/-!

## E. The spinor of a polarization vector

-/

open Complex in
/-- The symmetric spinor `(I / 2) • ((∑ i, u i • σ (Sum.inr i)) * σ (Sum.inr 1))` of the
polarization vector `u` has entries given by the spherical components `sphericalBasisMatrix *ᵥ u`
of `u`. Here `I` is the imaginary unit. -/
lemma smul_sum_pauliMatrix_mul_pauliMatrix_inr_one (u : Fin 3 → ℂ) :
    (I / 2) • ((∑ i, u i • σ (Sum.inr i)) * σ (Sum.inr 1)) =
      !![(sphericalBasisMatrix *ᵥ u) 0 / ((√2 : ℝ) : ℂ), (sphericalBasisMatrix *ᵥ u) 1 / 2;
        (sphericalBasisMatrix *ᵥ u) 1 / 2, (sphericalBasisMatrix *ᵥ u) 2 / ((√2 : ℝ) : ℂ)] := by
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  rw [sphericalBasisMatrix_mulVec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pauliMatrix_inr_zero, pauliMatrix_inr_one,
      pauliMatrix_inr_two]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [I_sq, I_pow_three, ← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  all_goals ring

end PauliMatrix
