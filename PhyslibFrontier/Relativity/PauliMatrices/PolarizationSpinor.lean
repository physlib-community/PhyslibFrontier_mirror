/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Mathematics.Modules.SphericalBasisMatrix
/-!

# The spinor of a polarization vector

## i. Overview

A massive particle of spin one at rest has a complex polarization vector `u`. The same state can
be written as a symmetric spinor with two left-handed indices. This spinor is a two by two
matrix, `PauliMatrix.polarizationSpinor u`. It is found by contracting `u` with the spatial Pauli
matrices, multiplying on the right by the Pauli matrix of the `y` axis, and rescaling by `I / 2`.
Here `I` is the imaginary unit.

In this module we define this spinor. We show that its entries are multiples of the spherical
components `Matrix.sphericalBasisMatrix *ᵥ u` of the polarization vector. These components are
the amplitudes of spin component `1`, `0` and `-1` along the `z` axis. The first and the last,
divided by `√2`, are on the diagonal. The middle one, divided by `2`, is off the diagonal.

This matches polarization vectors with spin states in `Lorentz.Vector.spinOneEquiv`.

## ii. Key results

- `PauliMatrix.polarizationSpinor` : the symmetric spinor of a polarization vector.
- `PauliMatrix.polarizationSpinor_eq_sphericalBasisMatrix_mulVec` : the entries of the spinor of
  a polarization vector are its spherical components, divided by `√2` on the diagonal and by `2`
  off it.

## iii. Table of contents

- A. The spinor of a polarization vector
- B. The entries of the spinor

## iv. References

* Wikipedia, Spherical basis, section "Basis definition", for the spherical components of a
  polarization vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

open Matrix Complex

namespace PauliMatrix

/-!

## A. The spinor of a polarization vector

-/

/-- The symmetric spinor, with two left-handed indices, of the polarization vector `u` of a
massive particle of spin one at rest. -/
def polarizationSpinor (u : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I / 2) • ((∑ i, u i • σ (Sum.inr i)) * σ (Sum.inr 1))

/-- The spinor of the polarization vector `u` is `I / 2` times the contraction of `u` with the
spatial Pauli matrices times the Pauli matrix of the `y` axis, with `I` the imaginary unit. -/
lemma polarizationSpinor_eq_smul_sum_pauliMatrix_mul_pauliMatrix_inr_one (u : Fin 3 → ℂ) :
    polarizationSpinor u = (I / 2) • ((∑ i, u i • σ (Sum.inr i)) * σ (Sum.inr 1)) := rfl

/-!

## B. The entries of the spinor

-/

/-- The spinor of the polarization vector `u` has the spherical components of `u` as its entries,
up to factors of `√2` and `2`. -/
lemma polarizationSpinor_eq_sphericalBasisMatrix_mulVec (u : Fin 3 → ℂ) :
    polarizationSpinor u =
      !![(sphericalBasisMatrix *ᵥ u) 0 / ((√2 : ℝ) : ℂ), (sphericalBasisMatrix *ᵥ u) 1 / 2;
        (sphericalBasisMatrix *ᵥ u) 1 / 2, (sphericalBasisMatrix *ᵥ u) 2 / ((√2 : ℝ) : ℂ)] := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  rw [polarizationSpinor_eq_smul_sum_pauliMatrix_mul_pauliMatrix_inr_one,
    sphericalBasisMatrix_mulVec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two,
      div_div, h2] <;>
    ring_nf <;> simp only [I_sq, I_pow_three] <;> ring

end PauliMatrix
