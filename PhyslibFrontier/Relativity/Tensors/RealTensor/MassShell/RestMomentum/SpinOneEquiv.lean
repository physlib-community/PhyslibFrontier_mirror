/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.PauliMatrices.PolarizationSpinor
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneRep.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
/-!

# Spin one: polarization vectors and spin states

## i. Overview

A massive particle of spin one at rest can be described in two ways. In the first its state is a
complex polarization vector `w`, an element of `ℂ³`. A lifted little-group matrix acts on it by the
rotation of its Lorentz transformation. This is `Lorentz.Vector.spinOneRepresentation`. In the
second its state is a superposition of the three spin states with spin component `1`, `0` and `-1`
along the z axis. A lifted little-group matrix acts on them by the spin `j = 1` representation
`Lorentz.Vector.spinRepresentation c m 2`. In this module we show that the two descriptions are
the same, by an explicit unitary equivalence `Lorentz.Vector.spinOneEquiv`.

The equivalence sends the polarization vector `w` to its components in the spherical basis. These
are `-(w 0 - I w 1) / √2`, `w 2` and `(w 0 + I w 1) / √2`, with `I` the imaginary unit. They are
the amplitudes of spin component `1`, `0` and `-1` along the z axis. The change of basis is the
unitary matrix `Matrix.sphericalBasisMatrix`. So the equivalence keeps the inner product.

The proof goes through spinors. The vector `w` gives the matrix `w⃗·σ⃗ = ∑ i, w i • σ (Sum.inr i)`.
Take a lifted little-group element `A`, with matrix `A.1.1`. It rotates `w` in this matrix by
conjugation, `A.1.1 * (w⃗·σ⃗) * A.1.1ᴴ = (R w⃗)·σ⃗`, with `R` the rotation of `A`
(`Lorentz.Vector.mul_sum_pauliMatrix_mul_conjTranspose`). Multiplying on the right by the second
Pauli matrix gives the matrix `N = (I / 2) • ((w⃗·σ⃗) * σ (Sum.inr 1))`. It is symmetric, a
spinor with two left-handed indices, `PauliMatrix.polarizationSpinor w`. Its entries are the
spherical components of `w`, divided by `√2` or `2`
(`PauliMatrix.polarizationSpinor_eq_sphericalBasisMatrix_mulVec`). Since `A.1.1` is in
`SU(2)`, we have `σ (Sum.inr 1) * A.1.1ᵀ = A.1.1ᴴ * σ (Sum.inr 1)`. This follows from
`A.1.1 * σ (Sum.inr 1) * A.1.1ᵀ = σ (Sum.inr 1)`
(`Lorentz.SL2C.mul_pauliMatrix_inr_one_mul_transpose`). So the rotation acts on
`N` by `N ↦ A.1.1 * N * A.1.1ᵀ`. This is how the spin one representation acts on the polynomial
`∑ i, ∑ j, N i j • (X i * X j)` of degree two
(`Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_two_of_eq_sum_smul_X_mul_X`). The
coordinates of this polynomial in the basis of spin states are the spherical components of `w`
(`Lorentz.SL2C.coe_spinStateBasis_two_equivFun_symm`).

As a check, the polarization vector along the z axis is the state of spin component `0`. The
circular polarization vector `![1, I, 0]` is `-√2` times the state of spin component `1`. The
circular polarization vector `![1, -I, 0]` is `√2` times the state of spin component `-1`. This
agrees with the phases of these vectors under rotations about the z axis, computed in both
representations.

The spin matrices agree too. The spin-one matrices `lorentzAlgebra.spinOneMatrix i` act on
polarization vectors, with entries `-I ε_{ijk}`. The equivalence turns them into the spin matrices
`lorentzAlgebra.spinMatrix 2 i` of spin `1` on spin states. So the spin component along each axis
is the same observable in both descriptions.

## ii. Key results

- `Lorentz.Vector.spinOneEquiv` : the equivalence between the spin-one representation on
  polarization vectors and the spin `1` representation on spin states.
- `Lorentz.Vector.spinOneEquiv_apply` : it gives the components in the spherical basis.
- `Lorentz.Vector.spinOneEquiv_symm_apply` : the polarization vector of a spin state.
- `Lorentz.Vector.norm_spinOneEquiv_apply` and `Lorentz.Vector.inner_spinOneEquiv_apply` : it is
  unitary.
- `Lorentz.Vector.spinOneEquiv_single_two` : the polarization along the z axis has spin
  component `0`.
- `Lorentz.Vector.spinOneEquiv_toLp_one_I_zero` and
  `Lorentz.Vector.spinOneEquiv_toLp_one_neg_I_zero` : the circular polarization vectors
  `![1, I, 0]` and `![1, -I, 0]` have spin component `1` and `-1`.
- `Lorentz.Vector.spinOneEquiv_toEuclideanCLM_spinOneMatrix_apply` : the equivalence turns the
  spin-one matrices of polarization vectors into the spin matrices of spin states.

## iii. Table of contents

- A. The equivalence
- B. Unitarity
- C. Polarizations of definite spin
- D. The spin matrices

## iv. References

* Wikipedia, Spherical basis, section "Basis definition", the spherical basis vectors and the
  spherical components of a vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]
* Wikipedia, Representation theory of SU(2), section Action on polynomials, the spin `n / 2`
  representations on homogeneous polynomials of degree `n` in two variables.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Spin (physics), section Higher spins (the spin matrices of spin one in
  the basis of spin states).
  <https://en.wikipedia.org/wiki/Spin_(physics)#Higher_spins>. [ref: wikipedia_spin_physics]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup PauliMatrix Complex

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The equivalence

-/

open scoped Matrix in
/-- For a particle of nonzero mass `m`, the spin-one representation on polarization vectors is
equivalent to the spin `1` representation on spin states. Here `c` is the speed of light. A
polarization vector is sent to its components in the spherical basis, the amplitudes of spin
component `1`, `0` and `-1` along the z axis. The change of basis is the unitary matrix
`Matrix.sphericalBasisMatrix`. -/
def spinOneEquiv (c : SpeedOfLight) (hm : m ≠ 0) :
    (spinOneRepresentation c hm).Equiv (spinRepresentation c m 2) :=
  Representation.Equiv.mk (Unitary.linearIsometryEquiv ⟨Matrix.toEuclideanCLM (n := Fin 3)
    (𝕜 := ℂ) Matrix.sphericalBasisMatrix,
      Unitary.map_mem _ Matrix.sphericalBasisMatrix_mem_unitaryGroup⟩).toLinearEquiv
    fun A => LinearMap.ext fun w => by
      have hw (u : unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))
          (hu : (u : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) =
            Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) Matrix.sphericalBasisMatrix)
          (v : EuclideanSpace ℂ (Fin 3)) :
          Unitary.linearIsometryEquiv u v = WithLp.toLp 2 ((spinStateBasis 2).equivFun
            ((spinStateBasis 2).equivFun.symm (Matrix.sphericalBasisMatrix.mulVec v.ofLp))) := by
        rw [LinearEquiv.apply_symm_apply, ← Matrix.ofLp_toEuclideanCLM, ← hu]
        exact (DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply u) v).symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      rw [hw _ rfl, hw _ rfl, spinRepresentation_toLp_equivFun]
      congr 2
      refine Subtype.ext ?_
      rw [coe_homogeneousPolynomialRepresentation_two_of_eq_sum_smul_X_mul_X _ _ _
        (coe_spinStateBasis_two_equivFun_symm _), coe_spinStateBasis_two_equivFun_symm,
        ← polarizationSpinor_eq_sphericalBasisMatrix_mulVec,
        ← polarizationSpinor_eq_sphericalBasisMatrix_mulVec, ofLp_spinOneRepresentation_apply,
        polarizationSpinor_eq_smul_sum_pauliMatrix_mul_pauliMatrix_inr_one,
        polarizationSpinor_eq_smul_sum_pauliMatrix_mul_pauliMatrix_inr_one,
        ← mul_sum_pauliMatrix_mul_conjTranspose hm A, Matrix.mul_smul, Matrix.smul_mul]
      have hA : A.1.1ᴴ * A.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp
        (Matrix.mem_specialUnitaryGroup_iff.mp
          ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2)).1
      have hσ : σ (Sum.inr 1) * A.1.1ᵀ = A.1.1ᴴ * σ (Sum.inr 1) := by
        conv_rhs => rw [← mul_pauliMatrix_inr_one_mul_transpose A.1]
        rw [← mul_assoc, ← mul_assoc, hA, one_mul]
      simp only [Matrix.mul_assoc, hσ]

/-- The amplitudes of the spin state of a polarization vector are the spherical basis matrix
times the components of the vector. -/
lemma ofLp_spinOneEquiv_apply (hm : m ≠ 0) (w : EuclideanSpace ℂ (Fin 3)) :
    (spinOneEquiv c hm w).ofLp = Matrix.sphericalBasisMatrix.mulVec w.ofLp :=
  rfl

/-- The spin state of the polarization vector `w` has the amplitudes `-(w 0 - I w 1) / √2`,
`w 2` and `(w 0 + I w 1) / √2` of spin component `1`, `0` and `-1` along the z axis. Here `I` is
the imaginary unit. -/
lemma spinOneEquiv_apply (hm : m ≠ 0) (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneEquiv c hm w = WithLp.toLp 2 ![-(w 0 - I * w 1) / ((√2 : ℝ) : ℂ), w 2,
      (w 0 + I * w 1) / ((√2 : ℝ) : ℂ)] := by
  ext j
  rw [ofLp_spinOneEquiv_apply, Matrix.sphericalBasisMatrix_mulVec]

/-- The inverse equivalence sends a spin state `v` to the polarization vector with components
`(v 2 - v 0) / √2`, `-I (v 0 + v 2) / √2` and `v 1`. Here `I` is the imaginary unit. -/
lemma spinOneEquiv_symm_apply (hm : m ≠ 0) (v : EuclideanSpace ℂ (Fin 3)) :
    (spinOneEquiv c hm).symm v = WithLp.toLp 2 ![(v 2 - v 0) / ((√2 : ℝ) : ℂ),
      -(I * (v 0 + v 2)) / ((√2 : ℝ) : ℂ), v 1] := by
  have h : spinOneEquiv c hm (WithLp.toLp 2 ![(v 2 - v 0) / ((√2 : ℝ) : ℂ),
      -(I * (v 0 + v 2)) / ((√2 : ℝ) : ℂ), v 1]) = v := by
    ext j
    rw [ofLp_spinOneEquiv_apply, ← Matrix.conjTranspose_sphericalBasisMatrix_mulVec,
      Matrix.sphericalBasisMatrix_mulVec_conjTranspose_mulVec]
  exact (congrArg (spinOneEquiv c hm).symm h).symm.trans
    ((spinOneEquiv c hm).symm_apply_apply _)

/-!

## B. Unitarity

-/

/-- The equivalence keeps the length of each polarization vector. -/
lemma norm_spinOneEquiv_apply (hm : m ≠ 0) (w : EuclideanSpace ℂ (Fin 3)) :
    ‖spinOneEquiv c hm w‖ = ‖w‖ :=
  LinearIsometryEquiv.norm_map _ w

/-- The equivalence keeps the inner product of any two polarization vectors. -/
lemma inner_spinOneEquiv_apply (hm : m ≠ 0) (v w : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (spinOneEquiv c hm v) (spinOneEquiv c hm w) = inner ℂ v w :=
  LinearIsometryEquiv.inner_map_map _ v w

/-!

## C. Polarizations of definite spin

-/

/-- The polarization vector along the z axis is the spin state of spin component `0` along the
z axis. -/
lemma spinOneEquiv_single_two (hm : m ≠ 0) :
    spinOneEquiv c hm (EuclideanSpace.single 2 1) = EuclideanSpace.single 1 1 := by
  rw [spinOneEquiv_apply]
  ext j
  fin_cases j <;> simp

/-- The circular polarization vector `![1, I, 0]` is `-√2` times the spin state of spin
component `1` along the z axis. Here `I` is the imaginary unit. -/
lemma spinOneEquiv_toLp_one_I_zero (hm : m ≠ 0) :
    spinOneEquiv c hm (WithLp.toLp 2 ![1, I, 0]) =
      -((√2 : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
  ext j
  rw [ofLp_spinOneEquiv_apply, Matrix.sphericalBasisMatrix_mulVec_one_I_zero]
  fin_cases j <;> simp

/-- The circular polarization vector `![1, -I, 0]` is `√2` times the spin state of spin
component `-1` along the z axis. Here `I` is the imaginary unit. -/
lemma spinOneEquiv_toLp_one_neg_I_zero (hm : m ≠ 0) :
    spinOneEquiv c hm (WithLp.toLp 2 ![1, -I, 0]) =
      ((√2 : ℝ) : ℂ) • EuclideanSpace.single 2 1 := by
  ext j
  rw [ofLp_spinOneEquiv_apply, Matrix.sphericalBasisMatrix_mulVec_one_neg_I_zero]
  fin_cases j <;> simp

/-!

## D. The spin matrices

-/

/-- The equivalence turns the spin-one matrices of polarization vectors into the spin matrices of
spin `1` on spin states. Applying the spin-one matrix along the axis `i` to a polarization vector
and then the equivalence is the same as applying the equivalence first and then the spin matrix
`lorentzAlgebra.spinMatrix 2 i`. The mass is nonzero. -/
lemma spinOneEquiv_toEuclideanCLM_spinOneMatrix_apply (hm : m ≠ 0) (i : Fin 3)
    (w : EuclideanSpace ℂ (Fin 3)) :
    spinOneEquiv c hm (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (lorentzAlgebra.spinOneMatrix i) w) =
      Matrix.toEuclideanCLM (n := Fin (2 + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix 2 i)
        (spinOneEquiv c hm w) := by
  ext j
  rw [ofLp_spinOneEquiv_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    ofLp_spinOneEquiv_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.sphericalBasisMatrix_mul_spinOneMatrix]

end Vector

end Lorentz
