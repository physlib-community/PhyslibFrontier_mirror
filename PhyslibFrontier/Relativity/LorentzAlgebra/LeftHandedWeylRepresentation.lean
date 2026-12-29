/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Relativity.LorentzAlgebra.Coordinates
public import PhyslibFrontier.Relativity.LorentzAlgebra.HasHelicity
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.Square
public import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.Action
public import Physlib.Mathematics.ForMathlib.DataStructures.Matrix.LieTrace
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.BoostAxis
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.ToHermitianMatrix
/-!

# The Lorentz algebra on left-handed Weyl spinors

## i. Overview

A left-handed Weyl spinor, Physlib's `Fermion.LeftHandedWeyl`, has two complex components. The
group `SL(2, ℂ)` acts on them by `Fermion.LeftHandedWeyl.rep`. This module gives the infinitesimal
version of that action. It is the representation `leftHandedWeylRepresentation` of the Lorentz
algebra by two by two complex matrices.

The representation sends the rotation generator `rotation i` to `-(I / 2) • σ (Sum.inr i)`. It
sends the boost generator `boost i` to `-(1 / 2) • σ (Sum.inr i)`. Here `σ (Sum.inr i)` is the
Pauli matrix of the axis `i` and `I` is the imaginary unit. The factor one half is the spin
one-half. The matrix of each boost generator is `-I` times the matrix of the rotation generator
about the same axis. So the spinors have one chirality, and form the representation `(1 / 2, 0)`
of the Lorentz algebra.

The signs follow Physlib's action of `SL(2, ℂ)` on four-vectors. A matrix `A` sends the Hermitian
matrix `Lorentz.Vector.toHermitianMatrix v` of a four-vector `v` to
`A * Lorentz.Vector.toHermitianMatrix v * Aᴴ`. The representation is the derivative of this
action. It is faithful. Different elements of the Lorentz algebra have different matrices.

With the representation we show the following.

- The square of the Pauli–Lubanski vector is three quarters of the Minkowski square of the
  four-momentum. For a massive particle this is spin one-half, and for a massless particle it
  vanishes.
- The matrices of the rotation and boost generators exponentiate to the spin rotations
  `Lorentz.SL2C.rotationAxis` and the lifted boosts `Lorentz.SL2C.boostAxis`. For every element
  `X` of the Lorentz algebra, the exponential of its matrix is an `SL(2, ℂ)` matrix, and its
  Lorentz transformation is the exponential of `X`.
- A massless left-handed spinor has helicity `-1 / 2`. For a particle moving along the z axis,
  only the multiples of the spin-down spinor have a helicity, and it is `-1 / 2`.
- The representation is Lorentz covariant. Conjugating a generator by the Lorentz transformation
  of an `SL(2, ℂ)` matrix `A` conjugates its matrix by `A`. So helicity is Lorentz invariant.
  For a spin rotation `A`, an element of `SU(2)`, the rotation generators transform as the
  components of a vector.

## ii. Key results

- `lorentzAlgebra.leftHandedWeylRepresentation` : the representation of the Lorentz algebra on
  left-handed Weyl spinors.
- `lorentzAlgebra.leftHandedWeylRepresentation_boost` and
  `lorentzAlgebra.leftHandedWeylRepresentation_rotation` : the matrices of the boost and rotation
  generators.
- `lorentzAlgebra.leftHandedWeylRepresentation_mul_add_mul_conjTranspose` : the representation is
  the infinitesimal version of the action of `SL(2, ℂ)` on four-vectors.
- `lorentzAlgebra.leftHandedWeylRepresentation_injective` : the representation is faithful.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation` : the square of the
  Pauli–Lubanski vector gives spin one-half.
- `lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_rotation` and
  `lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_boost` : the matrices of the generators
  exponentiate to the spin rotations and the lifted boosts.
- `lorentzAlgebra.toLorentzGroup_exp_leftHandedWeylRepresentation` : the Lorentz transformation
  of the exponential of the matrix of an element `X` of the Lorentz algebra is the exponential of
  `X`.
- `lorentzAlgebra.hasHelicity_leftHandedWeylRepresentation_masslessMomentum_iff` : a massless
  left-handed spinor has the single helicity `-1 / 2`.
- `lorentzAlgebra.leftHandedWeylRepresentation_adjointAction` : the representation is Lorentz
  covariant.
- `lorentzAlgebra.leftHandedWeylRepresentation_adjointAction_rotation` : under spin rotations the
  rotation generators transform as a vector.
- `lorentzAlgebra.hasHelicity_leftHandedWeylRepresentation_toLorentzGroup_smul_iff` : helicity is
  Lorentz invariant.

## iii. Table of contents

- A. The representation
- B. The boost and rotation generators
- C. The square of the Pauli–Lubanski vector
- D. Finite rotations and boosts
- E. Finite Lorentz transformations and their spin lifts
- F. The helicity of massless spinors
- G. Lorentz covariance

## iv. References

* Steane, An introduction to spinors, section III, equations (40) and (41) (boosts of
  spinors as exponentials of half the rapidity times Pauli matrices; Steane writes four-vectors
  as `t + x⃗·σ⃗`, so his signs differ from Physlib's).
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E40>. [ref: steane2013_spinors]
* Wikipedia contributors, Bispinor, section Choosing Dirac matrices (in the chiral basis the
  Lorentz generators on Dirac spinors are block diagonal; the left-handed block of
  `(1 / 4) X_{μν} γ^μ γ^ν` is `(1 / 4) X_{μν} σ^μ σ̄^ν`).
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields, subsection
  Helicity representations (for massless particles `W^μ = λ P^μ`, with the helicity `λ`).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Helicity_representations>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Weyl equation, subsection Helicity (a left-handed massless spinor has
  helicity `-1 / 2`).
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* Wikipedia contributors, Pauli matrices, section Pauli vectors (the products, commutators and
  anticommutators of Pauli vectors used here).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]
* Wikipedia contributors, Pauli matrices, subsection Exponential of a Pauli vector (the
  exponentials of the generators as `cos + I sin σ`).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Exponential_of_a_Pauli_vector>.
  [ref: wikipedia_pauli_matrices]
* Wikipedia contributors, Matrix exponential, subsection The determinant of the matrix exponential
  (`det(exp A) = exp(tr A)`, so traceless matrices exponentiate to determinant one).
  <https://en.wikipedia.org/wiki/Matrix_exponential#The_determinant_of_the_matrix_exponential>.
  [ref: wikipedia_matrix_exponential]
* Wikipedia contributors, Matrix exponential, section The exponential map (the derivative of
  `t ↦ exp(t X)` is `X exp(t X)`, used for the spin lift of `exp X`).
  <https://en.wikipedia.org/wiki/Matrix_exponential#The_exponential_map>.
  [ref: wikipedia_matrix_exponential]
* Wikipedia contributors, Representation theory of the Lorentz group, subsection
  (m, n)-representations of so(3; 1) (in the representation `(m, 0)` each boost generator is `-i`
  times the rotation generator about the same axis; the left-handed Weyl spinors are `(1 / 2, 0)`).
  <https://en.wikipedia.org/wiki/Representation_theory_of_the_Lorentz_group#(m,_n)-representations_of_so(3;_1)>.
  [ref: wikipedia_representation_theory_of_the_lorentz_group]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex PauliMatrix MatrixGroups

namespace lorentzAlgebra

/-!

## A. The representation

-/

/-- The representation of the Lorentz algebra on left-handed Weyl spinors, by two by two complex
matrices. It sends each boost generator to minus one half times a Pauli matrix, and each rotation
generator to minus the imaginary unit over two times a Pauli matrix. -/
noncomputable def leftHandedWeylRepresentation :
    lorentzAlgebra →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := -((1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) +
    (I / 2) • vectorMatrix (rotationCoordinates X))
  map_add' X Y := by
    rw [map_add, map_add, vectorMatrix_add, vectorMatrix_add]
    module
  map_smul' r X := by
    rw [map_smul, map_smul, vectorMatrix_smul, vectorMatrix_smul, RingHom.id_apply,
      ← Complex.coe_smul]
    module
  map_lie' {X Y} := by
    rw [Ring.lie_def, boostCoordinates_lie, rotationCoordinates_lie, vectorMatrix_add,
      vectorMatrix_sub]
    have key (A B A' B' : Matrix (Fin 2) (Fin 2) ℂ) : -((1 / 2 : ℂ) • A + (I / 2) • B) *
          -((1 / 2 : ℂ) • A' + (I / 2) • B') - -((1 / 2 : ℂ) • A' + (I / 2) • B') *
          -((1 / 2 : ℂ) • A + (I / 2) • B) =
        (1 / 4 : ℂ) • (A * A' - A' * A) + (I / 4) • (A * B' - B' * A) +
        (I / 4) • (B * A' - A' * B) + (I ^ 2 / 4) • (B * B' - B' * B) := by
      simp only [neg_mul_neg, add_mul, mul_add, smul_mul_smul_comm]
      module
    rw [key, vectorMatrix_commutator, vectorMatrix_commutator, vectorMatrix_commutator,
      vectorMatrix_commutator]
    match_scalars <;> ring_nf <;> simp only [I_sq, I_pow_three] <;> ring

/-- The matrix of an element `X` of the Lorentz algebra on left-handed Weyl spinors, in terms of
the boost and rotation coordinates of `X`. -/
lemma leftHandedWeylRepresentation_apply (X : lorentzAlgebra) :
    leftHandedWeylRepresentation X = -((1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) +
      (I / 2) • vectorMatrix (rotationCoordinates X)) := rfl

/-- The matrix of an element `X` of the Lorentz algebra on left-handed Weyl spinors is
traceless. -/
lemma trace_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    (leftHandedWeylRepresentation X).trace = 0 := by
  simp [leftHandedWeylRepresentation_apply, trace_vectorMatrix]

/-- The representation on left-handed Weyl spinors is the infinitesimal version of the action of
`SL(2, ℂ)` on the Hermitian matrix of a four-vector `v`. -/
lemma leftHandedWeylRepresentation_mul_add_mul_conjTranspose (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    leftHandedWeylRepresentation X * Lorentz.Vector.toHermitianMatrix v +
      Lorentz.Vector.toHermitianMatrix v * (leftHandedWeylRepresentation X)ᴴ =
      Lorentz.Vector.toHermitianMatrix ⟨X.1 *ᵥ v.val⟩ := by
  rw [Lorentz.Vector.toHermitianMatrix_eq_smul_one_sub_vectorMatrix,
    Lorentz.Vector.toHermitianMatrix_eq_smul_one_sub_vectorMatrix, mulVec_inl_zero, mulVec_inr,
    vectorMatrix_add, vectorMatrix_smul, leftHandedWeylRepresentation_apply, conjTranspose_neg,
    conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_vectorMatrix,
    conjTranspose_vectorMatrix]
  have key (w : ℝ) (A B S : Matrix (Fin 2) (Fin 2) ℂ) :
      -((1 / 2 : ℂ) • A + (I / 2) • B) * (w • 1 - S) +
        (w • 1 - S) * -(star (1 / 2 : ℂ) • A + star (I / 2) • B) =
      -((w : ℂ) • A) + (1 / 2 : ℂ) • (A * S + S * A) + (I / 2) • (B * S - S * B) := by
    have h1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have h2 : star (I / 2) = -(I / 2) := by simp [star_div₀, neg_div]
    rw [h1, h2]
    simp only [neg_mul, mul_neg, add_mul, mul_add, sub_mul, mul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, ← Complex.coe_smul]
    module
  rw [key, vectorMatrix_anticommutator, vectorMatrix_commutator, ← Complex.coe_smul]
  match_scalars <;> ring_nf
  exact I_sq

/-- A traceless matrix `M` is the matrix on left-handed Weyl spinors of an element `X` of the
Lorentz algebra, if its infinitesimal action on the Hermitian matrix of every four-vector `v` gives
the Hermitian matrix of `X` applied to `v`. -/
lemma eq_leftHandedWeylRepresentation_of_trace_eq_zero (X : lorentzAlgebra)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0)
    (h : ∀ v, M * Lorentz.Vector.toHermitianMatrix v + Lorentz.Vector.toHermitianMatrix v * Mᴴ =
      Lorentz.Vector.toHermitianMatrix ⟨X.1 *ᵥ v.val⟩) :
    M = leftHandedWeylRepresentation X := by
  rw [← sub_eq_zero]
  have hD : (M - leftHandedWeylRepresentation X).trace = 0 := by
    rw [trace_sub, hM, trace_leftHandedWeylRepresentation, sub_zero]
  have h' (v : Lorentz.Vector 3) : (M - leftHandedWeylRepresentation X) *
      Lorentz.Vector.toHermitianMatrix v + Lorentz.Vector.toHermitianMatrix v *
      (M - leftHandedWeylRepresentation X)ᴴ = 0 := by
    rw [sub_mul, conjTranspose_sub, mul_sub, sub_add_sub_comm, h,
      leftHandedWeylRepresentation_mul_add_mul_conjTranspose, sub_self]
  generalize M - leftHandedWeylRepresentation X = D at hD h' ⊢
  have h0 := h' (Lorentz.Vector.basis (Sum.inl 0))
  have hx := h' (Lorentz.Vector.basis (Sum.inr 0))
  have hz := h' (Lorentz.Vector.basis (Sum.inr 2))
  rw [Lorentz.Vector.toHermitianMatrix_basis, pauliSelfAdjoint'_inl_val,
    pauliMatrix_inl_zero_eq_one] at h0
  rw [Lorentz.Vector.toHermitianMatrix_basis, pauliSelfAdjoint'_inr_val, pauliMatrix_inr_zero] at hx
  rw [Lorentz.Vector.toHermitianMatrix_basis, pauliSelfAdjoint'_inr_val, pauliMatrix_inr_two] at hz
  have e1 := congrFun (congrFun h0 0) 1
  have e2 := congrFun (congrFun h0 1) 0
  have e3 := congrFun (congrFun h0 1) 1
  have e4 := congrFun (congrFun hz 0) 1
  have e5 := congrFun (congrFun hz 1) 0
  have e6 := congrFun (congrFun hx 0) 1
  rw [trace_fin_two] at hD
  simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at e1 e2 e3 e4 e5 e6
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  · linear_combination (-e6 - e3 + hD) / 2
  · linear_combination (e1 + e4) / 2
  · linear_combination (e2 - e5) / 2
  · linear_combination (hD + e6 + e3) / 2

/-- The representation on left-handed Weyl spinors is faithful. Two elements of the Lorentz algebra
with the same matrix on left-handed Weyl spinors are equal. -/
lemma leftHandedWeylRepresentation_injective :
    Function.Injective leftHandedWeylRepresentation := by
  intro X Y h
  have hv (v : Lorentz.Vector 3) : X.1 *ᵥ v.val = Y.1 *ᵥ v.val := by
    have hX := leftHandedWeylRepresentation_mul_add_mul_conjTranspose X v
    rw [h, leftHandedWeylRepresentation_mul_add_mul_conjTranspose] at hX
    exact congrArg Lorentz.Vector.val (Lorentz.Vector.toHermitianMatrix_injective hX).symm
  exact Subtype.ext (Matrix.ext_iff_mulVec.mpr fun w => hv ⟨w⟩)

/-!

## B. The boost and rotation generators

-/

/-- On left-handed Weyl spinors, the matrix of the boost generator along the axis `i` is minus one
half times the Pauli matrix of that axis. -/
lemma leftHandedWeylRepresentation_boost (i : Fin 3) :
    leftHandedWeylRepresentation (boost i) = -(1 / 2 : ℂ) • σ (Sum.inr i) := by
  rw [leftHandedWeylRepresentation_apply, boostCoordinates_boost, rotationCoordinates_boost,
    vectorMatrix_single, vectorMatrix_zero]
  module

/-- On left-handed Weyl spinors, the matrix of the rotation generator about the axis `i` is minus
the imaginary unit over two times the Pauli matrix of that axis. -/
lemma leftHandedWeylRepresentation_rotation (i : Fin 3) :
    leftHandedWeylRepresentation (rotation i) = -(I / 2) • σ (Sum.inr i) := by
  rw [leftHandedWeylRepresentation_apply, boostCoordinates_rotation, rotationCoordinates_rotation,
    vectorMatrix_single, vectorMatrix_zero]
  module

/-- On left-handed Weyl spinors, the matrix of the boost generator along the axis `i` is minus the
imaginary unit times the matrix of the rotation generator about the same axis. -/
lemma leftHandedWeylRepresentation_boost_eq_smul_rotation (i : Fin 3) :
    leftHandedWeylRepresentation (boost i) = (-I) • leftHandedWeylRepresentation (rotation i) := by
  rw [leftHandedWeylRepresentation_boost, leftHandedWeylRepresentation_rotation, smul_smul]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- On left-handed Weyl spinors, every element `X` of the Lorentz algebra acts by the contraction
`(1 / 4) X_{μν} σ^μ σ̄^ν`, summed over `μ` and `ν`. Here `X_{μν}` is the lowered entry
`minkowskiMatrix μ μ * X.1 μ ν`. The matrix `σ^μ` is the Pauli matrix `σ μ`, with `σ^0` the
identity. The matrix `σ̄^ν` is `minkowskiMatrix ν ν • σ ν`, that is `(1, -σ⃗)`. -/
lemma leftHandedWeylRepresentation_eq_sum (X : lorentzAlgebra) :
    leftHandedWeylRepresentation X = (1 / 4 : ℝ) • ∑ μ, ∑ ν,
      (minkowskiMatrix μ μ * X.1 μ ν) • (σ μ * (minkowskiMatrix ν ν • σ ν)) := by
  rw [Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_comm (1 / 4 : ℝ)]
  refine eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation
    leftHandedWeylRepresentation.toLinearMap _ (fun i => ?_) (fun i => ?_) X
  · rw [LieHom.coe_toLinearMap, leftHandedWeylRepresentation_boost]
    simp [Fintype.sum_sum_type, boost_val_apply, -boost_val,
      minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
    rw [pauliMatrix_inl_zero_eq_one, one_mul, mul_one]
    module
  · rw [LieHom.coe_toLinearMap, leftHandedWeylRepresentation_rotation]
    fin_cases i <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, rotation_val_apply, -rotation_val,
      minkowskiMatrix.inr_i_inr_i, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two]
    all_goals (try constructor) <;> ring_nf <;> simp only [I_sq] <;> ring

/-- On left-handed Weyl spinors, the square of the matrix of the rotation generator about the axis
`i` is minus one quarter times the identity, as for spin one-half. -/
lemma leftHandedWeylRepresentation_rotation_mul_self (i : Fin 3) :
    leftHandedWeylRepresentation (rotation i) * leftHandedWeylRepresentation (rotation i) =
      -(1 / 4 : ℂ) • 1 := by
  rw [leftHandedWeylRepresentation_rotation, smul_mul_smul_comm, pauliMatrix_mul_self]
  match_scalars
  ring_nf
  rw [I_sq]
  ring

/-!

## C. The square of the Pauli–Lubanski vector

-/

variable {c : SpeedOfLight} {m : ℝ}

open Lorentz.Vector in
/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector at a four-momentum `p` is
three quarters of the Minkowski square of `p`, times the identity. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation (p : Lorentz.Vector 3) :
    pauliLubanskiSquare leftHandedWeylRepresentation p = ((3 / 4 : ℝ) * ⟪p, p⟫ₘ) • 1 := by
  rw [pauliLubanskiSquare_of_boost_eq_smul_rotation leftHandedWeylRepresentation
      (by rw [neg_sq, I_sq]) leftHandedWeylRepresentation_boost_eq_smul_rotation,
    Fin.sum_univ_three, leftHandedWeylRepresentation_rotation_mul_self,
    leftHandedWeylRepresentation_rotation_mul_self, leftHandedWeylRepresentation_rotation_mul_self,
    ← Complex.coe_smul, ← Complex.coe_smul, ← add_smul, ← add_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector at a four-momentum
`p` on the positive-energy mass shell of mass `m` is `(3 / 4) * (m * c.val) ^ 2` times the
identity, the value for spin one-half, with `c` the speed of light. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_of_mem_massShell {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare leftHandedWeylRepresentation p = ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_leftHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

/-!

## D. Finite rotations and boosts

-/

/-- On left-handed Weyl spinors, the matrix of the angle `θ` times the rotation generator about the
axis `i` exponentiates to the spin rotation `rotationAxis i θ`. -/
lemma exp_leftHandedWeylRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp (leftHandedWeylRepresentation (θ • rotation i)) =
      (Lorentz.SL2C.rotationAxis i θ).1 := by
  have h : leftHandedWeylRepresentation (θ • rotation i) = (-(θ / 2)) • (I • σ (Sum.inr i)) := by
    rw [map_smul, leftHandedWeylRepresentation_rotation, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hA : (I • σ (Sum.inr i)) ^ 3 = -(I • σ (Sum.inr i)) := by
    rw [smul_pow, pauliMatrix_pow_three, I_pow_three, neg_smul]
  rw [h, NormedSpace.exp_smul_of_pow_three_eq_neg hA, smul_pow, sq (σ _), pauliMatrix_mul_self,
    I_sq, Real.sin_neg, Real.cos_neg,
    Lorentz.SL2C.coe_rotationAxis_eq_smul_one_sub_smul_pauliMatrix, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul]
  match_scalars <;> ring

/-- On left-handed Weyl spinors, the matrix of the rapidity `η` times the boost generator along the
axis `i` exponentiates to the lifted boost `boostAxis i (Real.exp (-η / 2))`. -/
lemma exp_leftHandedWeylRepresentation_smul_boost (i : Fin 3) (η : ℝ) :
    NormedSpace.exp (leftHandedWeylRepresentation (η • boost i)) =
      (Lorentz.SL2C.boostAxis i (Real.exp (-η / 2)) (Real.exp_pos _).ne').1 := by
  have h : leftHandedWeylRepresentation (η • boost i) = (-(η / 2)) • σ (Sum.inr i) := by
    rw [map_smul, leftHandedWeylRepresentation_boost, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  have ht : (Real.exp (-η / 2))⁻¹ = Real.exp (η / 2) := by
    rw [← Real.exp_neg, neg_div, neg_neg]
  rw [h, NormedSpace.exp_smul_of_pow_three_eq_self (pauliMatrix_pow_three _), sq (σ _),
    pauliMatrix_mul_self, Real.sinh_eq, Real.cosh_eq,
    Lorentz.SL2C.coe_boostAxis_eq_smul_one_add_smul_pauliMatrix, ← ofReal_inv, ht,
    ← Complex.coe_smul, ← Complex.coe_smul]
  match_scalars <;> ring_nf

/-!

## E. Finite Lorentz transformations and their spin lifts

-/

/-- On left-handed Weyl spinors, the exponential of the matrix of an element `X` of the Lorentz
algebra has determinant one. -/
lemma det_exp_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    (NormedSpace.exp (leftHandedWeylRepresentation X)).det = 1 := by
  rw [Matrix.det_exp_of_fintype, trace_leftHandedWeylRepresentation, NormedSpace.exp_zero]

/-- On left-handed Weyl spinors, the matrix of the angle `θ` times the rotation generator about the
axis `i` exponentiates, as an element of `SL(2, ℂ)`, to the spin rotation `rotationAxis i θ`. -/
lemma mk_exp_leftHandedWeylRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation (θ • rotation i)))
      (det_exp_leftHandedWeylRepresentation _) = Lorentz.SL2C.rotationAxis i θ :=
  Subtype.ext (exp_leftHandedWeylRepresentation_smul_rotation i θ)

/-- On left-handed Weyl spinors, the matrix of the rapidity `η` times the boost generator along the
axis `i` exponentiates, as an element of `SL(2, ℂ)`, to the lifted boost
`boostAxis i (Real.exp (-η / 2))`. -/
lemma mk_exp_leftHandedWeylRepresentation_smul_boost (i : Fin 3) (η : ℝ) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation (η • boost i)))
      (det_exp_leftHandedWeylRepresentation _) =
      Lorentz.SL2C.boostAxis i (Real.exp (-η / 2)) (Real.exp_pos _).ne' :=
  Subtype.ext (exp_leftHandedWeylRepresentation_smul_boost i η)

section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

/-- The exponential of the matrix on left-handed Weyl spinors of an element `X` of the Lorentz
algebra acts on the Hermitian matrix of a four-vector `v` as the exponential of `X` acts on
`v`. -/
lemma exp_leftHandedWeylRepresentation_mul_mul_conjTranspose (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    NormedSpace.exp (leftHandedWeylRepresentation X) * Lorentz.Vector.toHermitianMatrix v *
      (NormedSpace.exp (leftHandedWeylRepresentation X))ᴴ =
      Lorentz.Vector.toHermitianMatrix ⟨NormedSpace.exp X.1 *ᵥ v.val⟩ := by
  set ρ := leftHandedWeylRepresentation X
  set u := NormedSpace.exp X.1 *ᵥ v.val
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => NormedSpace.exp (t • ρ) *
    Lorentz.Vector.toHermitianMatrix ⟨NormedSpace.exp (t • -X.1) *ᵥ u⟩ * NormedSpace.exp (t • ρᴴ)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h2 : HasDerivAt (fun s : ℝ => Lorentz.Vector.toHermitianMatrix
        ⟨NormedSpace.exp (s • -X.1) *ᵥ u⟩)
        (Lorentz.Vector.toHermitianMatrix ⟨(-X.1 * NormedSpace.exp (t • -X.1)) *ᵥ u⟩) t :=
      (LinearMap.toContinuousLinearMap (Lorentz.Vector.toHermitianMatrix ∘ₗ
        (Lorentz.Vector.valLinearEquiv 3).symm.toLinearMap ∘ₗ LinearMap.applyₗ u ∘ₗ
        Matrix.toLin'.toLinearMap)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X.1) t)
    refine (((hasDerivAt_exp_smul_const (𝕂 := ℝ) ρ t).mul h2).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) ρᴴ t)).congr_deriv ?_
    have key := (leftHandedWeylRepresentation_mul_add_mul_conjTranspose (-X)
      ⟨NormedSpace.exp (t • -X.1) *ᵥ u⟩).symm
    rw [map_neg, conjTranspose_neg, NegMemClass.coe_neg, mulVec_mulVec] at key
    rw [Pi.mul_apply, key]
    noncomm_ring
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  simp only [g, one_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, u, mulVec_mulVec,
    Matrix.exp_neg, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X.1)),
    one_mulVec] at h
  rw [← Matrix.exp_conjTranspose]
  exact h

end

/-- The Lorentz transformation of the `SL(2, ℂ)` matrix generated on left-handed Weyl spinors by
an element `X` of the Lorentz algebra is the exponential of `X`. -/
lemma toLorentzGroup_exp_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    Lorentz.SL2C.toLorentzGroup (Matrix.SpecialLinearGroup.mk
      (NormedSpace.exp (leftHandedWeylRepresentation X)) (det_exp_leftHandedWeylRepresentation X)) =
      ⟨NormedSpace.exp X.1, exp_mem_lorentzGroup X⟩ := by
  refine Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
  have h := Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose
    (Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation X))
      (det_exp_leftHandedWeylRepresentation X)) ⟨v⟩
  rw [SpecialLinearGroup.coe_mk, exp_leftHandedWeylRepresentation_mul_mul_conjTranspose] at h
  have h' := congrArg Lorentz.Vector.val (Lorentz.Vector.toHermitianMatrix_injective h)
  rw [Lorentz.Vector.smul_eq_mulVec] at h'
  exact h'.symm

/-- On left-handed Weyl spinors, the matrix of an element `X` of the Lorentz algebra that
annihilates a four-momentum `p` exponentiates into the little group of `p` in `SL(2, ℂ)`. -/
lemma exp_leftHandedWeylRepresentation_mem_comap_stabilizer_of_mulVec_eq_zero (X : lorentzAlgebra)
    {p : Lorentz.Vector 3} (h : X.1 *ᵥ p.val = 0) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation X))
      (det_exp_leftHandedWeylRepresentation X) ∈
      (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
        Lorentz.SL2C.toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    Lorentz.SL2C.coe_toRestrictedLorentzGroup, toLorentzGroup_exp_leftHandedWeylRepresentation]
  exact exp_mem_stabilizer_of_mulVec_eq_zero X h

/-- On left-handed Weyl spinors, the matrix of a real multiple `t` of the component `μ` of the
Pauli–Lubanski vector at a four-momentum `p` exponentiates into the little group of `p` in
`SL(2, ℂ)`. -/
lemma exp_leftHandedWeylRepresentation_smul_pauliLubanski_mem_comap_stabilizer
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) (t : ℝ) :
    Matrix.SpecialLinearGroup.mk
      (NormedSpace.exp (leftHandedWeylRepresentation (t • pauliLubanski p μ)))
      (det_exp_leftHandedWeylRepresentation _) ∈
      (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
        Lorentz.SL2C.toRestrictedLorentzGroup :=
  exp_leftHandedWeylRepresentation_mem_comap_stabilizer_of_mulVec_eq_zero _ <| by
    rw [SetLike.val_smul, Matrix.smul_mulVec, pauliLubanski_mulVec_eq_zero, _root_.smul_zero]

/-!

## F. The helicity of massless spinors

-/

variable {E : ℝ}

/-- On left-handed Weyl spinors, the matrix of the time component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis is `E / c.val` times the matrix of the
rotation generator about the z axis, with `c` the speed of light. -/
lemma leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inl μ)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inl, map_smul, leftHandedWeylRepresentation_rotation,
    pauliMatrix_inr_two]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp

/-- On left-handed Weyl spinors, the matrix of the z component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis is `E / c.val` times the matrix of the
rotation generator about the z axis, with `c` the speed of light. -/
lemma leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two :
    leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 2)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inr_two, ← pauliLubanski_masslessMomentum_inl 0,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl]

/-- On left-handed Weyl spinors, the matrix of the x component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis sends spin up to a multiple of spin down,
and spin down to zero. -/
lemma leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero :
    leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 0)) =
      (E / c.val) • !![0, 0; -I, 0] := by
  rw [pauliLubanski_masslessMomentum_inr_zero, map_smul, map_add,
    leftHandedWeylRepresentation_rotation, leftHandedWeylRepresentation_boost,
    pauliMatrix_inr_zero, pauliMatrix_inr_one]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp
  all_goals ring_nf

/-- On left-handed Weyl spinors, the matrix of the y component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis sends spin up to a multiple of spin down,
and spin down to zero. -/
lemma leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one :
    leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 1)) =
      (E / c.val) • !![0, 0; 1, 0] := by
  rw [pauliLubanski_masslessMomentum_inr_one, map_smul, map_sub,
    leftHandedWeylRepresentation_rotation, leftHandedWeylRepresentation_boost,
    pauliMatrix_inr_zero, pauliMatrix_inr_one]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp
  all_goals ring_nf
  all_goals norm_num [I_sq]

/-- The spin-down left-handed Weyl spinor `basis 1` of a massless particle of energy `E` moving
along the z axis has helicity `-1 / 2`. -/
lemma hasHelicity_leftHandedWeylRepresentation_masslessMomentum_basis_one :
    HasHelicity leftHandedWeylRepresentation (Lorentz.Vector.masslessMomentum c E 2)
      (Fermion.LeftHandedWeyl.basis 1).val (-(1 / 2)) := by
  refine hasHelicity_iff.mpr fun μ => ?_
  rw [Fermion.LeftHandedWeyl.basis_val, smul_eq_mulVec]
  ext a
  match μ with
  | Sum.inl μ =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl]
    fin_cases a
    all_goals simp
    linear_combination (E / c.val / 2 : ℂ) * I_sq
  | Sum.inr 0 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp
  | Sum.inr 1 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp
  | Sum.inr 2 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a
    all_goals simp
    linear_combination (E / c.val / 2 : ℂ) * I_sq

/-- A massless left-handed Weyl spinor has the single helicity `-1 / 2`. For a massless particle of
nonzero energy `E` moving along the z axis, a nonzero spinor `ψ` has helicity `h` exactly when
`h = -(1 / 2)` and `ψ` is a multiple of the spin-down spinor `basis 1`. -/
lemma hasHelicity_leftHandedWeylRepresentation_masslessMomentum_iff (hE : E ≠ 0)
    {ψ : Fermion.LeftHandedWeyl} (hψ : ψ ≠ 0) (h : ℝ) :
    HasHelicity leftHandedWeylRepresentation (Lorentz.Vector.masslessMomentum c E 2) ψ.val h ↔
      h = -(1 / 2) ∧ ψ ∈ Submodule.span ℂ {Fermion.LeftHandedWeyl.basis 1} := by
  have hspan (hmem : ψ ∈ Submodule.span ℂ {Fermion.LeftHandedWeyl.basis 1}) :
      HasHelicity leftHandedWeylRepresentation (Lorentz.Vector.masslessMomentum c E 2) ψ.val
        (-(1 / 2)) := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Fermion.LeftHandedWeyl.val_smul]
    exact hasHelicity_leftHandedWeylRepresentation_masslessMomentum_basis_one.smul a
  refine ⟨fun H => ?_, fun ⟨hh, hmem⟩ => hh ▸ hspan hmem⟩
  have hmem : ψ ∈ Submodule.span ℂ {Fermion.LeftHandedWeyl.basis 1} := by
    have h' := congrFun (hasHelicity_iff.mp H (Sum.inr 0)) 1
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
      Lorentz.Vector.masslessMomentum_apply_inr] at h'
    simpa [mulVec, dotProduct, hE, c.val_ne_zero,
      Fermion.LeftHandedWeyl.mem_span_basis_one_iff] using h'
  exact ⟨H.unique (hspan hmem) (Lorentz.Vector.masslessMomentum_ne_zero hE 2)
    fun h0 => hψ (congrArg Fermion.LeftHandedWeyl.mk h0), hmem⟩

/-!

## G. Lorentz covariance

-/

/-- On left-handed Weyl spinors, conjugating an element `X` of the Lorentz algebra by the Lorentz
transformation of an `SL(2, ℂ)` matrix `A` conjugates the matrix of `X` by `A`. -/
lemma leftHandedWeylRepresentation_adjointAction (A : SL(2, ℂ)) (X : lorentzAlgebra) :
    leftHandedWeylRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) X) =
      A.1 * leftHandedWeylRepresentation X * (A⁻¹).1 := by
  have hA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have hA' : A.1ᴴ * (A⁻¹).1ᴴ = 1 := by
    rw [← conjTranspose_mul, hA, conjTranspose_one]
  refine (eq_leftHandedWeylRepresentation_of_trace_eq_zero _ ?_ fun v => ?_).symm
  · rw [trace_mul_cycle, hA, one_mul, trace_leftHandedWeylRepresentation]
  · obtain ⟨w, rfl⟩ : ∃ w, v = Lorentz.SL2C.toLorentzGroup A • w :=
      ⟨(Lorentz.SL2C.toLorentzGroup A)⁻¹ • v, (smul_inv_smul _ v).symm⟩
    rw [adjointAction_mulVec, ← Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose,
      ← Lorentz.SL2C.mul_toHermitianMatrix_mul_conjTranspose,
      ← leftHandedWeylRepresentation_mul_add_mul_conjTranspose, conjTranspose_mul,
      conjTranspose_mul]
    simp only [mul_assoc, mul_add, add_mul]
    rw [← mul_assoc (A⁻¹).1 A.1, hA, one_mul, ← mul_assoc A.1ᴴ (A⁻¹).1ᴴ, hA', one_mul]

/-- The rotation generators transform as a vector under spin rotations. Let `A` be an `SL(2, ℂ)`
matrix in `SU(2)`. Conjugate the rotation generator about the axis `i` by the rotation of `A`. On
left-handed Weyl spinors its matrix is the sum over the axes `j` of the entry in row `j` and column
`i` of the rotation times the matrix of the rotation generator about the axis `j`. -/
lemma leftHandedWeylRepresentation_adjointAction_rotation {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    leftHandedWeylRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) (rotation i)) =
      ∑ j, (Lorentz.SL2C.toLorentzGroup A).1 (Sum.inr j) (Sum.inr i) •
        leftHandedWeylRepresentation (rotation j) := by
  have hinv : (A⁻¹).1 = A.1ᴴ := by
    rw [← Lorentz.SL2C.inverse_coe, ← Matrix.star_eq_conjTranspose]
    exact Matrix.inv_eq_left_inv
      (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1)
  rw [leftHandedWeylRepresentation_adjointAction, hinv, leftHandedWeylRepresentation_rotation,
    Matrix.mul_smul, Matrix.smul_mul,
    Lorentz.SL2C.mul_pauliMatrix_mul_conjTranspose_of_mem_rotations
      (Lorentz.SL2C.toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup hA),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [leftHandedWeylRepresentation_rotation, smul_comm, Complex.coe_smul]

/-- On left-handed Weyl spinors, the matrix of the component `μ` of the Pauli–Lubanski vector at
the transform of a four-momentum `p` by an `SL(2, ℂ)` matrix `A` is the Lorentz transform of the
matrices of the components at `p`, each conjugated by `A`. -/
lemma leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    leftHandedWeylRepresentation (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ) =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν •
        (A.1 * leftHandedWeylRepresentation (pauliLubanski p ν) * (A⁻¹).1) := by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper _ (Lorentz.SL2C.toLorentzGroup_det_one A),
    map_sum]
  simp only [map_smul, leftHandedWeylRepresentation_adjointAction]

/-- Helicity is Lorentz invariant on left-handed Weyl spinors. A spinor `ψ` has helicity `h` at a
four-momentum `p` exactly when its transform by an `SL(2, ℂ)` matrix `A` has helicity `h` at the
transformed four-momentum. -/
lemma hasHelicity_leftHandedWeylRepresentation_toLorentzGroup_smul_iff (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (ψ : Fermion.LeftHandedWeyl) (h : ℝ) :
    HasHelicity leftHandedWeylRepresentation (Lorentz.SL2C.toLorentzGroup A • p)
      (Fermion.LeftHandedWeyl.rep A ψ).val h ↔
      HasHelicity leftHandedWeylRepresentation p ψ.val h :=
  hasHelicity_lorentzGroup_smul_iff (Lorentz.SL2C.toLorentzGroup_det_one A)
    (SpecialLinearGroup.toGL A) fun X => by
      rw [leftHandedWeylRepresentation_adjointAction, ← map_inv]
      rfl

end lorentzAlgebra
