/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Weyl.DualRightHanded
public import PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation
/-!

# The Lorentz algebra on dual right-handed Weyl spinors

## i. Overview

A Dirac spinor has a left-handed part and a right-handed part. In the chiral basis an `SL(2, ℂ)`
matrix `A` acts on the left-handed part by `A`. It acts on the right-handed part by `(A⁻¹)ᴴ`, which
is Physlib's representation `Fermion.DualRightHandedWeyl.rep` on dual right-handed Weyl spinors.
This module gives the infinitesimal version of that action. It is the representation
`dualRightHandedWeylRepresentation` of the Lorentz algebra by two by two complex matrices.

Let `M` be the matrix of an element of the Lorentz algebra on left-handed Weyl spinors. It
exponentiates to an `SL(2, ℂ)` matrix `A`, and `(A⁻¹)ᴴ` is then the exponential of `-Mᴴ`. So the
matrix of the same element on dual right-handed Weyl spinors is `-Mᴴ`, minus the conjugate transpose
of `M`.

The rotation generator `rotation i` goes to `-(I / 2) • σ (Sum.inr i)`, as on left-handed
spinors, and both parts of a Dirac spinor have spin one-half. The boost generator
`boost i` goes to `(1 / 2) • σ (Sum.inr i)`, with the opposite sign. Here `σ (Sum.inr i)` is the
Pauli matrix of the axis `i` and `I` is the imaginary unit. The matrix of each boost generator is
`I` times the matrix of the rotation generator about the same axis. So the spinors have the other
chirality, and form the representation `(0, 1 / 2)` of the Lorentz algebra.

With the representation we show the following.

- The square of the Pauli–Lubanski vector is the same as on left-handed spinors. For a massive
  particle this is spin one-half, and for a massless particle it vanishes.
- The matrices of the rotation and boost generators exponentiate to the spin rotations
  `Lorentz.SL2C.rotationAxis` and the lifted boosts `Lorentz.SL2C.boostAxis`. The boosts are the
  inverses of those of left-handed spinors.
- A massless dual right-handed spinor has helicity `1 / 2`, opposite to that of a left-handed one.
- The representation is Lorentz covariant. So helicity is Lorentz invariant.

## ii. Key results

- `lorentzAlgebra.dualRightHandedWeylRepresentation` : the representation of the Lorentz algebra
  on dual right-handed Weyl spinors.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_boost` and
  `lorentzAlgebra.dualRightHandedWeylRepresentation_rotation` : the matrices of the boost and
  rotation generators.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_mul_add_mul_conjTranspose` : the
  representation is the infinitesimal version of an action of `SL(2, ℂ)` on four-vectors.
- `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation` : the square of the
  Pauli–Lubanski vector at a four-momentum `p` is `(3 / 4) * ⟪p, p⟫ₘ` times the identity, the value
  for spin one-half, as on left-handed spinors.
- `lorentzAlgebra.exp_dualRightHandedWeylRepresentation` : the exponentials of the matrices are
  the matrices `(A⁻¹)ᴴ` for the left-handed exponentials `A`.
- A massless dual right-handed spinor has the single helicity `1 / 2`, by the lemma below.
`forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff`
- `lorentzAlgebra.dualRightHandedWeylRepresentation_adjointAction` : the representation is Lorentz
  covariant.
- Helicity is Lorentz invariant, by the lemma below.
`forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff`

## iii. Table of contents

- A. The representation
- B. The boost and rotation generators
- C. The square of the Pauli–Lubanski vector
- D. Finite rotations and boosts
- E. The helicity of massless spinors
- F. Lorentz covariance

## iv. References

* Wikipedia contributors, Bispinor, section Choosing Dirac matrices (in the chiral basis, the two
  Weyl blocks of a Dirac spinor share the rotation generators and have boost generators of
  opposite sign; the dual right-handed block of `(1 / 4) X_{μν} γ^μ γ^ν` is
  `(1 / 4) X_{μν} σ̄^μ σ^ν`).
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]
* Peskin & Schroeder, An Introduction to Quantum Field Theory, section 3.2 (the generators
  `(I / 4) [γ^μ, γ^ν]` on Dirac spinors, block diagonal in the chiral basis).
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, Pauli matrices, section Pauli vectors (the products, commutators and
  anticommutators of Pauli vectors used here).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massless fields, subsection
  Helicity representations (for massless particles `W^μ = λ P^μ`, with the helicity `λ`).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Helicity_representations>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Weyl equation, subsection Helicity (the two chiralities of a massless
  spinor have opposite helicities).
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* Wikipedia contributors, Representation theory of the Lorentz group, subsection
  (m, n)-representations of so(3; 1) (in the representation `(0, n)` each boost generator is `i`
  times the rotation generator about the same axis).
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

/-- The representation of the Lorentz algebra on dual right-handed Weyl spinors, by two by two
complex matrices. The matrix of an element of the Lorentz algebra is minus the conjugate transpose
of its matrix on left-handed Weyl spinors. -/
noncomputable def dualRightHandedWeylRepresentation :
    lorentzAlgebra →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := -(leftHandedWeylRepresentation X)ᴴ
  map_add' X Y := by rw [map_add, conjTranspose_add, neg_add]
  map_smul' r X := by
    rw [map_smul, conjTranspose_smul, star_trivial, smul_neg, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, neg_mul_neg, neg_mul_neg, neg_sub]

/-- The matrix of an element `X` of the Lorentz algebra on dual right-handed Weyl spinors is minus
the conjugate transpose of its matrix on left-handed Weyl spinors. -/
lemma dualRightHandedWeylRepresentation_eq_neg_conjTranspose (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = -(leftHandedWeylRepresentation X)ᴴ := rfl

/-- The conjugate transpose of the matrix of an element `X` of the Lorentz algebra on dual
right-handed Weyl spinors is minus its matrix on left-handed Weyl spinors. -/
lemma conjTranspose_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    (dualRightHandedWeylRepresentation X)ᴴ = -leftHandedWeylRepresentation X := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, conjTranspose_neg,
    conjTranspose_conjTranspose]

/-- The matrix of an element `X` of the Lorentz algebra on dual right-handed Weyl spinors, in terms
of the boost and rotation coordinates of `X`. -/
lemma dualRightHandedWeylRepresentation_apply (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = (1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) -
      (I / 2) • vectorMatrix (rotationCoordinates X) := by
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have h2 : star (I / 2) = -(I / 2) := by simp [star_div₀, neg_div]
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, leftHandedWeylRepresentation_apply,
    conjTranspose_neg, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_vectorMatrix, conjTranspose_vectorMatrix, h1, h2]
  module

/-- The matrix of an element `X` of the Lorentz algebra on dual right-handed Weyl spinors is
traceless. -/
lemma trace_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    (dualRightHandedWeylRepresentation X).trace = 0 := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, trace_neg, trace_conjTranspose,
    trace_leftHandedWeylRepresentation, star_zero, neg_zero]

/-- The representation on dual right-handed Weyl spinors is the infinitesimal version of the
action of `SL(2, ℂ)` on the matrix `∑ μ, v μ • σ μ` of a four-vector `v`, where a matrix `A` acts by
`(A⁻¹)ᴴ` on the left and by `A⁻¹` on the right. -/
lemma dualRightHandedWeylRepresentation_mul_add_mul_conjTranspose (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    dualRightHandedWeylRepresentation X * (∑ μ, v μ • σ μ) +
      (∑ μ, v μ • σ μ) * (dualRightHandedWeylRepresentation X)ᴴ =
      ∑ μ, (⟨X.1 *ᵥ v.val⟩ : Lorentz.Vector 3) μ • σ μ := by
  rw [sum_pauliMatrix_eq_smul_one_add_vectorMatrix, sum_pauliMatrix_eq_smul_one_add_vectorMatrix,
    mulVec_inl_zero, mulVec_inr, vectorMatrix_add, vectorMatrix_smul,
    conjTranspose_dualRightHandedWeylRepresentation, leftHandedWeylRepresentation_apply, neg_neg,
    dualRightHandedWeylRepresentation_apply]
  have key (w : ℝ) (A B S : Matrix (Fin 2) (Fin 2) ℂ) :
      ((1 / 2 : ℂ) • A - (I / 2) • B) * (w • 1 + S) +
        (w • 1 + S) * ((1 / 2 : ℂ) • A + (I / 2) • B) =
      (w : ℂ) • A + (1 / 2 : ℂ) • (A * S + S * A) - (I / 2) • (B * S - S * B) := by
    simp only [sub_mul, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one, ← Complex.coe_smul]
    module
  rw [key, vectorMatrix_anticommutator, vectorMatrix_commutator, ← Complex.coe_smul]
  match_scalars <;> ring_nf
  rw [I_sq, neg_neg]

/-!

## B. The boost and rotation generators

-/

/-- On dual right-handed Weyl spinors, the matrix of the boost generator along the axis `i` is
one half times the Pauli matrix of that axis. -/
lemma dualRightHandedWeylRepresentation_boost (i : Fin 3) :
    dualRightHandedWeylRepresentation (boost i) = (1 / 2 : ℂ) • σ (Sum.inr i) := by
  rw [dualRightHandedWeylRepresentation_apply, boostCoordinates_boost,
    rotationCoordinates_boost, vectorMatrix_single, vectorMatrix_zero]
  module

/-- On dual right-handed Weyl spinors, the matrix of the rotation generator about the axis `i` is
minus the imaginary unit over two times the Pauli matrix of that axis. -/
lemma dualRightHandedWeylRepresentation_rotation (i : Fin 3) :
    dualRightHandedWeylRepresentation (rotation i) = -(I / 2) • σ (Sum.inr i) := by
  rw [dualRightHandedWeylRepresentation_apply, boostCoordinates_rotation,
    rotationCoordinates_rotation, vectorMatrix_single, vectorMatrix_zero]
  module

/-- On dual right-handed Weyl spinors, the matrix of the boost generator along the axis `i` is the
imaginary unit times the matrix of the rotation generator about the same axis. -/
lemma dualRightHandedWeylRepresentation_boost_eq_smul_rotation (i : Fin 3) :
    dualRightHandedWeylRepresentation (boost i) =
      I • dualRightHandedWeylRepresentation (rotation i) := by
  rw [dualRightHandedWeylRepresentation_boost, dualRightHandedWeylRepresentation_rotation,
    smul_smul]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- On dual right-handed Weyl spinors, every element `X` of the Lorentz algebra acts by the
contraction `(1 / 4) X_{μν} σ̄^μ σ^ν`, summed over `μ` and `ν`. Here `X_{μν}` is the lowered entry
`minkowskiMatrix μ μ * X.1 μ ν`. The matrix `σ^ν` is the Pauli matrix `σ ν`, with `σ^0` the
identity. The matrix `σ̄^μ` is `minkowskiMatrix μ μ • σ μ`, that is `(1, -σ⃗)`. -/
lemma dualRightHandedWeylRepresentation_eq_sum (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = (1 / 4 : ℝ) • ∑ μ, ∑ ν,
      (minkowskiMatrix μ μ * X.1 μ ν) • ((minkowskiMatrix μ μ • σ μ) * σ ν) := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, leftHandedWeylRepresentation_eq_sum,
    conjTranspose_smul, star_trivial, ← smul_neg, Finset.sum_comm]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, star_trivial,
    pauliMatrix_selfAdjoint, ← Finset.sum_neg_distrib, ← neg_smul,
    ← minkowskiMatrix_mul_apply_eq_neg X]

/-!

## C. The square of the Pauli–Lubanski vector

-/

variable {c : SpeedOfLight} {m E : ℝ}

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector at a four-momentum
`p` is the conjugate transpose of the square on left-handed Weyl spinors. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose
    (p : Lorentz.Vector 3) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p =
      (pauliLubanskiSquare leftHandedWeylRepresentation p)ᴴ := by
  simp only [pauliLubanskiSquare, dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    neg_mul_neg, ← conjTranspose_mul, conjTranspose_sum, conjTranspose_smul, star_trivial]

open Lorentz.Vector in
/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector at a four-momentum
`p` is three quarters of the Minkowski square of `p` times the identity, the value for spin
one-half, as on left-handed spinors. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation (p : Lorentz.Vector 3) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p = ((3 / 4 : ℝ) * ⟪p, p⟫ₘ) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose,
    pauliLubanskiSquare_leftHandedWeylRepresentation, conjTranspose_smul, conjTranspose_one,
    star_trivial]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector at every
four-momentum `p` on the positive-energy mass shell of mass `m` is `(3 / 4) * (m * c.val) ^ 2` times
the identity, the value for spin one-half, with `c` the speed of light. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_of_mem_massShell
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

open Lorentz.Vector in
/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector vanishes at every
four-momentum `p` with zero Minkowski square, the four-momenta of massless particles. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_zero
    {p : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p = 0 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation, hp, mul_zero, zero_smul]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector of a particle of
mass `m` at rest is `(3 / 4) * (m * c.val) ^ 2` times the identity, where `c` is the speed of light
and `3 / 4` is `s * (s + 1)` for the spin `s = 1 / 2`. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_restMomentum :
    pauliLubanskiSquare dualRightHandedWeylRepresentation (Lorentz.Vector.restMomentum c m) =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_restMomentum_self]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector vanishes for a
massless particle of energy `E` moving along the z axis. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_masslessMomentum :
    pauliLubanskiSquare dualRightHandedWeylRepresentation
      (Lorentz.Vector.masslessMomentum c E 2) = 0 :=
  pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_zero
    (Lorentz.Vector.minkowskiProduct_masslessMomentum_self 2)

/-!

## D. Finite rotations and boosts

-/

/-- The exponential of the matrix of an element `X` of the Lorentz algebra on dual right-handed
Weyl spinors is `(A⁻¹)ᴴ`, with `A` the exponential of its matrix on left-handed Weyl spinors. -/
lemma exp_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    NormedSpace.exp (dualRightHandedWeylRepresentation X) =
      (NormedSpace.exp (leftHandedWeylRepresentation X))⁻¹ᴴ := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, Matrix.exp_neg,
    Matrix.exp_conjTranspose, conjTranspose_nonsing_inv]

/-- On dual right-handed Weyl spinors, the rotation by the angle `θ` about the axis `i` is the spin
rotation `rotationAxis i θ`. -/
lemma exp_dualRightHandedWeylRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp (dualRightHandedWeylRepresentation (θ • rotation i)) =
      (Lorentz.SL2C.rotationAxis i θ).1 := by
  rw [map_smul, dualRightHandedWeylRepresentation_rotation,
    ← leftHandedWeylRepresentation_rotation, ← map_smul,
    exp_leftHandedWeylRepresentation_smul_rotation]

/-- On dual right-handed Weyl spinors, the boost of rapidity `η` along the axis `i` is the lifted
boost `boostAxis i (Real.exp (η / 2))`, the inverse of the left-handed one. -/
lemma exp_dualRightHandedWeylRepresentation_smul_boost (i : Fin 3) (η : ℝ) :
    NormedSpace.exp (dualRightHandedWeylRepresentation (η • boost i)) =
      (Lorentz.SL2C.boostAxis i (Real.exp (η / 2)) (Real.exp_pos _).ne').1 := by
  have h : dualRightHandedWeylRepresentation (η • boost i) =
      leftHandedWeylRepresentation ((-η) • boost i) := by
    rw [map_smul, map_smul, dualRightHandedWeylRepresentation_boost,
      leftHandedWeylRepresentation_boost]
    module
  rw [h, exp_leftHandedWeylRepresentation_smul_boost]
  simp only [neg_neg]

/-!

## E. The helicity of massless spinors

A spinor has helicity `h` at a four-momentum when the imaginary unit times the matrix of each
component of the Pauli–Lubanski vector acts on it as `h` times that component of the
four-momentum. The factor of the imaginary unit makes the matrices of the rotation generators
Hermitian.

-/

/-- On dual right-handed Weyl spinors, the matrix of the time component of the Pauli–Lubanski
vector of a massless particle of energy `E` moving along the z axis is `E / c.val` times the matrix
of the rotation generator about the z axis, with `c` the speed of light. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inl μ)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl, conjTranspose_smul,
    star_trivial, ← smul_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [neg_div]

/-- On dual right-handed Weyl spinors, the matrix of the z component of the Pauli–Lubanski vector
of a massless particle of energy `E` moving along the z axis is `E / c.val` times the matrix of the
rotation generator about the z axis, with `c` the speed of light. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 2)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inr_two, ← pauliLubanski_masslessMomentum_inl 0,
    dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl]

/-- On dual right-handed Weyl spinors, the matrix of the x component of the Pauli–Lubanski vector
of a massless particle of energy `E` moving along the z axis sends spin down to a multiple of spin
up, and spin up to zero. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 0)) =
      (E / c.val) • !![0, -I; 0, 0] := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero, conjTranspose_smul,
    star_trivial, ← smul_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- On dual right-handed Weyl spinors, the matrix of the y component of the Pauli–Lubanski vector
of a massless particle of energy `E` moving along the z axis sends spin down to a multiple of spin
up, and spin up to zero. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 1)) =
      (E / c.val) • !![0, -1; 0, 0] := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one, conjTranspose_smul,
    star_trivial, ← smul_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The spin-up dual right-handed Weyl spinor `basis 0` has helicity `1 / 2`. For a massless
particle of energy `E` moving along the z axis, the imaginary unit times the matrix of the component
`μ` of the Pauli–Lubanski vector acts on it as `1 / 2` times the component `μ` of the
four-momentum. -/
lemma I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_zero
    (μ : Fin 1 ⊕ Fin 3) :
    (I • dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) *ᵥ
      (Fermion.DualRightHandedWeyl.basis 0).val =
      ((1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ) •
        (Fermion.DualRightHandedWeyl.basis 0).val := by
  rw [Fermion.DualRightHandedWeyl.basis_val]
  ext a
  match μ with
  | Sum.inl μ =>
    rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl]
    fin_cases a
    all_goals simp [mulVec, dotProduct]
    linear_combination (-(E / c.val / 2) : ℂ) * I_sq
  | Sum.inr 0 =>
    rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp [mulVec, dotProduct]
  | Sum.inr 1 =>
    rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp [mulVec, dotProduct]
  | Sum.inr 2 =>
    rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a
    all_goals simp [mulVec, dotProduct]
    linear_combination (-(E / c.val / 2) : ℂ) * I_sq

/-- A massless dual right-handed Weyl spinor has the single helicity `1 / 2`. For a massless
particle of nonzero energy `E` moving along the z axis, a nonzero spinor `ψ` has helicity `h`
exactly when `h = 1 / 2` and `ψ` is a multiple of the spin-up spinor `basis 0`. Here `ψ` has
helicity `h` when the imaginary unit times the matrix of each component of the Pauli–Lubanski
vector acts on `ψ` as `h` times that component of the four-momentum. -/
lemma
  forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff
    (hE : E ≠ 0) {ψ : Fermion.DualRightHandedWeyl} (hψ : ψ ≠ 0) (h : ℝ) :
    (∀ μ, (I • dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) *ᵥ ψ.val =
      (h * Lorentz.Vector.masslessMomentum c E 2 μ) • ψ.val) ↔
      h = 1 / 2 ∧ ψ ∈ Submodule.span ℂ {Fermion.DualRightHandedWeyl.basis 0} := by
  have hEc : (E / c.val : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr hE) (ofReal_ne_zero.mpr c.val_pos.ne')
  constructor
  · intro H
    have h1 : ψ.val 1 = 0 := by
      have h' := congrFun (H (Sum.inr 0)) 0
      rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
        Lorentz.Vector.masslessMomentum_apply_inr] at h'
      simp [mulVec, dotProduct] at h'
      tauto
    have h0 : ψ.val 0 ≠ 0 := fun h0 =>
      hψ (Fermion.DualRightHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero h0 h1)
    have h' := congrFun (H (Sum.inl 0)) 0
    rw [dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl] at h'
    simp [mulVec, dotProduct] at h'
    refine ⟨?_, Fermion.DualRightHandedWeyl.mem_span_basis_zero_iff.mpr h1⟩
    have h3 : ((h : ℂ) - 1 / 2) * (E / c.val) * ψ.val 0 = 0 := by
      linear_combination -h' - (E / c.val / 2 * ψ.val 0 : ℂ) * I_sq
    have h4 : (h : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination
        (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h0)).resolve_right hEc
    exact_mod_cast h4
  · rintro ⟨rfl, hmem⟩ μ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Fermion.DualRightHandedWeyl.val_smul, mulVec_smul,
      I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_zero,
      smul_comm]

/-!

## F. Lorentz covariance

-/

/-- On dual right-handed Weyl spinors, conjugating an element `X` of the Lorentz algebra by the
Lorentz transformation of an `SL(2, ℂ)` matrix `A` conjugates the matrix of `X` by `(A⁻¹)ᴴ`. -/
lemma dualRightHandedWeylRepresentation_adjointAction (A : SL(2, ℂ)) (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) X) =
      (A⁻¹).1ᴴ * dualRightHandedWeylRepresentation X * A.1ᴴ := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    leftHandedWeylRepresentation_adjointAction, conjTranspose_mul, conjTranspose_mul, mul_neg,
    neg_mul, mul_assoc]

/-- On dual right-handed Weyl spinors, the matrix of the component `μ` of the Pauli–Lubanski
vector at the transform of a four-momentum `p` by an `SL(2, ℂ)` matrix `A` is the Lorentz transform
of the matrices of the components at `p`, each conjugated by `(A⁻¹)ᴴ`. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    dualRightHandedWeylRepresentation (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ) =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν •
        ((A⁻¹).1ᴴ * dualRightHandedWeylRepresentation (pauliLubanski p ν) * A.1ᴴ) := by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper _ (Lorentz.SL2C.toLorentzGroup_det_one A),
    map_sum]
  simp only [map_smul, dualRightHandedWeylRepresentation_adjointAction]

/-- Helicity is Lorentz invariant on dual right-handed Weyl spinors. A spinor `ψ` has helicity `h`
at a four-momentum `p` exactly when its transform by an `SL(2, ℂ)` matrix `A` has helicity `h` at
the transformed four-momentum. Here `ψ` has helicity `h` at `p` when the imaginary unit times the
matrix of each component of the Pauli–Lubanski vector at `p` acts on `ψ` as `h` times that
component of `p`. -/
lemma
  forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff
    (A : SL(2, ℂ)) (p : Lorentz.Vector 3) (ψ : Fermion.DualRightHandedWeyl) (h : ℝ) :
    (∀ μ, (I • dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ)) *ᵥ
      (Fermion.DualRightHandedWeyl.rep A ψ).val =
      (h * (Lorentz.SL2C.toLorentzGroup A • p) μ) • (Fermion.DualRightHandedWeyl.rep A ψ).val) ↔
      ∀ μ, (I • dualRightHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val =
        (h * p μ) • ψ.val := by
  suffices H : ∀ (A : SL(2, ℂ)) (p : Lorentz.Vector 3) (ψ : Fermion.DualRightHandedWeyl),
      (∀ μ, (I • dualRightHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val =
        (h * p μ) • ψ.val) →
      ∀ μ, (I • dualRightHandedWeylRepresentation
        (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ)) *ᵥ
        (Fermion.DualRightHandedWeyl.rep A ψ).val =
        (h * (Lorentz.SL2C.toLorentzGroup A • p) μ) • (Fermion.DualRightHandedWeyl.rep A ψ).val by
    refine ⟨fun H' => ?_, H A p ψ⟩
    have h' := H A⁻¹ _ _ H'
    rwa [map_inv, inv_smul_smul, Representation.inv_self_apply] at h'
  intro A p ψ H μ
  have hA : A.1ᴴ * (A⁻¹).1ᴴ = 1 := by
    rw [← conjTranspose_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, conjTranspose_one]
  simp only [Fermion.DualRightHandedWeyl.rep_apply, Lorentz.SL2C.inverse_coe]
  rw [dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul, Finset.smul_sum,
    sum_mulVec, Lorentz.Vector.smul_eq_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_comm I, smul_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_mulVec ψ.val, hA,
    one_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← smul_mulVec I, H, mulVec_smul, smul_smul]
  congr 1
  ring

end lorentzAlgebra
