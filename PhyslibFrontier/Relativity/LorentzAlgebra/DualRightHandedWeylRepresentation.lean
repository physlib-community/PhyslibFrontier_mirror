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

A Dirac spinor has a left-handed and a right-handed part. In the chiral basis, Physlib lets an
`SL(2, ℂ)` matrix `A` act on the left-handed part by `A` and on the right-handed part by
`(A⁻¹)ᴴ` (`Fermion.Dirac.rep_toMatrix`). The second is Physlib's representation
`Fermion.DualRightHandedWeyl.rep` on dual right-handed Weyl spinors. Here we give its
infinitesimal version: the representation of the Lorentz algebra on dual right-handed Weyl
spinors, by two by two complex matrices.

Write `J_j` for the rotation generator `rotation j` and `K_j` for the boost generator `boost j`.
The representation `dualRightHandedWeylRepresentation` sends `J_j` to `-(I / 2) σ_j` and `K_j` to
`(1 / 2) σ_j`, with `σ_j` the Pauli matrices and `I` the imaginary unit. An element `X` of the
Lorentz algebra has boost coordinates `a⃗ = boostCoordinates X` and rotation coordinates
`b⃗ = rotationCoordinates X`. It goes to `(a⃗·σ⃗ - I b⃗·σ⃗) / 2`. Rotations act as on
left-handed spinors, so both parts of a Dirac spinor have spin one-half. Boosts act with the
opposite sign, which is what tells the two chiralities apart. The matrix of `K_j` is `I` times the
matrix of `J_j`, while on left-handed spinors the factor is `-I`. So this is the representation
`(0, 1 / 2)` of the Lorentz algebra.

As a contraction with the Minkowski metric, the matrix of `X` is `(1 / 4) X_{μν} σ̄^μ σ^ν`, summed
over `μ` and `ν`. Here `X_{μν}` is the entry `minkowskiMatrix μ μ * X.1 μ ν` of `X` with its first
index lowered. The matrix `σ^μ` is the Pauli matrix `σ μ`, with `σ^0` the identity, and `σ̄^μ` is
`minkowskiMatrix μ μ • σ μ`. The left-handed matrix is `(1 / 4) X_{μν} σ^μ σ̄^ν`, with the two
kinds of matrices in the other order. These are the two chiral blocks of the Dirac formula
`(1 / 4) X_{μν} γ^μ γ^ν`.

Since `(exp M)⁻¹ = exp (-M)`, the matrix `(A⁻¹)ᴴ` of `A = exp(t ρ(X))` is `exp(-t ρ(X)ᴴ)`. Here
`ρ(X)` is the left-handed matrix `leftHandedWeylRepresentation X`. So the dual right-handed matrix
of `X` should be `-ρ(X)ᴴ`, and we prove that it is. The exponential of the dual right-handed
matrix of `X` is then `(A⁻¹)ᴴ` for `A = exp(ρ(X))`, the matrix by which Physlib's
`Fermion.DualRightHandedWeyl.rep` lets `A` act. The spin rotations are unitary, so `(A⁻¹)ᴴ = A`
for them. The finite rotation by the angle `θ` about the axis `j` is therefore again
`Lorentz.SL2C.rotationAxis j θ`, as on left-handed spinors. The lifted boosts are Hermitian, so
`(A⁻¹)ᴴ = A⁻¹` for them. The finite boost of rapidity `η` along the axis `j` is therefore the
inverse of the left-handed one, the lifted boost `Lorentz.SL2C.boostAxis j t` with
`t = exp(η / 2)`.

The sign check against Physlib's conventions uses the matrix `v⁰ + v⃗·σ⃗` of a four-vector `v`,
in Lean `∑ μ, v μ • σ μ`. It is the adjugate of the matrix `v⁰ - v⃗·σ⃗` used for left-handed
spinors. So the matrix `(A⁻¹)ᴴ` sends it to the matrix `v⁰ + v⃗·σ⃗` of the transformed
four-vector. Write `ρ'(X)` for the matrix `dualRightHandedWeylRepresentation X`. We prove that
`ρ'(X) (v⁰ + v⃗·σ⃗) + (v⁰ + v⃗·σ⃗) ρ'(X)ᴴ` is the matrix of the four-vector `X v`, the change of
`v` under the generator `X`.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, is the conjugate transpose of the
one on left-handed spinors, since the sign of `-ρ(X)ᴴ` cancels in its products. So it is the same:
`(3 / 4) ⟪p, p⟫ₘ` times the identity at every four-momentum `p`. For a particle of mass `m` this is
`(3 / 4) (m c)²`, with `c` the speed of light: spin one-half in every frame. For a massless
particle it vanishes.

For a massless particle the Pauli–Lubanski vector itself gives the helicity. On a state of
helicity `h`, the Pauli–Lubanski vector is `h` times the four-momentum. This uses the physicists'
convention. There the generators carry a factor of the imaginary unit `I`. This makes the
rotation generators Hermitian. In this convention the Pauli–Lubanski vector is `I ρ'(W^μ)`,
with `W^μ` the component `pauliLubanski p μ`. Take a particle of energy `E` moving along the z
axis, with four-momentum `masslessMomentum c E 2`. The time and z components of `ρ'(W^μ)` are the
same as on left-handed spinors. The transverse components have the opposite triangular form:
they raise spin down to spin up. So now the spin-up spinor
`ψ = Fermion.DualRightHandedWeyl.basis 0` satisfies `I ρ'(W^μ) ψ = (1 / 2) p^μ ψ` for every `μ`.
It has helicity `1 / 2`, as found from the massless little group in
`PhyslibFrontier/Relativity/Fermions/Weyl/DualRightHanded.lean`. Conversely, a nonzero dual
right-handed spinor `ψ` with `I ρ'(W^μ) ψ = h p^μ ψ` for every `μ` is a multiple of the spin-up
spinor, and `h` is `1 / 2`. The two chiralities of a massless Dirac spinor therefore have opposite
helicities.

The representation is covariant under finite Lorentz transformations. Let `A` be an `SL(2, ℂ)`
matrix and `Λ` its Lorentz transformation. The matrix of the conjugated generator `Λ X Λ⁻¹`, the
adjoint action `adjointAction Λ X`, is `(A⁻¹)ᴴ ρ'(X) Aᴴ`. This follows from the left-handed
covariance, since `ρ'(X) = -ρ(X)ᴴ`.

So helicity is Lorentz invariant. A spinor `ψ` with `I ρ'(W^μ(p)) ψ = h p^μ ψ` for every `μ` is
carried by `A` to a spinor with the same property at `Λ • p`, with the same `h`. So the helicity
`1 / 2` found along the z axis holds at every massless four-momentum. This is done in
`PhyslibFrontier/Relativity/Fermions/Dirac/MomentumSpaceSolutions/Helicity.lean`.

## ii. Key results

- `lorentzAlgebra.dualRightHandedWeylRepresentation` : the representation of the Lorentz algebra
  on dual right-handed Weyl spinors.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_eq_neg_conjTranspose` and
  `lorentzAlgebra.conjTranspose_dualRightHandedWeylRepresentation` : it is minus the conjugate
  transpose of the left-handed representation.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_boost` and
  `lorentzAlgebra.dualRightHandedWeylRepresentation_rotation` : the matrices of the boost and
  rotation generators.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_boost_eq_smul_rotation` : each boost
  generator is `I` times the rotation generator about the same axis, the other chirality.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_eq_sum` : the matrix of every element of the
  Lorentz algebra is `(1 / 4) X_{μν} σ̄^μ σ^ν`.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_mul_add_mul_conjTranspose` : the
  representation is the infinitesimal version of the action of `(A⁻¹)ᴴ` on four-vectors.
- `lorentzAlgebra.exp_dualRightHandedWeylRepresentation` : its exponentials are the matrices
  `(A⁻¹)ᴴ` for the left-handed exponentials `A`.
- `lorentzAlgebra.exp_dualRightHandedWeylRepresentation_smul_rotation` and
  `lorentzAlgebra.exp_dualRightHandedWeylRepresentation_smul_boost` : the finite rotations and
  boosts.
- `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose` : the
  square of the Pauli–Lubanski vector is the conjugate transpose of the left-handed one.
- `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation` : it is
  `(3 / 4) ⟪p, p⟫ₘ` times the identity at every four-momentum `p`.
- `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation_of_mem_massShell` and
  `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation_restMomentum` : it gives
  spin one-half on a positive-energy mass shell, in particular at rest.
- `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_zero` and
  `lorentzAlgebra.pauliLubanskiSquare_dualRightHandedWeylRepresentation_masslessMomentum` : for a
  massless particle it vanishes.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl` and the
  `_inr_zero`, `_inr_one`, `_inr_two` versions : the matrices of the components of the
  Pauli–Lubanski vector for a massless particle moving along the z axis.
- `I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_zero` :
  on the spin-up spinor, `I ρ'(W^μ)` is `1 / 2` times the four-momentum. So its helicity is
  `1 / 2`.
- The converse, for all components `μ` at once, is the lemma below. The multiples of the spin-up
  spinor are the only dual right-handed spinors of definite helicity, and `1 / 2` is the only
  helicity.
`forall_I_smul_dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff`
- `lorentzAlgebra.dualRightHandedWeylRepresentation_adjointAction` : the finite Lorentz
  covariance of the representation.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul` : the
  Pauli–Lubanski vector at a transformed four-momentum.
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
complex matrices. An element with boost coordinates `a⃗` and rotation coordinates `b⃗` goes to
`(a⃗·σ⃗ - I b⃗·σ⃗) / 2`, with `I` the imaginary unit. Its exponentials are the matrices `(A⁻¹)ᴴ` by
which Physlib's `Fermion.DualRightHandedWeyl.rep` lets an `SL(2, ℂ)` matrix `A` act. -/
noncomputable def dualRightHandedWeylRepresentation :
    lorentzAlgebra →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) -
    (I / 2) • vectorMatrix (rotationCoordinates X)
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
    have key (A B A' B' : Matrix (Fin 2) (Fin 2) ℂ) : ((1 / 2 : ℂ) • A - (I / 2) • B) *
          ((1 / 2 : ℂ) • A' - (I / 2) • B') - ((1 / 2 : ℂ) • A' - (I / 2) • B') *
          ((1 / 2 : ℂ) • A - (I / 2) • B) =
        (1 / 4 : ℂ) • (A * A' - A' * A) - (I / 4) • (A * B' - B' * A) -
        (I / 4) • (B * A' - A' * B) + (I ^ 2 / 4) • (B * B' - B' * B) := by
      simp only [sub_mul, mul_sub, smul_mul_smul_comm]
      module
    rw [key, vectorMatrix_commutator, vectorMatrix_commutator, vectorMatrix_commutator,
      vectorMatrix_commutator]
    match_scalars <;> ring_nf <;> simp only [I_sq, I_pow_three] <;> ring

/-- On dual right-handed Weyl spinors, an element of the Lorentz algebra with boost coordinates
`a⃗` and rotation coordinates `b⃗` goes to `(a⃗·σ⃗ - I b⃗·σ⃗) / 2`, with `I` the imaginary unit. -/
lemma dualRightHandedWeylRepresentation_apply (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = (1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) -
      (I / 2) • vectorMatrix (rotationCoordinates X) := rfl

/-- The matrix of an element of the Lorentz algebra on dual right-handed Weyl spinors is minus the
conjugate transpose of its matrix on left-handed Weyl spinors. This is the infinitesimal version
of an `SL(2, ℂ)` matrix `A` acting on the two parts of a Dirac spinor by `A` and `(A⁻¹)ᴴ`. -/
lemma dualRightHandedWeylRepresentation_eq_neg_conjTranspose (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = -(leftHandedWeylRepresentation X)ᴴ := by
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have h2 : star (I / 2) = -(I / 2) := by simp [star_div₀, neg_div]
  rw [dualRightHandedWeylRepresentation_apply, leftHandedWeylRepresentation_apply,
    conjTranspose_neg, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_vectorMatrix, conjTranspose_vectorMatrix, h1, h2]
  module

/-- The conjugate transpose of the matrix of an element of the Lorentz algebra on dual
right-handed Weyl spinors is minus its matrix on left-handed Weyl spinors. -/
lemma conjTranspose_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    (dualRightHandedWeylRepresentation X)ᴴ = -leftHandedWeylRepresentation X := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, conjTranspose_neg,
    conjTranspose_conjTranspose]

/-- The matrices of the Lorentz algebra on dual right-handed Weyl spinors are traceless. So they
lie in the Lie algebra of `SL(2, ℂ)`, and their exponentials have determinant one. -/
lemma trace_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    (dualRightHandedWeylRepresentation X).trace = 0 := by
  simp [dualRightHandedWeylRepresentation_apply, trace_vectorMatrix]

/-- The representation on dual right-handed Weyl spinors is the infinitesimal version of the
action of the matrices `(A⁻¹)ᴴ`, for `A` in `SL(2, ℂ)`, on four-vectors. The matrix
`v⁰ + v⃗·σ⃗` of a four-vector `v`, in Lean `∑ μ, v μ • σ μ`, goes to
`(A⁻¹)ᴴ (v⁰ + v⃗·σ⃗) A⁻¹`. Write `ρ'(X)` for the matrix `dualRightHandedWeylRepresentation X` of an
element `X` of the Lorentz algebra. Then `ρ'(X) (v⁰ + v⃗·σ⃗) + (v⁰ + v⃗·σ⃗) ρ'(X)ᴴ` is the matrix of
the four-vector `X v`. -/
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

/-- On dual right-handed Weyl spinors, the boost generator along the axis `i` is one half times
the Pauli matrix of that axis. It has the opposite sign to the left-handed one. -/
lemma dualRightHandedWeylRepresentation_boost (i : Fin 3) :
    dualRightHandedWeylRepresentation (boost i) = (1 / 2 : ℂ) • σ (Sum.inr i) := by
  rw [dualRightHandedWeylRepresentation_apply, boostCoordinates_boost,
    rotationCoordinates_boost, vectorMatrix_single, vectorMatrix_zero]
  module

/-- On dual right-handed Weyl spinors, the rotation generator about the axis `i` is minus the
imaginary unit over two times the Pauli matrix of that axis, as on left-handed spinors. -/
lemma dualRightHandedWeylRepresentation_rotation (i : Fin 3) :
    dualRightHandedWeylRepresentation (rotation i) = -(I / 2) • σ (Sum.inr i) := by
  rw [dualRightHandedWeylRepresentation_apply, boostCoordinates_rotation,
    rotationCoordinates_rotation, vectorMatrix_single, vectorMatrix_zero]
  module

/-- On dual right-handed Weyl spinors, the boost generator along the axis `i` is the imaginary unit
`I` times the rotation generator about the same axis. On left-handed spinors the factor is `-I`.
So these spinors have the other chirality: they form the representation `(0, 1 / 2)` of the
Lorentz algebra. -/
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
contraction `(1 / 4) X_{μν} σ̄^μ σ^ν`, summed over `μ` and `ν`. Here `X_{μν}` is the
lowered entry `minkowskiMatrix μ μ * X.1 μ ν`. The matrix `σ^ν` is the Pauli matrix `σ ν`, with
`σ^0` the identity. The matrix `σ̄^μ` is `minkowskiMatrix μ μ • σ μ`, that is `(1, -σ⃗)`. The
left-handed formula has `σ^μ σ̄^ν` instead (`leftHandedWeylRepresentation_eq_sum`). The two are
the chiral blocks of the Dirac representation in Peskin and Schroeder, section 3.2. -/
lemma dualRightHandedWeylRepresentation_eq_sum (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation X = (1 / 4 : ℝ) • ∑ μ, ∑ ν,
      (minkowskiMatrix μ μ * X.1 μ ν) • ((minkowskiMatrix μ μ • σ μ) * σ ν) := by
  rw [Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_comm (1 / 4 : ℝ)]
  refine eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation
    dualRightHandedWeylRepresentation.toLinearMap _ (fun i => ?_) (fun i => ?_) X
  · rw [LieHom.coe_toLinearMap, dualRightHandedWeylRepresentation_boost]
    simp [Fintype.sum_sum_type, boost_val_apply, -boost_val,
      minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
    rw [pauliMatrix_inl_zero_eq_one, one_mul, mul_one]
    module
  · rw [LieHom.coe_toLinearMap, dualRightHandedWeylRepresentation_rotation]
    fin_cases i <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, rotation_val_apply, -rotation_val,
      minkowskiMatrix.inr_i_inr_i, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two]
    all_goals (try constructor) <;> ring_nf <;> simp only [I_sq] <;> ring

/-!

## C. The square of the Pauli–Lubanski vector

-/

variable {c : SpeedOfLight} {m E : ℝ}

/-- At every four-momentum `p`, the square of the Pauli–Lubanski vector on dual right-handed Weyl
spinors is the conjugate transpose of the square on left-handed Weyl spinors. Each dual
right-handed matrix is minus the conjugate transpose of the left-handed one, and the sign cancels
in the products. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose
    (p : Lorentz.Vector 3) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p =
      (pauliLubanskiSquare leftHandedWeylRepresentation p)ᴴ := by
  simp only [pauliLubanskiSquare, dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    neg_mul_neg, ← conjTranspose_mul, conjTranspose_sum, conjTranspose_smul, star_trivial]

open Lorentz.Vector in
/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector at any
four-momentum `p` is `(3 / 4) ⟪p, p⟫ₘ` times the identity, as on left-handed Weyl spinors. For a
particle of mass `m` this is `(3 / 4) (m c)²`, with `c` the speed of light: spin one-half in every
frame. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation (p : Lorentz.Vector 3) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p = ((3 / 4 : ℝ) * ⟪p, p⟫ₘ) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_conjTranspose,
    pauliLubanskiSquare_leftHandedWeylRepresentation, conjTranspose_smul, conjTranspose_one,
    star_trivial]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector at every
four-momentum `p` on the positive-energy mass shell of mass `m` is `(3 / 4) (m c)²` times the
identity, with `c` the speed of light. So the whole orbit carries spin one-half. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_of_mem_massShell
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

open Lorentz.Vector in
/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector vanishes at every
four-momentum `p` with `⟪p, p⟫ₘ = 0`, the four-momenta of massless particles. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_zero
    {p : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) :
    pauliLubanskiSquare dualRightHandedWeylRepresentation p = 0 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation, hp, mul_zero, zero_smul]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector of a particle at
rest is `(3 / 4) (m c)²` times the identity, with `m` the mass and `c` the speed of light. This is
`(m c)² s (s + 1)` for the spin `s = 1 / 2`. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_restMomentum :
    pauliLubanskiSquare dualRightHandedWeylRepresentation (Lorentz.Vector.restMomentum c m) =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_dualRightHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_restMomentum_self]

/-- On dual right-handed Weyl spinors, the square of the Pauli–Lubanski vector of a massless
particle of energy `E` moving along the `z` axis vanishes, as for every massless
four-momentum. -/
lemma pauliLubanskiSquare_dualRightHandedWeylRepresentation_masslessMomentum :
    pauliLubanskiSquare dualRightHandedWeylRepresentation
      (Lorentz.Vector.masslessMomentum c E 2) = 0 :=
  pauliLubanskiSquare_dualRightHandedWeylRepresentation_eq_zero
    (Lorentz.Vector.minkowskiProduct_masslessMomentum_self 2)

/-!

## D. Finite rotations and boosts

-/

/-- The exponential of the dual right-handed matrix of an element `X` of the Lorentz algebra is
`(A⁻¹)ᴴ`, with `A` the exponential of the left-handed matrix of `X`. This is the matrix by which
Physlib's `Fermion.DualRightHandedWeyl.rep` lets `A` act on dual right-handed Weyl spinors. -/
lemma exp_dualRightHandedWeylRepresentation (X : lorentzAlgebra) :
    NormedSpace.exp (dualRightHandedWeylRepresentation X) =
      (NormedSpace.exp (leftHandedWeylRepresentation X))⁻¹ᴴ := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose, Matrix.exp_neg,
    Matrix.exp_conjTranspose, conjTranspose_nonsing_inv]

/-- On dual right-handed Weyl spinors, the rotation by the angle `θ` about the axis `i` is
`exp(-I θ σ_i / 2)`, with `σ_i` the Pauli matrix of the axis `i` and `I` the imaginary unit. It is
the spin rotation `rotationAxis i θ`, as on left-handed spinors. -/
lemma exp_dualRightHandedWeylRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp (dualRightHandedWeylRepresentation (θ • rotation i)) =
      (Lorentz.SL2C.rotationAxis i θ).1 := by
  rw [map_smul, dualRightHandedWeylRepresentation_rotation,
    ← leftHandedWeylRepresentation_rotation, ← map_smul,
    exp_leftHandedWeylRepresentation_smul_rotation]

/-- On dual right-handed Weyl spinors, the boost of rapidity `η` along the axis `i` is
`exp(η σ_i / 2)`, with `σ_i` the Pauli matrix of the axis `i`. It is Physlib's lifted boost
`boostAxis i t` with `t = exp(η / 2)`, the inverse of the left-handed one. The two
chiralities are boosted in opposite ways. -/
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

-/

/-- On dual right-handed Weyl spinors, the time component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis is `E / c` times
`!![-(I / 2), 0; 0, I / 2]`. Here `c` is the speed of light and `I` is the imaginary unit. It is
the same matrix as on left-handed spinors, since the two chiralities share the rotation
generators. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl (μ : Fin 1) :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inl μ)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inl, map_smul, dualRightHandedWeylRepresentation_rotation,
    ← leftHandedWeylRepresentation_rotation, ← map_smul, ← pauliLubanski_masslessMomentum_inl μ,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl]

/-- On dual right-handed Weyl spinors, the z component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis equals its time component. It is `E / c`
times `!![-(I / 2), 0; 0, I / 2]`, with `c` the speed of light and `I` the imaginary unit. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 2)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inr_two, ← pauliLubanski_masslessMomentum_inl 0,
    dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl]

/-- On dual right-handed Weyl spinors, the x component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis is `E / c` times `!![0, -I; 0, 0]`. Here
`c` is the speed of light and `I` is the imaginary unit. This matrix sends spin down to spin up
and spin up to zero, the opposite of the left-handed one. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 0)) =
      (E / c.val) • !![0, -I; 0, 0] := by
  rw [pauliLubanski_masslessMomentum_inr_zero, map_smul, map_add,
    dualRightHandedWeylRepresentation_rotation, dualRightHandedWeylRepresentation_boost,
    pauliMatrix_inr_zero, pauliMatrix_inr_one]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp
  all_goals ring_nf

/-- On dual right-handed Weyl spinors, the y component of the Pauli–Lubanski vector of a
massless particle of energy `E` moving along the z axis is `E / c` times `!![0, -1; 0, 0]`, with
`c` the speed of light. This matrix sends spin down to spin up and spin up to zero. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one :
    dualRightHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 1)) =
      (E / c.val) • !![0, -1; 0, 0] := by
  rw [pauliLubanski_masslessMomentum_inr_one, map_smul, map_sub,
    dualRightHandedWeylRepresentation_rotation, dualRightHandedWeylRepresentation_boost,
    pauliMatrix_inr_zero, pauliMatrix_inr_one]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp
  all_goals ring_nf
  all_goals norm_num [I_sq]

/-- The spin-up spinor `basis 0` has helicity `1 / 2`. Take a massless particle of energy `E`
moving along the z axis, with four-momentum `p = masslessMomentum c E 2`, where `c` is the speed of
light. Write `ρ'(W^μ)` for the matrix of the component `μ` of its Pauli–Lubanski vector on dual
right-handed spinors, and `I` for the imaginary unit. On the spin-up spinor, the matrix
`I ρ'(W^μ)` acts as `(1 / 2) p^μ`, for every `μ`. The factor `I` is the physicists' convention.
It makes the rotation generators Hermitian. -/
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

/-- A massless dual right-handed spinor has the single helicity `1 / 2`. Take a massless particle
of nonzero energy `E` moving along the z axis, with four-momentum `p = masslessMomentum c E 2`,
where `c` is the speed of light. Write `ρ'(W^μ)` for the matrix of the component `μ` of its
Pauli–Lubanski vector on dual right-handed spinors, and `I` for the imaginary unit. Let `ψ` be a
nonzero dual right-handed spinor and `h` a real number. Then `I ρ'(W^μ) ψ = h p^μ ψ` for every `μ`
exactly when `h = 1 / 2` and `ψ` is a multiple of the spin-up spinor `basis 0`. -/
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

/-- The representation on dual right-handed Weyl spinors is Lorentz covariant. Let `A` be an
`SL(2, ℂ)` matrix and `Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Let `X` be
an element of the Lorentz algebra, and write `ρ'(X)` for its matrix
`dualRightHandedWeylRepresentation X`. The matrix of the conjugated generator `Λ X Λ⁻¹`, the
adjoint action `adjointAction Λ X`, is `(A⁻¹)ᴴ ρ'(X) Aᴴ`. Here `(A⁻¹)ᴴ` is the matrix by which
Physlib's `Fermion.DualRightHandedWeyl.rep` lets `A` act, and `Aᴴ` is its inverse. -/
lemma dualRightHandedWeylRepresentation_adjointAction (A : SL(2, ℂ)) (X : lorentzAlgebra) :
    dualRightHandedWeylRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) X) =
      (A⁻¹).1ᴴ * dualRightHandedWeylRepresentation X * A.1ᴴ := by
  rw [dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    dualRightHandedWeylRepresentation_eq_neg_conjTranspose,
    leftHandedWeylRepresentation_adjointAction, conjTranspose_mul, conjTranspose_mul, mul_neg,
    neg_mul, mul_assoc]

/-- On dual right-handed Weyl spinors, the Pauli–Lubanski vector transforms as a four-vector,
with its components conjugated by the spin lift. Let `A` be an `SL(2, ℂ)` matrix and `Λ` its
Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Write `ρ'(W^ν(p))` for the matrix of the
component `pauliLubanski p ν` at a four-momentum `p`. Then `ρ'(W^μ(Λ • p))` is the sum over `ν` of
the matrix entry `Λ.1 μ ν` times `(A⁻¹)ᴴ ρ'(W^ν(p)) Aᴴ`. -/
lemma dualRightHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    dualRightHandedWeylRepresentation (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ) =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν •
        ((A⁻¹).1ᴴ * dualRightHandedWeylRepresentation (pauliLubanski p ν) * A.1ᴴ) := by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper _ (Lorentz.SL2C.toLorentzGroup_det_one A),
    map_sum]
  simp only [map_smul, dualRightHandedWeylRepresentation_adjointAction]

/-- Helicity is Lorentz invariant on dual right-handed Weyl spinors. Let `A` be an `SL(2, ℂ)`
matrix and `Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Let `p` be a
four-momentum, `ψ` a dual right-handed spinor and `h` a real number. Write `ρ'(W^μ(p))` for the
matrix of the component `pauliLubanski p μ` of the Pauli–Lubanski vector at `p`, and `I` for the
imaginary unit. Write `ψ'` for the transformed spinor `Fermion.DualRightHandedWeyl.rep A ψ`. Then
`I ρ'(W^μ(Λ • p)) ψ' = h (Λ • p)^μ ψ'` for every `μ` exactly when `I ρ'(W^μ(p)) ψ = h p^μ ψ` for
every `μ`. So a spinor of helicity `h` at `p` is carried to a spinor of the same helicity at
`Λ • p`. -/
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
