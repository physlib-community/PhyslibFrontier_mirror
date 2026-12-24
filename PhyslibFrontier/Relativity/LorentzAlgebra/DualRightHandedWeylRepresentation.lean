/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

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
opposite sign, which is what tells the two chiralities apart.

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

## ii. Key results

- `lorentzAlgebra.dualRightHandedWeylRepresentation` : the representation of the Lorentz algebra
  on dual right-handed Weyl spinors.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_eq_neg_conjTranspose` and
  `lorentzAlgebra.conjTranspose_dualRightHandedWeylRepresentation` : it is minus the conjugate
  transpose of the left-handed representation.
- `lorentzAlgebra.dualRightHandedWeylRepresentation_boost` and
  `lorentzAlgebra.dualRightHandedWeylRepresentation_rotation` : the matrices of the boost and
  rotation generators.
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

## iii. Table of contents

- A. The representation
- B. The boost and rotation generators
- C. The square of the Pauli–Lubanski vector
- D. Finite rotations and boosts

## iv. References

* Wikipedia contributors, Bispinor, section Choosing Dirac matrices (in the chiral basis, the two
  Weyl blocks of a Dirac spinor share the rotation generators and have boost generators of
  opposite sign).
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]
* Wikipedia contributors, Pauli matrices, section Pauli vectors (the products, commutators and
  anticommutators of Pauli vectors used here).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex PauliMatrix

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

end lorentzAlgebra
