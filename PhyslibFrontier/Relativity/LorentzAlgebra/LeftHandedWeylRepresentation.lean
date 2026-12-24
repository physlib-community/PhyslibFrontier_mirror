/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.Coordinates
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanskiSquare
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
/-!

# The Lorentz algebra on left-handed Weyl spinors

## i. Overview

A left-handed Weyl spinor, Physlib's `Fermion.LeftHandedWeyl`, has two complex components. An
`SL(2, ℂ)` matrix `A` acts on it by multiplying the components, `Fermion.LeftHandedWeyl.rep`. The
same matrix moves four-vectors by `Lorentz.SL2C.toLorentzGroup A`. It sends the matrix
`v⁰ - v⃗·σ⃗` of a four-vector `v` to `A (v⁰ - v⃗·σ⃗) Aᴴ`. In Lean this matrix is
`∑ μ, v μ • (pauliSelfAdjoint' μ).1`. Here we give the infinitesimal version: the representation
of the Lorentz algebra on left-handed Weyl spinors, by two by two complex matrices.

Write `J_j` for the rotation generator `rotation j` and `K_j` for the boost generator `boost j`.
The representation `leftHandedWeylRepresentation` sends `J_j` to `-(I / 2) σ_j` and `K_j` to
`-(1 / 2) σ_j`, with `σ_j` the Pauli matrices and `I` the imaginary unit. An element `X` of
the Lorentz algebra has boost coordinates `a⃗ = boostCoordinates X` and rotation coordinates
`b⃗ = rotationCoordinates X`. It goes to `-(a⃗·σ⃗ + I b⃗·σ⃗) / 2`.
Since both coordinate maps are linear, so is the representation. The factor one half is the
spin one-half. The Hermitian spin operator about the axis `j` is the imaginary unit times the
matrix of `J_j`, which is `σ_j / 2`, with eigenvalues `± 1 / 2`.

The signs are fixed by Physlib's conventions. Write `ρ(X)` for the matrix
`leftHandedWeylRepresentation X` of an element `X` of the Lorentz algebra. Take `A = exp(t ρ(X))`
in `A (v⁰ - v⃗·σ⃗) Aᴴ` and differentiate at `t = 0`. This gives
`ρ(X) (v⁰ - v⃗·σ⃗) + (v⁰ - v⃗·σ⃗) ρ(X)ᴴ`. We prove that it is the matrix of the four-vector `X v`,
the change of `v` under the generator `X`. So the representation is the infinitesimal version of
Physlib's action of `SL(2, ℂ)` on four-vectors.

The matrices `ρ(X)` are traceless, so they lie in the Lie algebra of `SL(2, ℂ)`. The rotation
generators go to anti-Hermitian matrices, so rotations act unitarily. The boost generators go to
Hermitian matrices, so boosts do not act unitarily.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, measures the spin. In this
representation at rest it is `(3 / 4) (m c)²` times the identity, with `m` the mass and `c` the
speed of light. This is `(m c)² s (s + 1)` for the spin `s = 1 / 2`. For a massless particle
moving along `z` it vanishes, as it does in every helicity representation.

## ii. Key results

- `lorentzAlgebra.leftHandedWeylRepresentation` : the representation of the Lorentz algebra on
  left-handed Weyl spinors.
- `lorentzAlgebra.leftHandedWeylRepresentation_boost` and
  `lorentzAlgebra.leftHandedWeylRepresentation_rotation` : the matrices of the boost and rotation
  generators.
- `lorentzAlgebra.leftHandedWeylRepresentation_mul_add_mul_conjTranspose` : the representation is
  the infinitesimal version of the action of `SL(2, ℂ)` on four-vectors.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_restMomentum` : at rest the
  square of the Pauli–Lubanski vector gives spin one-half.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_masslessMomentum` : for a
  massless particle it vanishes.

## iii. Table of contents

- A. The representation
- B. The boost and rotation generators
- C. The square of the Pauli–Lubanski vector

## iv. References

* Steane, An introduction to spinors, section III, equations (40) and (41) (boosts of
  spinors as exponentials of half the rapidity times Pauli matrices; Steane writes four-vectors
  as `t + x⃗·σ⃗`, so his signs differ from Physlib's).
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E40>. [ref: steane2013_spinors]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Pauli matrices, section Pauli vectors (the products, commutators and
  anticommutators of Pauli vectors used here).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Pauli_vectors>. [ref: wikipedia_pauli_matrices]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex PauliMatrix

namespace lorentzAlgebra

/-!

## A. The representation

-/

/-- The representation of the Lorentz algebra on left-handed Weyl spinors, by two by two complex
matrices. An element with boost coordinates `a⃗` and rotation coordinates `b⃗` goes to
`-(a⃗·σ⃗ + I b⃗·σ⃗) / 2`, with `I` the imaginary unit. Its exponentials are `SL(2, ℂ)` matrices,
which act on the spinors by Physlib's `Fermion.LeftHandedWeyl.rep`. -/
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

/-- On left-handed Weyl spinors, an element of the Lorentz algebra with boost coordinates `a⃗` and
rotation coordinates `b⃗` goes to `-(a⃗·σ⃗ + I b⃗·σ⃗) / 2`, with `I` the imaginary unit. -/
lemma leftHandedWeylRepresentation_apply (X : lorentzAlgebra) :
    leftHandedWeylRepresentation X = -((1 / 2 : ℂ) • vectorMatrix (boostCoordinates X) +
      (I / 2) • vectorMatrix (rotationCoordinates X)) := rfl

/-- The matrices of the Lorentz algebra on left-handed Weyl spinors are traceless. So they lie in
the Lie algebra of `SL(2, ℂ)`, and their exponentials have determinant one. -/
lemma trace_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    (leftHandedWeylRepresentation X).trace = 0 := by
  simp [leftHandedWeylRepresentation_apply, trace_vectorMatrix]

/-- The representation on left-handed Weyl spinors is the infinitesimal version of the action of
`SL(2, ℂ)` on four-vectors. The matrix of a four-vector `v` is `v⁰ - v⃗·σ⃗`, in Lean
`∑ μ, v μ • (pauliSelfAdjoint' μ).1`. An `SL(2, ℂ)` matrix `A` sends it to `A (v⁰ - v⃗·σ⃗) Aᴴ`.
Write `ρ(X)` for the matrix `leftHandedWeylRepresentation X` of an element `X` of the Lorentz
algebra. Then `ρ(X) (v⁰ - v⃗·σ⃗) + (v⁰ - v⃗·σ⃗) ρ(X)ᴴ` is the matrix of the four-vector
`X v`. -/
lemma leftHandedWeylRepresentation_mul_add_mul_conjTranspose (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    leftHandedWeylRepresentation X * (∑ μ, v μ • (pauliSelfAdjoint' μ).1) +
      (∑ μ, v μ • (pauliSelfAdjoint' μ).1) * (leftHandedWeylRepresentation X)ᴴ =
      ∑ μ, (⟨X.1 *ᵥ v.val⟩ : Lorentz.Vector 3) μ • (pauliSelfAdjoint' μ).1 := by
  rw [sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix,
    sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix, mulVec_inl_zero, mulVec_inr,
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

/-!

## B. The boost and rotation generators

-/

/-- On left-handed Weyl spinors, the boost generator along the axis `i` is minus one half times
the Pauli matrix of that axis. It is Hermitian, so boosts do not act unitarily. -/
lemma leftHandedWeylRepresentation_boost (i : Fin 3) :
    leftHandedWeylRepresentation (boost i) = -(1 / 2 : ℂ) • σ (Sum.inr i) := by
  rw [leftHandedWeylRepresentation_apply, boostCoordinates_boost, rotationCoordinates_boost,
    vectorMatrix_single, vectorMatrix_zero]
  module

/-- On left-handed Weyl spinors, the rotation generator about the axis `i` is minus the imaginary
unit over two times the Pauli matrix of that axis. The Hermitian spin operator about that axis is
the imaginary unit times it, one half times the Pauli matrix. -/
lemma leftHandedWeylRepresentation_rotation (i : Fin 3) :
    leftHandedWeylRepresentation (rotation i) = -(I / 2) • σ (Sum.inr i) := by
  rw [leftHandedWeylRepresentation_apply, boostCoordinates_rotation, rotationCoordinates_rotation,
    vectorMatrix_single, vectorMatrix_zero]
  module

/-- On left-handed Weyl spinors, the square of a rotation generator is minus one quarter times
the identity. The spin operator about any axis squares to one quarter: its eigenvalues are
`± 1 / 2`. -/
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

variable {c : SpeedOfLight} {m E : ℝ}

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector of a particle at rest is
`(3 / 4) (m c)²` times the identity, with `m` the mass and `c` the speed of light. This is
`(m c)² s (s + 1)` for the spin `s = 1 / 2`. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_restMomentum :
    pauliLubanskiSquare leftHandedWeylRepresentation (Lorentz.Vector.restMomentum c m) =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_restMomentum]
  simp only [leftHandedWeylRepresentation_rotation_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  match_scalars
  ring

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector of a massless particle
of energy `E` moving along the `z` axis vanishes. The two generators of null rotations go to
matrices that square to zero. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_masslessMomentum :
    pauliLubanskiSquare leftHandedWeylRepresentation (Lorentz.Vector.masslessMomentum c E 2) =
      0 := by
  have h01 : σ (Sum.inr 1) * σ (Sum.inr 0) = -(σ (Sum.inr 0) * σ (Sum.inr 1)) := by
    refine eq_neg_of_add_eq_zero_right ?_
    rw [pauliMatrix_anticommutator, KroneckerDelta.eq_zero_of_ne (by decide)]
    simp
  rw [pauliLubanskiSquare_masslessMomentum, map_add, map_sub,
    leftHandedWeylRepresentation_rotation, leftHandedWeylRepresentation_rotation,
    leftHandedWeylRepresentation_boost, leftHandedWeylRepresentation_boost]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, pauliMatrix_mul_self, h01]
  match_scalars <;> ring_nf
  simp only [I_sq]
  ring

end lorentzAlgebra
