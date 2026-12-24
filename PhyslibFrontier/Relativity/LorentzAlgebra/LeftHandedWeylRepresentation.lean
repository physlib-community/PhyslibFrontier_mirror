/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.LorentzAlgebra.Basis
public import PhyslibFrontier.Relativity.LorentzAlgebra.Coordinates
public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanskiSquare
public import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
public import Physlib.Mathematics.ForMathlib.DataStructures.Matrix.LieTrace
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.BoostAxis
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PauliMatrix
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
matrix of `J_j`, which is `σ_j / 2`, with eigenvalues `± 1 / 2`. The matrix of `K_j` is `-I`
times the matrix of `J_j`. So the representation has one chirality: it is the representation
`(1 / 2, 0)` of the Lorentz algebra.

The textbooks write the same matrix as a contraction with the Minkowski metric. Write `σ^μ` for
the Pauli matrix `σ μ`, with `σ^0` the identity, and `σ̄^μ` for `minkowskiMatrix μ μ • σ μ`, the
matrices `(1, -σ⃗)`. Write `X_{μν}` for the entry `minkowskiMatrix μ μ * X.1 μ ν` of `X` with its
first index lowered. Then the matrix of `X` is `(1 / 4) X_{μν} σ^μ σ̄^ν`, summed over `μ` and `ν`.
It is the left-handed block of the Dirac formula `(1 / 4) X_{μν} γ^μ γ^ν`, since in the chiral
basis the product `γ^μ γ^ν` has the blocks `σ^μ σ̄^ν` and `σ̄^μ σ^ν`.

The signs are fixed by Physlib's conventions. Write `ρ(X)` for the matrix
`leftHandedWeylRepresentation X` of an element `X` of the Lorentz algebra. Take `A = exp(t ρ(X))`
in `A (v⁰ - v⃗·σ⃗) Aᴴ` and differentiate at `t = 0`. This gives
`ρ(X) (v⁰ - v⃗·σ⃗) + (v⁰ - v⃗·σ⃗) ρ(X)ᴴ`. We prove that it is the matrix of the four-vector `X v`,
the change of `v` under the generator `X`. So the representation is the infinitesimal version of
Physlib's action of `SL(2, ℂ)` on four-vectors.

The matrices `ρ(X)` are traceless, so they lie in the Lie algebra of `SL(2, ℂ)`. The rotation
generators go to anti-Hermitian matrices, so rotations act unitarily. The boost generators go to
Hermitian matrices, so boosts do not act unitarily.

Exponentiating the generators gives the finite spin transformations. The rotation by the angle `θ`
about the axis `j` becomes `exp(ρ(θ J_j)) = exp(-I θ σ_j / 2)`, the spin rotation
`Lorentz.SL2C.rotationAxis j θ`. The boost of rapidity `η` along the axis `j` becomes
`exp(ρ(η K_j)) = exp(-η σ_j / 2)`, Physlib's lifted boost `Lorentz.SL2C.boostAxis j t` with
`t = exp(-η / 2)`. The Lorentz image of the spin rotation is `exp(θ J_j)`
(`Lorentz.SL2C.toLorentzGroup_rotationAxis`). Physlib defines its Lorentz boost
`LorentzGroup.boostAxis j t` as the image of the lifted boost,
`Lorentz.SL2C.toLorentzGroup (Lorentz.SL2C.boostAxis j t)`. For `t = exp(-η / 2)` this Lorentz
boost is `exp(η K_j)` (`LorentzGroup.coe_boostAxis_exp_neg_div_two_eq_exp_smul_boost`). So
exponentiating in the spinor representation and then mapping to the Lorentz group agrees with
exponentiating the generator itself.

This holds for every element `X` of the Lorentz algebra, not only for the generators. Since
`ρ(X)` is traceless, `exp(ρ(X))` has determinant one, so it is an `SL(2, ℂ)` matrix. The Lorentz
image of `exp(ρ(X))` under `Lorentz.SL2C.toLorentzGroup` is `exp X`. Take a four-vector `v` and a
real number `t`.
The proof differentiates `exp(t ρ(X)) V(exp(-t X) exp X v) exp(t ρ(X))ᴴ` in `t`, where `V(w)` is
the matrix `w⁰ - w⃗·σ⃗` of a four-vector `w`. In Lean, `V(w)` is
`Lorentz.Vector.toHermitianMatrix w`, which depends linearly on `w`. So the derivative of `V`
along a curve of four-vectors is the matrix of the tangent vector. The infinitesimal covariance,
written with `Lorentz.Vector.toHermitianMatrix`, is
`toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose`. By it the
derivative vanishes, so the expression is constant. Every finite restricted Lorentz
transformation `exp X` therefore has an explicit spin lift `exp(ρ(X))`. In particular, a
generator that annihilates a four-momentum `p` exponentiates into the little group of `p` in
`SL(2, ℂ)`. This applies to each component of the Pauli–Lubanski vector at `p`.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, measures the spin. In this
representation it is `(3 / 4) ⟪p, p⟫ₘ` times the identity at every four-momentum `p`. This
follows from the single chirality, by
`lorentzAlgebra.pauliLubanskiSquare_of_boost_eq_smul_rotation`. For a
particle of mass `m` this is `(3 / 4) (m c)²`, with `c` the speed of light, at rest and in every
other frame. This is `(m c)² s (s + 1)` for the spin `s = 1 / 2`. For a massless particle it
vanishes, as it does in every helicity representation.

For a massless particle the Pauli–Lubanski vector itself gives the helicity. On a state of
helicity `h`, the Pauli–Lubanski vector is `h` times the four-momentum. This uses the physicists'
convention. There the generators carry a factor of the imaginary unit `I`. This makes the
rotation generators Hermitian. In this convention the Pauli–Lubanski vector is `I ρ(W^μ)`,
with `W^μ` the component `pauliLubanski p μ`. Take a particle of energy `E` moving along the z
axis, with four-momentum `masslessMomentum c E 2`. We compute the matrices `ρ(W^μ)` at this
four-momentum. The time and z components are both `E / c` times `!![-(I / 2), 0; 0, I / 2]`. The
transverse components are nilpotent: they lower spin up to spin down. The spin-down spinor
`ψ = Fermion.LeftHandedWeyl.basis 1` therefore satisfies `I ρ(W^μ) ψ = -(1 / 2) p^μ ψ` for every
`μ`. So it has helicity `-1 / 2`, as found from the massless little group in
`PhyslibFrontier/Relativity/Fermions/Weyl/LeftHanded.lean`. Conversely, a nonzero left-handed
spinor `ψ` with `I ρ(W^μ) ψ = h p^μ ψ` for every `μ` is a multiple of the spin-down spinor, and
`h` is `-1 / 2`. So a massless left-handed spinor has the single helicity `-1 / 2`.

The representation is covariant under finite Lorentz transformations. Let `A` be an `SL(2, ℂ)`
matrix and `Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Conjugating a generator
`X` by `Λ` gives the generator `Λ X Λ⁻¹`, the adjoint action `adjointAction Λ X`. Its matrix is
`A ρ(X) A⁻¹`. This covariance carries the Pauli–Lubanski matrices from `p` to `Λ • p`. The proof
uses that a traceless matrix `M` with `M V(v) + V(v) Mᴴ = V(X v)` for every four-vector `v` is
`ρ(X)`. Here `V(v)` is again the Hermitian matrix `Lorentz.Vector.toHermitianMatrix v`.

So helicity is Lorentz invariant. A spinor `ψ` with `I ρ(W^μ(p)) ψ = h p^μ ψ` for every `μ` is
carried by `A` to a spinor with the same property at `Λ • p`, with the same `h`. Every massless
four-momentum is `Λ • p` for `p` along the z axis. So the helicity `-1 / 2` found along the z axis
holds at every massless four-momentum. This is done in
`PhyslibFrontier/Relativity/Fermions/Dirac/MomentumSpaceSolutions/Helicity.lean`, where the
massless left-handed spinors are described by the massless Dirac equation.

## ii. Key results

- `lorentzAlgebra.leftHandedWeylRepresentation` : the representation of the Lorentz algebra on
  left-handed Weyl spinors.
- `lorentzAlgebra.leftHandedWeylRepresentation_boost` and
  `lorentzAlgebra.leftHandedWeylRepresentation_rotation` : the matrices of the boost and rotation
  generators.
- `lorentzAlgebra.leftHandedWeylRepresentation_boost_eq_smul_rotation` : each boost generator is
  `-I` times the rotation generator about the same axis, one chirality.
- `lorentzAlgebra.leftHandedWeylRepresentation_eq_sum` : the matrix of every element of the
  Lorentz algebra is `(1 / 4) X_{μν} σ^μ σ̄^ν`.
- `lorentzAlgebra.leftHandedWeylRepresentation_mul_add_mul_conjTranspose` : the representation is
  the infinitesimal version of the action of `SL(2, ℂ)` on four-vectors.
- `lorentzAlgebra.eq_leftHandedWeylRepresentation_of_trace_eq_zero` : conversely, the
  infinitesimal covariance determines the matrix of a generator.
- `lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_rotation` and
  `lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_boost` : the exponentials of the rotation
  and boost generators are the lifted rotations `Lorentz.SL2C.rotationAxis` and Physlib's lifted
  boosts `Lorentz.SL2C.boostAxis`.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation` : the square of the
  Pauli–Lubanski vector is `(3 / 4) ⟪p, p⟫ₘ` times the identity at every four-momentum `p`.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_of_mem_massShell` : it gives
  spin one-half at every four-momentum on a positive-energy mass shell.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_restMomentum` : at rest the
  square of the Pauli–Lubanski vector gives spin one-half.
- `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_eq_zero` and
  `lorentzAlgebra.pauliLubanskiSquare_leftHandedWeylRepresentation_masslessMomentum` : for a
  massless particle it vanishes.
- `lorentzAlgebra.det_exp_leftHandedWeylRepresentation` : `exp(ρ(X))` has determinant one for
  every element `X` of the Lorentz algebra, so it is an `SL(2, ℂ)` matrix.
- `lorentzAlgebra.mk_exp_leftHandedWeylRepresentation_smul_rotation` and
  `lorentzAlgebra.mk_exp_leftHandedWeylRepresentation_smul_boost` : as elements of `SL(2, ℂ)`,
  the exponentials of the rotation and boost generators are `Lorentz.SL2C.rotationAxis` and
  `Lorentz.SL2C.boostAxis`.
- `lorentzAlgebra.toLorentzGroup_exp_leftHandedWeylRepresentation` : the Lorentz image of
  `exp(ρ(X))` is `exp X`, for every element `X` of the Lorentz algebra.
- `lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_pauliLubanski_mem_comap_stabilizer` : the
  components of the Pauli–Lubanski vector at a four-momentum generate elements of its little group
  in `SL(2, ℂ)`.
- `lorentzAlgebra.leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl` and the
  `_inr_zero`, `_inr_one`, `_inr_two` versions : the matrices of the components of the
  Pauli–Lubanski vector for a massless particle moving along the z axis.
- `I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_one` : on the
  spin-down spinor, `I ρ(W^μ)` is `-1 / 2` times the four-momentum. So its helicity is `-1 / 2`.
- `forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff` :
  the multiples of the spin-down spinor are the only left-handed spinors of definite helicity,
  and `-1 / 2` is the only helicity.
- `lorentzAlgebra.leftHandedWeylRepresentation_adjointAction` : the finite Lorentz covariance of
  the representation, `A ρ(X) A⁻¹` for the conjugated generator.
- `lorentzAlgebra.leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul` : the
  Pauli–Lubanski vector at a transformed four-momentum.
- `forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff` :
  helicity is Lorentz invariant.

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

/-- The infinitesimal covariance in terms of the linear map `Lorentz.Vector.toHermitianMatrix`,
which sends a four-vector `v` to its matrix `V(v) = v⁰ - v⃗·σ⃗`. Write `ρ(X)` for the matrix
`leftHandedWeylRepresentation X` of an element `X` of the Lorentz algebra. Then
`V(X v) = ρ(X) V(v) + V(v) ρ(X)ᴴ`. In this form it gives the derivative of `V` along the curve
`t ↦ exp(t X) v`. -/
lemma toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose
    (X : lorentzAlgebra) (v : Lorentz.Vector 3) :
    Lorentz.Vector.toHermitianMatrix ⟨X.1 *ᵥ v.val⟩ =
      leftHandedWeylRepresentation X * Lorentz.Vector.toHermitianMatrix v +
        Lorentz.Vector.toHermitianMatrix v * (leftHandedWeylRepresentation X)ᴴ := by
  rw [Lorentz.Vector.toHermitianMatrix_apply, Lorentz.Vector.toHermitianMatrix_apply,
    leftHandedWeylRepresentation_mul_add_mul_conjTranspose]

/-- The left-handed matrix of a generator is fixed by the infinitesimal covariance. Let `X` be an
element of the Lorentz algebra and `M` a traceless two by two complex matrix. Write `V(v)` for the
matrix `Lorentz.Vector.toHermitianMatrix v` of a four-vector `v`. Suppose
`M V(v) + V(v) Mᴴ = V(X v)` for every `v`. Then `M` is the matrix
`leftHandedWeylRepresentation X`. The time basis vector shows that the difference `D` of the two
matrices is anti-Hermitian. The spatial basis vectors then show that `D` commutes with the Pauli
matrices, so `D` is a multiple of the identity. Its trace vanishes, so `D` is zero. -/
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
      toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose,
      sub_self]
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

/-- On left-handed Weyl spinors, the boost generator along the axis `i` is minus the imaginary unit
`I` times the rotation generator about the same axis. So these spinors have one chirality: they
form the representation `(1 / 2, 0)` of the Lorentz algebra. -/
lemma leftHandedWeylRepresentation_boost_eq_smul_rotation (i : Fin 3) :
    leftHandedWeylRepresentation (boost i) = (-I) • leftHandedWeylRepresentation (rotation i) := by
  rw [leftHandedWeylRepresentation_boost, leftHandedWeylRepresentation_rotation, smul_smul]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- On left-handed Weyl spinors, every element `X` of the Lorentz algebra acts by the textbook
contraction `(1 / 4) X_{μν} σ^μ σ̄^ν`, summed over `μ` and `ν`. Here `X_{μν}` is the lowered
entry `minkowskiMatrix μ μ * X.1 μ ν`. The matrix `σ^μ` is the Pauli matrix `σ μ`, with `σ^0` the
identity. The matrix `σ̄^ν` is `minkowskiMatrix ν ν • σ ν`, that is `(1, -σ⃗)`. Both sides are
linear in `X`, so it is enough to check the boost and rotation generators. -/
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

open Lorentz.Vector in
/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector at any four-momentum `p`
is `(3 / 4) ⟪p, p⟫ₘ` times the identity. For a particle of mass `m` this is `(3 / 4) (m c)²`, with
`c` the speed of light: spin one-half in every frame. The boost generators are minus the imaginary
unit times the rotation generators. So the square is `-⟪p, p⟫ₘ` times the sum of the three squared
rotation generators, each `-(1 / 4)` times the identity. -/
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

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector at every four-momentum
`p` on the positive-energy mass shell of mass `m` is `(3 / 4) (m c)²` times the identity, with
`c` the speed of light. So the whole orbit carries spin one-half, not only the rest momentum. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_of_mem_massShell {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare leftHandedWeylRepresentation p = ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_leftHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

open Lorentz.Vector in
/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector vanishes at every
four-momentum `p` with `⟪p, p⟫ₘ = 0`, the four-momenta of massless particles. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_eq_zero
    {p : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) :
    pauliLubanskiSquare leftHandedWeylRepresentation p = 0 := by
  rw [pauliLubanskiSquare_leftHandedWeylRepresentation, hp, mul_zero, zero_smul]

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector of a particle at rest is
`(3 / 4) (m c)²` times the identity, with `m` the mass and `c` the speed of light. This is
`(m c)² s (s + 1)` for the spin `s = 1 / 2`. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_restMomentum :
    pauliLubanskiSquare leftHandedWeylRepresentation (Lorentz.Vector.restMomentum c m) =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_leftHandedWeylRepresentation,
    Lorentz.Vector.minkowskiProduct_restMomentum_self]

/-- On left-handed Weyl spinors, the square of the Pauli–Lubanski vector of a massless particle
of energy `E` moving along the `z` axis vanishes, as for every massless four-momentum. -/
lemma pauliLubanskiSquare_leftHandedWeylRepresentation_masslessMomentum :
    pauliLubanskiSquare leftHandedWeylRepresentation (Lorentz.Vector.masslessMomentum c E 2) =
      0 :=
  pauliLubanskiSquare_leftHandedWeylRepresentation_eq_zero
    (Lorentz.Vector.minkowskiProduct_masslessMomentum_self 2)

/-!

## D. Finite rotations and boosts

-/

/-- On left-handed Weyl spinors, the rotation by the angle `θ` about the axis `i` is
`exp(ρ(θ J_i)) = exp(-I θ σ_i / 2)`. Here `ρ(θ J_i)` is the matrix of `θ` times the rotation
generator, `σ_i` is the Pauli matrix of the axis `i`, and `I` is the imaginary unit. It is the
spin rotation `rotationAxis i θ`, whose Lorentz image is `exp(θ J_i)`. -/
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

/-- On left-handed Weyl spinors, the boost of rapidity `η` along the axis `i` is
`exp(ρ(η K_i)) = exp(-η σ_i / 2)`. Here `ρ(η K_i)` is the matrix of `η` times the boost generator,
and `σ_i` is the Pauli matrix of the axis `i`. It is Physlib's lifted boost `boostAxis i t` with
`t = exp(-η / 2)`, whose Lorentz image is `exp(η K_i)`. -/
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

/-- On left-handed Weyl spinors, the finite transformation `exp(ρ(X))` generated by an element `X`
of the Lorentz algebra has determinant one. Here `ρ(X)` is the matrix
`leftHandedWeylRepresentation X`. Its trace vanishes, and `det(exp A) = exp(tr A)` for every
square complex matrix `A`. So
`exp(ρ(X))` is an `SL(2, ℂ)` matrix. -/
lemma det_exp_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    (NormedSpace.exp (leftHandedWeylRepresentation X)).det = 1 := by
  rw [Matrix.det_exp_of_fintype, trace_leftHandedWeylRepresentation, NormedSpace.exp_zero]

/-- The rotation by the angle `θ` about the axis `i`, as an element of `SL(2, ℂ)`. The matrix
`exp(ρ(θ J_i))`, with `ρ(θ J_i)` the left-handed matrix of `θ` times the rotation generator, is the
spin rotation `rotationAxis i θ`. -/
lemma mk_exp_leftHandedWeylRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation (θ • rotation i)))
      (det_exp_leftHandedWeylRepresentation _) = Lorentz.SL2C.rotationAxis i θ := by
  refine Subtype.ext ?_
  exact exp_leftHandedWeylRepresentation_smul_rotation i θ

/-- The boost of rapidity `η` along the axis `i`, as an element of `SL(2, ℂ)`. The matrix
`exp(ρ(η K_i))`, with `ρ(η K_i)` the left-handed matrix of `η` times the boost generator, is
Physlib's lifted boost `boostAxis i t` with `t = exp(-η / 2)`. -/
lemma mk_exp_leftHandedWeylRepresentation_smul_boost (i : Fin 3) (η : ℝ) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation (η • boost i)))
      (det_exp_leftHandedWeylRepresentation _) =
      Lorentz.SL2C.boostAxis i (Real.exp (-η / 2)) (Real.exp_pos _).ne' := by
  refine Subtype.ext ?_
  exact exp_leftHandedWeylRepresentation_smul_boost i η

section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

/-- The finite spin transformation `exp(ρ(X))` moves four-vectors by `exp X`. Here `ρ(X)` is the
matrix `leftHandedWeylRepresentation X` of an element `X` of the Lorentz algebra. Write `V(v)` for
the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v`, in Lean `Lorentz.Vector.toHermitianMatrix v`. Then
`exp(ρ(X)) V(v) exp(ρ(X))ᴴ = V(exp X v)`. The proof shows that
`exp(t ρ(X)) V(exp(-t X) exp X v) exp(t ρ(X))ᴴ`, with `t` a real parameter, does not depend on
`t`. Its derivative vanishes by the infinitesimal covariance
`toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose`. -/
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
    have key := toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose
      (-X) ⟨NormedSpace.exp (t • -X.1) *ᵥ u⟩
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

/-- The spin lift of a finite Lorentz transformation. Let `X` be an element of the Lorentz
algebra, and `ρ(X)` its matrix `leftHandedWeylRepresentation X`. The Lorentz image
`toLorentzGroup` of the `SL(2, ℂ)` matrix `exp(ρ(X))` is the Lorentz transformation `exp X`. So
exponentiating on spinors and then mapping to the Lorentz group agrees with exponentiating `X`
itself. -/
lemma toLorentzGroup_exp_leftHandedWeylRepresentation (X : lorentzAlgebra) :
    Lorentz.SL2C.toLorentzGroup (Matrix.SpecialLinearGroup.mk
      (NormedSpace.exp (leftHandedWeylRepresentation X)) (det_exp_leftHandedWeylRepresentation X)) =
      ⟨NormedSpace.exp X.1, exp_mem_lorentzGroup X⟩ := by
  refine Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
  have h := Lorentz.SL2C.mul_sum_pauliSelfAdjoint'_mul_conjTranspose
    (Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation X))
      (det_exp_leftHandedWeylRepresentation X)) ⟨v⟩
  rw [SpecialLinearGroup.coe_mk, ← Lorentz.Vector.toHermitianMatrix_apply,
    exp_leftHandedWeylRepresentation_mul_mul_conjTranspose,
    Lorentz.Vector.toHermitianMatrix_apply] at h
  have h' := congrArg Lorentz.Vector.val (Lorentz.Vector.sum_pauliSelfAdjoint'_injective h)
  rw [Lorentz.Vector.smul_eq_mulVec] at h'
  exact h'.symm

/-- A Lorentz generator `X` that annihilates a four-vector `p` exponentiates on spinors into the
little group of `p` in `SL(2, ℂ)`. The Lorentz image of `exp(ρ(X))`, with `ρ(X)` the matrix
`leftHandedWeylRepresentation X`, is `exp X`, which leaves `p` unchanged. -/
lemma exp_leftHandedWeylRepresentation_mem_comap_stabilizer_of_mulVec_eq_zero (X : lorentzAlgebra)
    {p : Lorentz.Vector 3} (h : X.1 *ᵥ p.val = 0) :
    Matrix.SpecialLinearGroup.mk (NormedSpace.exp (leftHandedWeylRepresentation X))
      (det_exp_leftHandedWeylRepresentation X) ∈
      (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
        Lorentz.SL2C.toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    Lorentz.SL2C.coe_toRestrictedLorentzGroup, toLorentzGroup_exp_leftHandedWeylRepresentation]
  exact exp_mem_stabilizer_of_mulVec_eq_zero X h

/-- The components of the Pauli–Lubanski vector exponentiate on spinors into the little group.
Let `W^μ` be the component
`pauliLubanski p μ` of the Pauli–Lubanski vector at a four-momentum `p`, and `t` a real parameter.
The spin transformation `exp(ρ(t W^μ))`, with `ρ` the representation
`leftHandedWeylRepresentation`, lies in the little group of `p` in `SL(2, ℂ)`. -/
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

/-- On left-handed Weyl spinors, the time component of the Pauli–Lubanski vector of a massless
particle of energy `E` moving along the z axis is `E / c` times `!![-(I / 2), 0; 0, I / 2]`.
Here `c` is the speed of light and `I` is the imaginary unit. It is `E / c` times the matrix of
the rotation generator about the direction of motion. -/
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

/-- On left-handed Weyl spinors, the z component of the Pauli–Lubanski vector of a massless
particle of energy `E` moving along the z axis equals its time component. It is `E / c` times
`!![-(I / 2), 0; 0, I / 2]`, with `c` the speed of light and `I` the imaginary unit. -/
lemma leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two :
    leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) (Sum.inr 2)) =
      (E / c.val) • !![-(I / 2), 0; 0, I / 2] := by
  rw [pauliLubanski_masslessMomentum_inr_two, ← pauliLubanski_masslessMomentum_inl 0,
    leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl]

/-- On left-handed Weyl spinors, the x component of the Pauli–Lubanski vector of a massless
particle of energy `E` moving along the z axis is `E / c` times `!![0, 0; -I, 0]`. Here `c` is the
speed of light and `I` is the imaginary unit. This matrix sends spin up to spin down and spin
down to zero. -/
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

/-- On left-handed Weyl spinors, the y component of the Pauli–Lubanski vector of a massless
particle of energy `E` moving along the z axis is `E / c` times `!![0, 0; 1, 0]`, with `c` the
speed of light. This matrix sends spin up to spin down and spin down to zero. -/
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

/-- The spin-down spinor `basis 1` has helicity `-1 / 2`. Take a massless particle of energy `E`
moving along the z axis, with four-momentum `p = masslessMomentum c E 2`, where `c` is the speed of
light. Write `ρ(W^μ)` for the matrix of the component `μ` of its Pauli–Lubanski vector, and `I`
for the imaginary unit. On the spin-down spinor, the matrix `I ρ(W^μ)` acts as `-(1 / 2) p^μ`,
for every `μ`. The factor `I` is the physicists' convention. It makes the rotation generators
Hermitian. -/
lemma I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_one
    (μ : Fin 1 ⊕ Fin 3) :
    (I • leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) *ᵥ
      (Fermion.LeftHandedWeyl.basis 1).val =
      (-(1 / 2) * Lorentz.Vector.masslessMomentum c E 2 μ) •
        (Fermion.LeftHandedWeyl.basis 1).val := by
  rw [Fermion.LeftHandedWeyl.basis_val]
  ext a
  match μ with
  | Sum.inl μ =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl]
    fin_cases a
    all_goals simp [mulVec, dotProduct]
    linear_combination (E / c.val / 2 : ℂ) * I_sq
  | Sum.inr 0 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp [mulVec, dotProduct]
  | Sum.inr 1 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_one,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a <;> simp [mulVec, dotProduct]
  | Sum.inr 2 =>
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_two,
      Lorentz.Vector.masslessMomentum_apply_inr]
    fin_cases a
    all_goals simp [mulVec, dotProduct]
    linear_combination (E / c.val / 2 : ℂ) * I_sq

/-- A massless left-handed spinor has the single helicity `-1 / 2`. Take a massless particle of
nonzero energy `E` moving along the z axis, with four-momentum `p = masslessMomentum c E 2`, where
`c` is the speed of light. Write `ρ(W^μ)` for the matrix of the component `μ` of its
Pauli–Lubanski vector, and `I` for the imaginary unit. Let `ψ` be a nonzero left-handed spinor and
`h` a real number. Then `I ρ(W^μ) ψ = h p^μ ψ` for every `μ` exactly when `h = -1 / 2` and `ψ` is
a multiple of the spin-down spinor `basis 1`. -/
lemma forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_eq_smul_iff
    (hE : E ≠ 0) {ψ : Fermion.LeftHandedWeyl} (hψ : ψ ≠ 0) (h : ℝ) :
    (∀ μ, (I • leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.Vector.masslessMomentum c E 2) μ)) *ᵥ ψ.val =
      (h * Lorentz.Vector.masslessMomentum c E 2 μ) • ψ.val) ↔
      h = -(1 / 2) ∧ ψ ∈ Submodule.span ℂ {Fermion.LeftHandedWeyl.basis 1} := by
  have hEc : (E / c.val : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr hE) (ofReal_ne_zero.mpr c.val_pos.ne')
  constructor
  · intro H
    have h0 : ψ.val 0 = 0 := by
      have h' := congrFun (H (Sum.inr 0)) 1
      rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inr_zero,
        Lorentz.Vector.masslessMomentum_apply_inr] at h'
      simp [mulVec, dotProduct] at h'
      tauto
    have h1 : ψ.val 1 ≠ 0 := fun h1 =>
      hψ (Fermion.LeftHandedWeyl.eq_zero_of_val_zero_eq_zero_of_val_one_eq_zero h0 h1)
    have h' := congrFun (H (Sum.inl 0)) 1
    rw [leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_inl,
      Lorentz.Vector.masslessMomentum_apply_inl] at h'
    simp [mulVec, dotProduct] at h'
    refine ⟨?_, Fermion.LeftHandedWeyl.mem_span_basis_one_iff.mpr h0⟩
    have h3 : ((h : ℂ) + 1 / 2) * (E / c.val) = 0 := by
      linear_combination -h'.resolve_right h1 + (E / c.val / 2 : ℂ) * I_sq
    have h4 : (h : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by
      push_cast
      linear_combination (mul_eq_zero.mp h3).resolve_right hEc
    exact_mod_cast h4
  · rintro ⟨rfl, hmem⟩ μ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Fermion.LeftHandedWeyl.val_smul, mulVec_smul,
      I_smul_leftHandedWeylRepresentation_pauliLubanski_masslessMomentum_mulVec_basis_one,
      smul_comm]

/-!

## G. Lorentz covariance

-/

/-- The representation on left-handed Weyl spinors is Lorentz covariant. Let `A` be an
`SL(2, ℂ)` matrix and `Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Let `X` be
an element of the Lorentz algebra, and write `ρ(X)` for its matrix
`leftHandedWeylRepresentation X`. The matrix of the conjugated generator `Λ X Λ⁻¹`, the adjoint
action `adjointAction Λ X`, is `A ρ(X) A⁻¹`. So the spin lift `A` conjugates the spinor matrix of
a generator as `Λ` conjugates the generator. -/
lemma leftHandedWeylRepresentation_adjointAction (A : SL(2, ℂ)) (X : lorentzAlgebra) :
    leftHandedWeylRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) X) =
      A.1 * leftHandedWeylRepresentation X * (A⁻¹).1 := by
  have hA : (A⁻¹).1 * A.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  have hA' : A.1ᴴ * (A⁻¹).1ᴴ = 1 := by
    rw [← conjTranspose_mul, hA, conjTranspose_one]
  have hV (u : Lorentz.Vector 3) : Lorentz.Vector.toHermitianMatrix
      (Lorentz.SL2C.toLorentzGroup A • u) =
      A.1 * Lorentz.Vector.toHermitianMatrix u * A.1ᴴ := by
    rw [Lorentz.Vector.toHermitianMatrix_apply, Lorentz.Vector.toHermitianMatrix_apply,
      Lorentz.SL2C.mul_sum_pauliSelfAdjoint'_mul_conjTranspose]
  refine (eq_leftHandedWeylRepresentation_of_trace_eq_zero _ ?_ fun v => ?_).symm
  · rw [trace_mul_cycle, hA, one_mul, trace_leftHandedWeylRepresentation]
  · obtain ⟨w, rfl⟩ : ∃ w, v = Lorentz.SL2C.toLorentzGroup A • w :=
      ⟨(Lorentz.SL2C.toLorentzGroup A)⁻¹ • v, (smul_inv_smul _ v).symm⟩
    rw [adjointAction_mulVec, hV, hV,
      toHermitianMatrix_mulVec_eq_leftHandedWeylRepresentation_mul_add_mul_conjTranspose,
      conjTranspose_mul, conjTranspose_mul]
    simp only [mul_assoc, mul_add, add_mul]
    rw [← mul_assoc (A⁻¹).1 A.1, hA, one_mul, ← mul_assoc A.1ᴴ (A⁻¹).1ᴴ, hA', one_mul]

/-- On left-handed Weyl spinors, the Pauli–Lubanski vector transforms as a four-vector, with its
components conjugated by the spin lift. Let `A` be an `SL(2, ℂ)` matrix and `Λ` its Lorentz
transformation `Lorentz.SL2C.toLorentzGroup A`. Write `ρ(W^ν(p))` for the matrix of the component
`pauliLubanski p ν` at a four-momentum `p`. Then `ρ(W^μ(Λ • p))` is the sum over `ν` of the matrix
entry `Λ.1 μ ν` times `A ρ(W^ν(p)) A⁻¹`. This carries results at one four-momentum, for example
along the z axis, to its whole orbit. -/
lemma leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    leftHandedWeylRepresentation (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ) =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν •
        (A.1 * leftHandedWeylRepresentation (pauliLubanski p ν) * (A⁻¹).1) := by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper _ (Lorentz.SL2C.toLorentzGroup_det_one A),
    map_sum]
  simp only [map_smul, leftHandedWeylRepresentation_adjointAction]

/-- Helicity is Lorentz invariant on left-handed Weyl spinors. Let `A` be an `SL(2, ℂ)` matrix and
`Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Let `p` be a four-momentum, `ψ` a
left-handed spinor and `h` a real number. Write `ρ(W^μ(p))` for the matrix of the component
`pauliLubanski p μ` of the Pauli–Lubanski vector at `p`, and `I` for the imaginary unit. Write
`ψ'` for the transformed spinor `Fermion.LeftHandedWeyl.rep A ψ`. Then
`I ρ(W^μ(Λ • p)) ψ' = h (Λ • p)^μ ψ'` for every `μ` exactly when `I ρ(W^μ(p)) ψ = h p^μ ψ` for
every `μ`. So a spinor of helicity `h` at `p` is carried to a spinor of the same helicity at
`Λ • p`. -/
lemma forall_I_smul_leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul_mulVec_eq_iff
    (A : SL(2, ℂ)) (p : Lorentz.Vector 3) (ψ : Fermion.LeftHandedWeyl) (h : ℝ) :
    (∀ μ, (I • leftHandedWeylRepresentation
      (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ)) *ᵥ
      (Fermion.LeftHandedWeyl.rep A ψ).val =
      (h * (Lorentz.SL2C.toLorentzGroup A • p) μ) • (Fermion.LeftHandedWeyl.rep A ψ).val) ↔
      ∀ μ, (I • leftHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val =
        (h * p μ) • ψ.val := by
  suffices H : ∀ (A : SL(2, ℂ)) (p : Lorentz.Vector 3) (ψ : Fermion.LeftHandedWeyl),
      (∀ μ, (I • leftHandedWeylRepresentation (pauliLubanski p μ)) *ᵥ ψ.val =
        (h * p μ) • ψ.val) →
      ∀ μ, (I • leftHandedWeylRepresentation
        (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ)) *ᵥ
        (Fermion.LeftHandedWeyl.rep A ψ).val =
        (h * (Lorentz.SL2C.toLorentzGroup A • p) μ) • (Fermion.LeftHandedWeyl.rep A ψ).val by
    refine ⟨fun H' => ?_, H A p ψ⟩
    have h' := H A⁻¹ _ _ H'
    rwa [map_inv, inv_smul_smul, Representation.inv_self_apply] at h'
  intro A p ψ H μ
  have hA : (A⁻¹).1 * A.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  simp only [Fermion.LeftHandedWeyl.rep_apply]
  rw [leftHandedWeylRepresentation_pauliLubanski_toLorentzGroup_smul, Finset.smul_sum, sum_mulVec,
    Lorentz.Vector.smul_eq_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_comm I, smul_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_mulVec ψ.val, hA,
    one_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← smul_mulVec I, H, mulVec_smul, smul_smul]
  congr 1
  ring

end lorentzAlgebra
