/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
public import PhyslibFrontier.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.LorentzAlgebra.DualRightHandedWeylRepresentation
/-!

# The Lorentz algebra on Dirac spinors

## i. Overview

A Dirac spinor, Physlib's `Fermion.Dirac`, is a pair of a left-handed Weyl spinor and a dual
right-handed Weyl spinor. An `SL(2, ℂ)` matrix `A` acts on it by `Fermion.Dirac.rep A`, which is
block diagonal in the chiral basis, with blocks `A` and `(A⁻¹)ᴴ` (`Fermion.Dirac.rep_toMatrix`).
Here we give the infinitesimal version: the representation `diracRepresentation` of the Lorentz
algebra on Dirac spinors. Its value on an element `X` of the Lorentz algebra is a linear map of
Dirac spinors. In the chiral basis it is block diagonal. The first block is the left-handed matrix
`leftHandedWeylRepresentation X`. The second is the dual right-handed matrix
`dualRightHandedWeylRepresentation X`.

The Lorentz generators on Dirac spinors are usually written with the gamma matrices. Write `γ^μ`
for the upper-index gamma matrix `Fermion.Dirac.gamma μ`. Write `J_j` for the rotation generator
`rotation j` and `K_j` for the boost generator `boost j`. Physlib's generators are real, with no
factor of the imaginary unit. In this convention the boost generator `K_j` acts by
`(1 / 2) γ⁰ γ^j`. The rotation generator `J_j` acts by `(1 / 2) γ^k γ^l`, where `j, k, l` are the
three axes in cyclic order. Distinct gamma matrices anticommute, so the represented generators
are a quarter of the commutators `[γ⁰, γ^j]` and `[γ^k, γ^l]`. The Hermitian spin operators are
the imaginary unit times the represented rotation generators.

For a general element `X` of the Lorentz algebra this gives the formula
`ρ(X) = (1 / 4) X_{μν} γ^μ γ^ν = (1 / 8) X_{μν} [γ^μ, γ^ν]`, summed over `μ` and `ν`. Here `ρ(X)`
is the linear map `diracRepresentation X`. The entry `X_{μν}` is `minkowskiMatrix μ μ * X.1 μ ν`,
the entry of `X` with its first index lowered. It is antisymmetric in `μ` and `ν`, so only the
commutator part of `γ^μ γ^ν` survives. Peskin and Schroeder write `ρ(X)` as
`-(I / 2) ω_{μν} S^{μν}` with `S^{μν} = (I / 4) [γ^μ, γ^ν]` and `I` the imaginary unit. In
Physlib's real convention, `X_{μν}` plays the part of their `ω_{μν}`. Steane also uses real
generators, a quarter of the commutators of his gamma matrices, for a metric of the opposite sign.

The gamma matrices are Lorentz covariant, `S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ`
(`Fermion.Dirac.rep_mul_gamma`). Its infinitesimal version is the commutator
`[ρ(X), γ^ν] = -X^ν_μ γ^μ`. Here `ρ(X)` is the linear map `diracRepresentation X`. The entry
`X^ν_μ` is `X.1 ν μ`, from the four by four matrix of `X`. For the slash `v̸` of a four-vector
`v`, which is `gammaMatrix v`, it reads `[ρ(X), v̸] = (X v)̸`. The represented generators also
commute with the chirality matrix `γ⁵`, so Lorentz transformations do not mix the two
chiralities.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, is block diagonal too, with the
left-handed and dual right-handed squares as blocks. So it is `(3 / 4) ⟪p, p⟫ₘ` times the identity
at every four-momentum `p`. For a particle of mass `m` this is `(3 / 4) (m c)²`, with `c` the speed
of light, at rest and in every other frame: both chiral parts have spin one-half. For a massless
particle it vanishes.

Exponentiating gives the finite Lorentz transformations of Dirac spinors. Physlib has no topology
on `Fermion.Dirac`, so we exponentiate the matrix of `diracRepresentation X` in the chiral basis.
Each chiral block exponentiates on its own. Write `A` for the `SL(2, ℂ)` matrix
`exp(leftHandedWeylRepresentation X)`. The dual right-handed block gives `(A⁻¹)ᴴ`. So the
exponential is the matrix of Physlib's `Fermion.Dirac.rep A`. The Lorentz image of `A` is
`exp X`. For the generators the exponential is the action of the spin rotations
`Lorentz.SL2C.rotationAxis` and of Physlib's lifted boosts `Lorentz.SL2C.boostAxis`. The rotation
by `2 π` about any axis is `-1`. So a Dirac spinor changes sign under a full turn, as befits spin
one-half. The finite transformations
move the slash of a four-vector `v` to the slash of `exp X v`.

The representation is also covariant under finite Lorentz transformations. Let `A` be an
`SL(2, ℂ)` matrix and `Λ` its Lorentz transformation. Conjugating a generator `X` by `Λ` gives the
generator `Λ X Λ⁻¹`, the adjoint action `adjointAction Λ X`. Its linear map on Dirac spinors is
`S(A) ρ(X) S(A⁻¹)`, with `S(A)` the action `Fermion.Dirac.rep A`. Applied to the Pauli–Lubanski
vector, this carries its action at one four-momentum `p` to every four-momentum `Λ • p`.

## ii. Key results

- `lorentzAlgebra.diracRepresentation` : the representation of the Lorentz algebra on Dirac
  spinors.
- `lorentzAlgebra.diracRepresentation_toMatrix` and `lorentzAlgebra.diracRepresentation_apply_mk` :
  it acts on the left-handed and the dual right-handed parts separately.
- `lorentzAlgebra.diracRepresentation_boost` and `lorentzAlgebra.diracRepresentation_rotation` :
  the boost and rotation generators as products of two gamma matrices.
- `lorentzAlgebra.diracRepresentation_eq_sum` and
  `lorentzAlgebra.diracRepresentation_eq_sum_mul_sub_mul` : every element `X` of the Lorentz
  algebra acts by `(1 / 4) X_{μν} γ^μ γ^ν = (1 / 8) X_{μν} (γ^μ γ^ν - γ^ν γ^μ)`.
- `lorentzAlgebra.diracRepresentation_mul_gammaMatrix_sub_gammaMatrix_mul` and
  `lorentzAlgebra.diracRepresentation_mul_gamma_sub_gamma_mul` : the infinitesimal Lorentz
  covariance of the gamma matrices.
- `lorentzAlgebra.diracRepresentation_mul_gamma5_eq_gamma5_mul` : the generators commute with
  `γ⁵`.
- `lorentzAlgebra.pauliLubanskiSquare_diracRepresentation` : the square of the Pauli–Lubanski
  vector is `(3 / 4) ⟪p, p⟫ₘ` times the identity at every four-momentum `p`.
- `lorentzAlgebra.pauliLubanskiSquare_diracRepresentation_of_mem_massShell` and
  `lorentzAlgebra.pauliLubanskiSquare_diracRepresentation_restMomentum` : it gives spin one-half
  on a positive-energy mass shell, in particular at rest.
- `lorentzAlgebra.pauliLubanskiSquare_diracRepresentation_eq_zero` and
  `lorentzAlgebra.pauliLubanskiSquare_diracRepresentation_masslessMomentum` : for a massless
  particle it vanishes.
- `lorentzAlgebra.exp_toMatrix_diracRepresentation` : the exponential of the matrix of
  `diracRepresentation X` is the matrix of Physlib's action of the `SL(2, ℂ)` matrix
  `exp(leftHandedWeylRepresentation X)`.
- `lorentzAlgebra.exp_toMatrix_diracRepresentation_smul_rotation` and
  `lorentzAlgebra.exp_toMatrix_diracRepresentation_smul_boost` : finite rotations and boosts of
  Dirac spinors.
- `lorentzAlgebra.exp_toMatrix_diracRepresentation_two_pi_smul_rotation` : the rotation by `2 π`
  is `-1`.
- `lorentzAlgebra.exp_toMatrix_diracRepresentation_mul_toMatrix_gammaMatrix` : the finite Lorentz
  covariance of the gamma matrices.
- `lorentzAlgebra.diracRepresentation_adjointAction` : the finite Lorentz covariance of the
  representation, `S(A) ρ(X) S(A⁻¹)` for the conjugated generator.
- `lorentzAlgebra.diracRepresentation_pauliLubanski_toLorentzGroup_smul` : the Pauli–Lubanski
  vector on Dirac spinors at a transformed four-momentum.

## iii. Table of contents

- A. The representation
- B. The boost and rotation generators
- C. Lorentz covariance of the gamma matrices
- D. The square of the Pauli–Lubanski vector
- E. Finite Lorentz transformations
- F. Lorentz covariance

## iv. References

* Wikipedia contributors, Bispinor, section Gamma matrices (the Lorentz generators on Dirac
  spinors as commutators of gamma matrices, `σ^{μν} = -(I / 4) [γ^μ, γ^ν]`, and their commutator
  with a gamma matrix, equation (C2), there with a factor of the imaginary unit).
  <https://en.wikipedia.org/wiki/Bispinor#Gamma_matrices>. [ref: wikipedia_bispinor]
* Wikipedia contributors, Bispinor, section Choosing Dirac matrices (in the chiral basis the
  generators are block diagonal, with the two Weyl blocks).
  <https://en.wikipedia.org/wiki/Bispinor#Choosing_Dirac_matrices>. [ref: wikipedia_bispinor]
* Peskin & Schroeder, An Introduction to Quantum Field Theory, section 3.2 (the Dirac
  representation `-(I / 2) ω_{μν} S^{μν}` with `S^{μν} = (I / 4) [γ^μ, γ^ν]`, the commutator of
  `S^{μν}` with a gamma matrix, and the finite Lorentz covariance of the gamma matrices).
  [ref: peskin_schroeder_qft]
* Steane, An introduction to spinors, section VII.A (the real generators `(1 / 4) [γ^μ, γ^ν]` and
  their commutators with a gamma matrix, there for a metric of the opposite sign).
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S7.SS1>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section II (the spin rotation by a full turn is `-1`).
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S2>. [ref: steane2013_spinors]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 5.4 (the Dirac representation of the
  Lorentz algebra, equations (5.4.6) and (5.4.7)). [ref: weinberg1995_qft1]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Wikipedia contributors, Matrix exponential, section Using the Jordan canonical form (the
  exponential of a block diagonal matrix has the exponentials of the blocks on its diagonal).
  <https://en.wikipedia.org/wiki/Matrix_exponential#Using_the_Jordan_canonical_form>.
  [ref: wikipedia_matrix_exponential]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex PauliMatrix Fermion Fermion.Dirac MatrixGroups

namespace lorentzAlgebra

/-!

## A. The representation

-/

/-- The representation of the Lorentz algebra on Dirac spinors. In the chiral basis it is block
diagonal. It acts on the left-handed part by `leftHandedWeylRepresentation` and on the dual
right-handed part by `dualRightHandedWeylRepresentation`. It is the infinitesimal form of
Physlib's action `Fermion.Dirac.rep` of `SL(2, ℂ)`, whose chiral blocks are `A` and `(A⁻¹)ᴴ`. -/
noncomputable def diracRepresentation : lorentzAlgebra →ₗ⁅ℝ⁆ Module.End ℂ Dirac where
  toFun X := Matrix.toLin chiralBasis chiralBasis
    ((fromBlocks (leftHandedWeylRepresentation X) 0 0
      (dualRightHandedWeylRepresentation X)).submatrix
      (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm)
  map_add' X Y := by
    refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
    refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
      (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
    rintro (a | a) (b | b) <;> simp
  map_smul' r X := by
    refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
    rw [RingHom.id_apply,
      LinearMapClass.map_smul_of_tower (LinearMap.toMatrix chiralBasis chiralBasis)]
    refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
      (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
    rintro (a | a) (b | b) <;> simp
  map_lie' {X Y} := by
    refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
    rw [Ring.lie_def, map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
    refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
      (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
    rintro (a | a) (b | b) <;> simp [Ring.lie_def, submatrix_mul_equiv, fromBlocks_multiply]

/-- In the chiral basis, an element of the Lorentz algebra acts on Dirac spinors by the block
diagonal matrix with blocks `leftHandedWeylRepresentation X` and
`dualRightHandedWeylRepresentation X`, for the element `X`. This is the infinitesimal version of
Physlib's `Fermion.Dirac.rep_toMatrix`. -/
lemma diracRepresentation_toMatrix (X : lorentzAlgebra) :
    LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation X) =
      (fromBlocks (leftHandedWeylRepresentation X) 0 0
        (dualRightHandedWeylRepresentation X)).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm :=
  LinearMap.toMatrix_toLin _ _ _

/-- An element `X` of the Lorentz algebra acts on a Dirac spinor with left-handed part `ψ` and
dual right-handed part `χ` separately on the two parts. The components of `ψ` are multiplied by
`leftHandedWeylRepresentation X`, and those of `χ` by `dualRightHandedWeylRepresentation X`. -/
lemma diracRepresentation_apply_mk (X : lorentzAlgebra) (ψ : LeftHandedWeyl)
    (χ : DualRightHandedWeyl) :
    diracRepresentation X ⟨ψ, χ⟩ =
      ⟨⟨leftHandedWeylRepresentation X *ᵥ ψ.val⟩,
        ⟨dualRightHandedWeylRepresentation X *ᵥ χ.val⟩⟩ := by
  apply chiralBasis.repr.injective
  ext i
  rw [← LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis, diracRepresentation_toMatrix,
    chiralBasis_repr_mk, chiralBasis_repr_mk]
  have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, h0, h1, h2, h3]

/-!

## B. The boost and rotation generators

-/

/-- On Dirac spinors, the boost generator along the axis `i` is one half times the product of the
time gamma matrix `γ⁰` and the gamma matrix `γ^i` of that axis. In the chiral basis this product
is block diagonal, with blocks `-σ_i` and `σ_i`: the two chiral parts are boosted with opposite
signs. -/
lemma diracRepresentation_boost (i : Fin 3) :
    diracRepresentation (boost i) = (1 / 2 : ℂ) • (gamma (Sum.inl 0) * gamma (Sum.inr i)) := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  rw [diracRepresentation_toMatrix, map_smul, LinearMap.toMatrix_mul,
    gamma_toMatrix_eq_fromBlocks, gamma_toMatrix_eq_fromBlocks, submatrix_mul_equiv,
    fromBlocks_multiply, leftHandedWeylRepresentation_boost,
    dualRightHandedWeylRepresentation_boost]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;>
    simp [pauliMatrix_inl_zero_eq_one, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]

/-- On Dirac spinors, the rotation generator about the axis `i` is one half times the product of
the gamma matrices of the next two axes, in the cyclic order `x, y, z`. In the chiral basis this
product has the block `-I σ_i` twice, with `I` the imaginary unit: both chiral parts rotate in the
same way, with spin one-half. -/
lemma diracRepresentation_rotation (i : Fin 3) :
    diracRepresentation (rotation i) =
      (1 / 2 : ℂ) • (gamma (Sum.inr (i + 1)) * gamma (Sum.inr (i + 2))) := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  rw [diracRepresentation_toMatrix, map_smul, LinearMap.toMatrix_mul,
    gamma_toMatrix_eq_fromBlocks, gamma_toMatrix_eq_fromBlocks, submatrix_mul_equiv,
    fromBlocks_multiply, leftHandedWeylRepresentation_rotation,
    dualRightHandedWeylRepresentation_rotation]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;>
    simp [minkowskiMatrix.inr_i_inr_i, pauliMatrix_inr_add_one_mul_inr_add_two] <;> ring

/-- On Dirac spinors, every element `X` of the Lorentz algebra acts by the contraction
`(1 / 4) X_{μν} γ^μ γ^ν`, summed over `μ` and `ν`. Here `X_{μν}` is the lowered entry
`minkowskiMatrix μ μ * X.1 μ ν`, and `γ^μ` is the gamma matrix `gamma μ`. Both sides are linear in
`X`, so it is enough to check the boost and rotation generators. There the formula gives
`diracRepresentation_boost` and `diracRepresentation_rotation`, since distinct gamma matrices
anticommute. -/
lemma diracRepresentation_eq_sum (X : lorentzAlgebra) :
    diracRepresentation X =
      (1 / 4 : ℝ) • ∑ μ, ∑ ν, (minkowskiMatrix μ μ * X.1 μ ν) • (gamma μ * gamma ν) := by
  rw [Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_comm (1 / 4 : ℝ)]
  refine eq_sum_sum_minkowskiMatrix_mul_smul_of_boost_of_rotation
    diracRepresentation.toLinearMap _ (fun i => ?_) (fun i => ?_) X
  · rw [LieHom.coe_toLinearMap, diracRepresentation_boost]
    simp [Fintype.sum_sum_type, boost_val_apply, -boost_val,
      minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]
    rw [gamma_mul_gamma_of_ne (μ := Sum.inr i) (ν := Sum.inl 0) (by simp)]
    module
  · rw [LieHom.coe_toLinearMap, diracRepresentation_rotation]
    fin_cases i <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, rotation_val_apply, -rotation_val,
      minkowskiMatrix.inr_i_inr_i]
    · rw [gamma_mul_gamma_of_ne (μ := Sum.inr 2) (ν := Sum.inr 1) (by simp)]
      module
    · rw [gamma_mul_gamma_of_ne (μ := Sum.inr 0) (ν := Sum.inr 2) (by simp)]
      module
    · rw [gamma_mul_gamma_of_ne (μ := Sum.inr 1) (ν := Sum.inr 0) (by simp)]
      module

/-- On Dirac spinors, every element `X` of the Lorentz algebra acts by the contraction
`(1 / 8) X_{μν} (γ^μ γ^ν - γ^ν γ^μ)` with the commutators of the gamma matrices, summed over `μ`
and `ν`. This is the Dirac representation of Peskin and Schroeder, section 3.2.
Here `X_{μν}` is the lowered entry `minkowskiMatrix μ μ * X.1 μ ν`, and `γ^μ` is the gamma matrix
`gamma μ`. The lowered entries are antisymmetric, so their contraction with the anticommutators
`γ^μ γ^ν + γ^ν γ^μ` vanishes. So this is the same as `diracRepresentation_eq_sum`. -/
lemma diracRepresentation_eq_sum_mul_sub_mul (X : lorentzAlgebra) :
    diracRepresentation X = (1 / 8 : ℝ) • ∑ μ, ∑ ν,
      (minkowskiMatrix μ μ * X.1 μ ν) • (gamma μ * gamma ν - gamma ν * gamma μ) := by
  have h := sum_sum_minkowskiMatrix_mul_smul_eq_zero X
    (fun μ ν => gamma μ * gamma ν + gamma ν * gamma μ) fun μ ν => add_comm _ _
  simp only [smul_add, Finset.sum_add_distrib] at h
  simp only [smul_sub, Finset.sum_sub_distrib, diracRepresentation_eq_sum X]
  rw [eq_neg_of_add_eq_zero_right h]
  module

/-!

## C. Lorentz covariance of the gamma matrices

-/

/-- The infinitesimal Lorentz covariance of the slash `v̸` of a four-vector `v`, which is
`gammaMatrix v`. Write `ρ(X)` for the linear map `diracRepresentation X` of an element `X` of the
Lorentz algebra. Then `ρ(X) v̸ - v̸ ρ(X)` is the slash of the four-vector `X v`, the change of `v`
under the generator `X`. It is the derivative of `S(Λ) v̸ S(Λ)⁻¹ = (Λ v)̸`
(`Fermion.Dirac.rep_mul_gammaMatrix_mul_rep_inv`) along `X`. -/
lemma diracRepresentation_mul_gammaMatrix_sub_gammaMatrix_mul (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    diracRepresentation X * gammaMatrix v - gammaMatrix v * diracRepresentation X =
      gammaMatrix ⟨X.1 *ᵥ v.val⟩ := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  simp only [map_sub, LinearMap.toMatrix_mul, diracRepresentation_toMatrix, gammaMatrix_toMatrix,
    submatrix_mul_equiv, fromBlocks_multiply, sum_minkowskiMatrix_smul_pauliMatrix,
    ← Lorentz.Vector.toHermitianMatrix_apply]
  rw [← Lorentz.Vector.toHermitianMatrix_apply ⟨X.1 *ᵥ v.val⟩,
    ← leftHandedWeylRepresentation_mul_add_mul_conjTranspose,
    ← dualRightHandedWeylRepresentation_mul_add_mul_conjTranspose,
    conjTranspose_dualRightHandedWeylRepresentation,
    dualRightHandedWeylRepresentation_eq_neg_conjTranspose]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;> simp [sub_eq_add_neg]

/-- The infinitesimal Lorentz covariance of the upper-index gamma matrices `γ^ν`, which are
`gamma ν`. Write `ρ(X)` for the linear map `diracRepresentation X` of an element `X` of the Lorentz
algebra. Then `ρ(X) γ^ν - γ^ν ρ(X)` is minus the sum over `μ` of `X.1 ν μ` times `γ^μ`. This is
the commutator `[ρ(X), γ^ν] = -X^ν_μ γ^μ`, the derivative of
`S(Λ) γ^ν S(Λ)⁻¹ = (Λ⁻¹)^ν_μ γ^μ` (`Fermion.Dirac.rep_mul_gamma`) along `X`. Peskin and
Schroeder, section 3.2, give it for the generators `S^{μν}`. -/
lemma diracRepresentation_mul_gamma_sub_gamma_mul (X : lorentzAlgebra) (ν : Fin 1 ⊕ Fin 3) :
    diracRepresentation X * gamma ν - gamma ν * diracRepresentation X =
      -∑ μ, X.1 ν μ • gamma μ := by
  rw [gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    diracRepresentation_mul_gammaMatrix_sub_gammaMatrix_mul, gammaMatrix_eq_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  simp [Lorentz.Vector.basis_apply, mulVec, dotProduct]
  rcases ν with ν | ν <;> rcases μ with μ | μ
  · fin_cases ν; fin_cases μ
    simp [diag_comp]
  · fin_cases ν
    simp [minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, time_comps]
  · fin_cases μ
    simp [minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, time_comps]
  · simp [minkowskiMatrix.inr_i_inr_i, space_comps X ν μ]

/-- The Lorentz generators on Dirac spinors commute with the chirality matrix `γ⁵`, which is
`gamma5`. So Lorentz transformations keep left-handed spinors left-handed and right-handed spinors
right-handed. -/
lemma diracRepresentation_mul_gamma5_eq_gamma5_mul (X : lorentzAlgebra) :
    diracRepresentation X * gamma5 = gamma5 * diracRepresentation X := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, gamma5_toMatrix,
    diracRepresentation_toMatrix]
  have hl (a : Fin 2) :
      ![(-1 : ℂ), -1, 1, 1] (finSumFinEquiv (m := 2) (n := 2) (Sum.inl a)) = -1 := by
    fin_cases a <;> rfl
  have hr (a : Fin 2) :
      ![(-1 : ℂ), -1, 1, 1] (finSumFinEquiv (m := 2) (n := 2) (Sum.inr a)) = 1 := by
    fin_cases a <;> rfl
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;> simp [hl, hr]

/-!

## D. The square of the Pauli–Lubanski vector

-/

/-- On Dirac spinors, the square of the Pauli–Lubanski vector at a four-momentum `p` is block
diagonal in the chiral basis. Its blocks are the squares on left-handed and on dual right-handed
Weyl spinors. -/
lemma pauliLubanskiSquare_diracRepresentation_toMatrix (p : Lorentz.Vector 3) :
    LinearMap.toMatrix chiralBasis chiralBasis (pauliLubanskiSquare diracRepresentation p) =
      (fromBlocks (pauliLubanskiSquare leftHandedWeylRepresentation p) 0 0
        (pauliLubanskiSquare dualRightHandedWeylRepresentation p)).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by
  simp only [pauliLubanskiSquare, map_sum, ← Complex.coe_smul, map_smul, LinearMap.toMatrix_mul,
    diracRepresentation_toMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;> simp [Matrix.sum_apply]

variable {c : SpeedOfLight} {m E : ℝ}

open Lorentz.Vector in
/-- On Dirac spinors, the square of the Pauli–Lubanski vector at any four-momentum `p` is
`(3 / 4) ⟪p, p⟫ₘ` times the identity, as on each of the two Weyl parts. For a particle of mass `m`
this is `(3 / 4) (m c)²`, with `c` the speed of light: both chiral parts have spin one-half in
every frame. -/
lemma pauliLubanskiSquare_diracRepresentation (p : Lorentz.Vector 3) :
    pauliLubanskiSquare diracRepresentation p = ((3 / 4 : ℝ) * ⟪p, p⟫ₘ) • 1 := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  rw [pauliLubanskiSquare_diracRepresentation_toMatrix,
    pauliLubanskiSquare_leftHandedWeylRepresentation,
    pauliLubanskiSquare_dualRightHandedWeylRepresentation,
    LinearMapClass.map_smul_of_tower (LinearMap.toMatrix chiralBasis chiralBasis),
    LinearMap.toMatrix_one]
  refine (reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    (finSumFinEquiv (m := 2) (n := 2)).symm).injective (ext ?_)
  rintro (a | a) (b | b) <;> simp [Matrix.one_apply]

/-- On Dirac spinors, the square of the Pauli–Lubanski vector at every four-momentum `p` on the
positive-energy mass shell of mass `m` is `(3 / 4) (m c)²` times the identity, with `c` the speed
of light. So the whole orbit carries spin one-half. -/
lemma pauliLubanskiSquare_diracRepresentation_of_mem_massShell {p : Lorentz.Vector 3}
    (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare diracRepresentation p = ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_diracRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

open Lorentz.Vector in
/-- On Dirac spinors, the square of the Pauli–Lubanski vector vanishes at every four-momentum `p`
with `⟪p, p⟫ₘ = 0`, the four-momenta of massless particles. -/
lemma pauliLubanskiSquare_diracRepresentation_eq_zero
    {p : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) :
    pauliLubanskiSquare diracRepresentation p = 0 := by
  rw [pauliLubanskiSquare_diracRepresentation, hp, mul_zero, zero_smul]

/-- On Dirac spinors, the square of the Pauli–Lubanski vector of a particle at rest is
`(3 / 4) (m c)²` times the identity, with `m` the mass and `c` the speed of light. This is
`(m c)² s (s + 1)` for the spin `s = 1 / 2`. -/
lemma pauliLubanskiSquare_diracRepresentation_restMomentum :
    pauliLubanskiSquare diracRepresentation (Lorentz.Vector.restMomentum c m) =
      ((3 / 4 : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_diracRepresentation, Lorentz.Vector.minkowskiProduct_restMomentum_self]

/-- On Dirac spinors, the square of the Pauli–Lubanski vector of a massless particle of energy `E`
moving along the `z` axis vanishes, as for every massless four-momentum. -/
lemma pauliLubanskiSquare_diracRepresentation_masslessMomentum :
    pauliLubanskiSquare diracRepresentation (Lorentz.Vector.masslessMomentum c E 2) = 0 :=
  pauliLubanskiSquare_diracRepresentation_eq_zero
    (Lorentz.Vector.minkowskiProduct_masslessMomentum_self 2)

/-!

## E. Finite Lorentz transformations

-/

/-- The finite transformation of Dirac spinors generated by an element `X` of the Lorentz algebra
is Physlib's action `Fermion.Dirac.rep A`. Here `A` is the `SL(2, ℂ)` matrix
`exp(leftHandedWeylRepresentation X)`. The statement is in the chiral basis. The exponential of
the matrix of `diracRepresentation X` is the matrix of `rep A`. Each chiral block exponentiates
on its own. The dual right-handed block gives `(A⁻¹)ᴴ`
(`exp_dualRightHandedWeylRepresentation`). -/
lemma exp_toMatrix_diracRepresentation (X : lorentzAlgebra) :
    NormedSpace.exp (LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation X)) =
      LinearMap.toMatrix chiralBasis chiralBasis (rep (SpecialLinearGroup.mk
        (NormedSpace.exp (leftHandedWeylRepresentation X))
        (det_exp_leftHandedWeylRepresentation X))) := by
  rw [diracRepresentation_toMatrix, rep_toMatrix, Matrix.exp_reindex,
    Matrix.exp_fromBlocks_zero_zero, exp_dualRightHandedWeylRepresentation,
    SpecialLinearGroup.coe_mk, reindex_apply]

/-- On Dirac spinors, the rotation by the angle `θ` about the axis `i` is the action of the spin
rotation `rotationAxis i θ`. In the chiral basis, the exponential of the matrix of
`diracRepresentation (θ • rotation i)` is the matrix of `rep (rotationAxis i θ)`. Both chiral
parts rotate by the same `SU(2)` matrix. -/
lemma exp_toMatrix_diracRepresentation_smul_rotation (i : Fin 3) (θ : ℝ) :
    NormedSpace.exp
      (LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation (θ • rotation i))) =
      LinearMap.toMatrix chiralBasis chiralBasis (rep (Lorentz.SL2C.rotationAxis i θ)) := by
  rw [exp_toMatrix_diracRepresentation, mk_exp_leftHandedWeylRepresentation_smul_rotation]

/-- On Dirac spinors, the boost of rapidity `η` along the axis `i` is the action of Physlib's
lifted boost `boostAxis i t` with `t = exp(-η / 2)`. In the chiral basis, the exponential of the
matrix of `diracRepresentation (η • boost i)` is the matrix of `rep (boostAxis i t)`. The
left-handed part is boosted by `boostAxis i t` and the dual right-handed part by its inverse
conjugate transpose, `boostAxis i (exp(η / 2))`. -/
lemma exp_toMatrix_diracRepresentation_smul_boost (i : Fin 3) (η : ℝ) :
    NormedSpace.exp
      (LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation (η • boost i))) =
      LinearMap.toMatrix chiralBasis chiralBasis
        (rep (Lorentz.SL2C.boostAxis i (Real.exp (-η / 2)) (Real.exp_pos _).ne')) := by
  rw [exp_toMatrix_diracRepresentation, mk_exp_leftHandedWeylRepresentation_smul_boost]

/-- A Dirac spinor changes sign under the rotation by `2 π` about any axis `i`. In the chiral
basis, the exponential of the matrix of `diracRepresentation ((2 π) • rotation i)` is `-1`. This
is the sign of spin one-half. The spin rotation `rotationAxis i (2 π)` is `-1` in `SL(2, ℂ)`, as in
Steane, section II. -/
lemma exp_toMatrix_diracRepresentation_two_pi_smul_rotation (i : Fin 3) :
    NormedSpace.exp (LinearMap.toMatrix chiralBasis chiralBasis
      (diracRepresentation ((2 * Real.pi) • rotation i))) = -1 := by
  rw [exp_toMatrix_diracRepresentation_smul_rotation, Lorentz.SL2C.rotationAxis_two_pi,
    rep_neg_one, map_neg, LinearMap.toMatrix_one]

/-- The finite Lorentz covariance of the slash `v̸` of a four-vector `v`, which is
`gammaMatrix v`. Let `X` be an element of the Lorentz algebra. Write `S` for the exponential of
the matrix of `diracRepresentation X` in the chiral basis. Then `S` times the matrix of `v̸` is the
matrix of the slash of `exp X v`, times `S`. This is `S(Λ) v̸ = (Λ v)̸ S(Λ)`, with
`Λ = exp X` and `S(Λ)` the matrix `S`. Peskin and Schroeder, section 3.2, give the same covariance
for the gamma matrices themselves. It is the finite form of
`diracRepresentation_mul_gammaMatrix_sub_gammaMatrix_mul`. -/
lemma exp_toMatrix_diracRepresentation_mul_toMatrix_gammaMatrix (X : lorentzAlgebra)
    (v : Lorentz.Vector 3) :
    NormedSpace.exp (LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation X)) *
      LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix v) =
      LinearMap.toMatrix chiralBasis chiralBasis
        (gammaMatrix ⟨NormedSpace.exp X.1 *ᵥ v.val⟩) *
      NormedSpace.exp (LinearMap.toMatrix chiralBasis chiralBasis (diracRepresentation X)) := by
  rw [exp_toMatrix_diracRepresentation, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    rep_mul_gammaMatrix, toLorentzGroup_exp_leftHandedWeylRepresentation,
    Lorentz.Vector.smul_eq_mulVec]

/-!

## F. Lorentz covariance

-/

/-- The representation on Dirac spinors is Lorentz covariant. Let `A` be an `SL(2, ℂ)` matrix and
`Λ` its Lorentz transformation `Lorentz.SL2C.toLorentzGroup A`. Let `X` be an element of the
Lorentz algebra, and write `ρ(X)` for the linear map `diracRepresentation X`. Write `S(A)` for
Physlib's action `Fermion.Dirac.rep A`. The linear map of the conjugated generator `Λ X Λ⁻¹`, the
adjoint action `adjointAction Λ X`, is `S(A) ρ(X) S(A⁻¹)`. In the chiral basis this holds block
by block, by the covariance of the two Weyl representations. -/
lemma diracRepresentation_adjointAction (A : SL(2, ℂ)) (X : lorentzAlgebra) :
    diracRepresentation (adjointAction (Lorentz.SL2C.toLorentzGroup A) X) =
      rep A * diracRepresentation X * rep A⁻¹ := by
  refine (LinearMap.toMatrix chiralBasis chiralBasis).injective ?_
  simp only [LinearMap.toMatrix_mul, diracRepresentation_toMatrix, rep_toMatrix,
    submatrix_mul_equiv, fromBlocks_multiply, leftHandedWeylRepresentation_adjointAction,
    dualRightHandedWeylRepresentation_adjointAction, Lorentz.SL2C.inverse_coe, inv_inv,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- On Dirac spinors, the Pauli–Lubanski vector transforms as a four-vector, with its components
conjugated by the spin lift. Let `A` be an `SL(2, ℂ)` matrix and `Λ` its Lorentz transformation
`Lorentz.SL2C.toLorentzGroup A`. Write `ρ(W^ν(p))` for the linear map of the component
`pauliLubanski p ν` at a four-momentum `p`, and `S(A)` for `Fermion.Dirac.rep A`. Then
`ρ(W^μ(Λ • p))` is the sum over `ν` of the matrix entry `Λ.1 μ ν` times
`S(A) ρ(W^ν(p)) S(A⁻¹)`. -/
lemma diracRepresentation_pauliLubanski_toLorentzGroup_smul (A : SL(2, ℂ))
    (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    diracRepresentation (pauliLubanski (Lorentz.SL2C.toLorentzGroup A • p) μ) =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν •
        (rep A * diracRepresentation (pauliLubanski p ν) * rep A⁻¹) := by
  rw [pauliLubanski_lorentzGroup_smul_of_isProper _ (Lorentz.SL2C.toLorentzGroup_det_one A),
    map_sum]
  simp only [map_smul, diracRepresentation_adjointAction]

end lorentzAlgebra
