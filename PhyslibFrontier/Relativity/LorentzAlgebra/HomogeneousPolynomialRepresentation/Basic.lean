/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.OneEquiv
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.SpinStateBasis
/-!

# The Lorentz algebra on spin `n / 2` states

## i. Overview

The spin `n / 2` representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` of
`SL(2, ℂ)` acts on the homogeneous polynomials of degree `n` in two variables `X 0` and `X 1`.
These are the totally symmetric spinors with `n` left-handed indices. A matrix acts by a linear
substitution of the variables. Here we give the infinitesimal version. It is a representation
`homogeneousPolynomialRepresentation n` of the Lorentz algebra on the same polynomials.

An element `Y` of the Lorentz algebra acts on left-handed Weyl spinors by the two by two matrix
`leftHandedWeylRepresentation Y`. On polynomials it acts by the first-order differential operator
that changes each variable `X i` by `∑ k, (leftHandedWeylRepresentation Y) k i • X k`. By the
product rule this is
`f ↦ ∑ i, ∑ k, (leftHandedWeylRepresentation Y) k i • (X k * pderiv i f)`,
with `pderiv i` the partial derivative in `X i`. The operator keeps the degree of a homogeneous
polynomial. It is the derivative of the substitution by `exp(t leftHandedWeylRepresentation Y)` at
`t = 0`. We do not prove this derivative here. Instead we check that the operator is a
representation of the Lorentz algebra, that it gives back the left-handed Weyl spinors for
`n = 1`, and that it has the spin states of the group representation.

The polynomials of degree zero are the constants. The Lorentz algebra annihilates them, so they
have spin zero. The monomial `X 0 ^ (n - k) * X 1 ^ k` is a state of spin component `n / 2 - k`
along the z axis. The rotation generator about the z axis multiplies it by `-I (n / 2 - k)`, with
`I` the imaginary unit. The Hermitian spin operator is `I` times this generator, so its eigenvalue
is `n / 2 - k`. This agrees with the phases of the lifted rotations about the z axis in the group
representation.

The group representation is unitary in the orthonormal basis of spin states
`Lorentz.SL2C.spinStateBasis n`. Its basis vector with index `k` is the monomial
`X 0 ^ (n - k) * X 1 ^ k` divided by `√((n - k)! * k!)`. We give the matrix of every element of
the Lorentz algebra in this basis, in terms of its left-handed Weyl matrix. It only connects
states whose spin components along the z axis are equal or differ by one. The matrices of the
rotation generators give the spin matrices of a particle of spin `n / 2`. They are in the module
`HomogeneousPolynomialRepresentation.SpinMatrix`.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, measures the spin. The
representation is built from left-handed Weyl spinors, so each boost generator acts as `-I` times
the rotation generator about the same axis. It is the representation `(n / 2, 0)` of the Lorentz
algebra, of one chirality. By `lorentzAlgebra.pauliLubanskiSquare_of_boost_eq_smul_rotation`, the
square at a four-momentum `p` is then `-⟪p, p⟫ₘ` times the sum of the squared rotation generators.
By Euler's identity for homogeneous polynomials, this sum is `-j (j + 1)` times the identity, with
`j = n / 2`. So the square is `j (j + 1) ⟪p, p⟫ₘ` times the identity. For a particle of mass `m`
this is `(m c)² j (j + 1)` in every frame, with `c` the speed of light. This is the spin `j` of
Wigner's classification of massive particles. For a massless particle the square vanishes.

The representation of the Lorentz algebra is covariant under the group representation. Take an
`SL(2, ℂ)` matrix `A` and its Lorentz transformation. Conjugating an element of the Lorentz algebra
by this Lorentz transformation conjugates its action on the spin states by the action of `A`. When
`A` is a spin rotation, an element of `SU(2)`, the rotation generators transform as the components
of a vector. The helicity of massless spin `n / 2` states, which uses this covariance, is in the
module `HomogeneousPolynomialRepresentation.HasHelicity`.

## ii. Key results

- `lorentzAlgebra.homogeneousPolynomialRepresentation` : the representation of the Lorentz algebra
  on the homogeneous polynomials of degree `n` in two variables.
- `lorentzAlgebra.coe_homogeneousPolynomialRepresentation_apply` : its action as a first-order
  differential operator.
- `homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply` : the action of
  every element of the Lorentz algebra on the monomials (in the namespace `lorentzAlgebra`).
- `lorentzAlgebra.homogeneousPolynomialRepresentation_boost_eq_smul_rotation` : each boost
  generator acts as `-I` times the rotation generator about the same axis, one chirality.
- `lorentzAlgebra.homogeneousPolynomialRepresentation_zero_apply` : for `n = 0` the Lorentz
  algebra acts by zero, spin zero.
- `homogeneousPolynomialRepresentationOneEquiv_leftHandedWeylRepresentation_mulVec` : for `n = 1`
  it is the representation on left-handed Weyl spinors (in the namespace `lorentzAlgebra`).
- `homogeneousPolynomialRepresentation_rotation_two_homogeneousSubmoduleFinTwoBasis` : the
  monomials are the states of definite spin along the z axis (in the namespace `lorentzAlgebra`).
- `lorentzAlgebra.sum_homogeneousPolynomialRepresentation_rotation_mul_self` : the sum of the
  squared rotation generators is `-(n / 2) (n / 2 + 1)` times the identity.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation` : the square of the
  Pauli–Lubanski vector is `(n / 2) (n / 2 + 1) ⟪p, p⟫ₘ` times the identity at every
  four-momentum `p`.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_of_mem_massShell` : it
  gives spin `n / 2` at every four-momentum on a positive-energy mass shell.
- `lorentzAlgebra.toMatrix_homogeneousPolynomialRepresentation_apply` : the matrix of every
  element of the Lorentz algebra in the basis of spin states.
- `lorentzAlgebra.homogeneousPolynomialRepresentation_adjointAction` : the representation is
  covariant under the group representation of `SL(2, ℂ)`.
- `lorentzAlgebra.homogeneousPolynomialRepresentation_adjointAction_rotation` : under spin
  rotations the rotation generators transform as a vector.

## iii. Table of contents

- A. The representation
- B. Spin zero and spin one-half
- C. Spin along the z axis
- D. The square of the Pauli–Lubanski vector
- E. The matrix in the basis of spin states
- F. Lorentz covariance

## iv. References

* Wikipedia contributors, Representation theory of SU(2), subsection The Casimir element (on the
  representation of highest weight `n` the Casimir element is `n (n + 2)`, which is
  `4 j (j + 1)` for `j = n / 2`).
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#The_Casimir_element>.
  [ref: wikipedia_representation_theory_of_su2]
* Wikipedia contributors, Homogeneous function, section Euler's theorem (the Euler operator
  multiplies a homogeneous function of degree `n` by `n`).
  <https://en.wikipedia.org/wiki/Homogeneous_function#Euler's_theorem>.
  [ref: wikipedia_homogeneous_function]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Massive fields (the square at rest,
  `W_μ W^μ = -m² s(s + 1)` with Hermitian generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Casimir operators of the Poincaré algebra, among them the square of
  the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Representation theory of the Lorentz group, subsection
  (m, n)-representations of so(3; 1) (in the representation `(m, 0)` each boost generator is `-i`
  times the rotation generator about the same axis).
  <https://en.wikipedia.org/wiki/Representation_theory_of_the_Lorentz_group#(m,_n)-representations_of_so(3;_1)>.
  [ref: wikipedia_representation_theory_of_the_lorentz_group]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, p. 197. For a positive mass the little group acts by an irreducible
  representation of the rotation group, which fixes the spin.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex MvPolynomial PauliMatrix MatrixGroups

namespace lorentzAlgebra

/-!

## A. The representation

-/

/-- The representation of the Lorentz algebra on the spin `n / 2` states, the homogeneous
polynomials of degree `n` in the two variables `X 0` and `X 1`. An element `Y` of the Lorentz
algebra changes each variable `X i` by `∑ k, (leftHandedWeylRepresentation Y) k i • X k`, its
change as a left-handed Weyl spinor. By the product rule it acts on a polynomial `f` by
`∑ i, ∑ k, (leftHandedWeylRepresentation Y) k i • (X k * pderiv i f)`. It is meant as the
infinitesimal form of the spin `n / 2` representation
`Lorentz.SL2C.homogeneousPolynomialRepresentation n`. That form is the derivative of the
substitution by `exp(t leftHandedWeylRepresentation Y)` at `t = 0`. We do not prove this
derivative here. -/
noncomputable def homogeneousPolynomialRepresentation (n : ℕ) :
    lorentzAlgebra →ₗ⁅ℝ⁆ Module.End ℂ (homogeneousSubmodule (Fin 2) ℂ n) where
  toFun Y := (∑ i, ∑ k, leftHandedWeylRepresentation Y k i •
      (LinearMap.mulLeft ℂ (X k) ∘ₗ (pderiv i).toLinearMap)).restrict fun f hf => by
    have key : ∑ i, ∑ k, leftHandedWeylRepresentation Y k i • (X k * pderiv i f) ∈
        homogeneousSubmodule (Fin 2) ℂ n := by
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ ?_
      rw [mem_homogeneousSubmodule] at hf ⊢
      rcases n with _ | n
      · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
        rw [hf, pderiv_C, mul_zero]
        exact isHomogeneous_zero _ _ _
      · simpa [add_comm] using (isHomogeneous_X ℂ k).mul hf.pderiv
    simpa using key
  map_add' Y Z := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r Y := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp [mul_smul, Complex.coe_smul]
  map_lie' {Y Z} := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    have h := pderiv_comm (R := ℂ) 1 0 (f : MvPolynomial (Fin 2) ℂ)
    simp only [Ring.lie_def, LieHom.map_lie]
    simp [Fin.sum_univ_two, Matrix.mul_apply, pderiv_X, smul_eq_C_mul, h]
    ring

/-- An element `Y` of the Lorentz algebra acts on a spin `n / 2` state `f` by the first-order
differential operator `∑ i, ∑ k, (leftHandedWeylRepresentation Y) k i • (X k * pderiv i f)`. Here
`pderiv i` is the partial derivative in the variable `X i`. -/
lemma coe_homogeneousPolynomialRepresentation_apply (n : ℕ) (Y : lorentzAlgebra)
    (f : homogeneousSubmodule (Fin 2) ℂ n) :
    (homogeneousPolynomialRepresentation n Y f : MvPolynomial (Fin 2) ℂ) =
      ∑ i, ∑ k, leftHandedWeylRepresentation Y k i • (X k * pderiv i (f : MvPolynomial _ ℂ)) := by
  simp [homogeneousPolynomialRepresentation]

/-- An element `Y` of the Lorentz algebra sends the basis monomial with index `k`,
`X 0 ^ (n - k) * X 1 ^ k`, to a combination of itself and its two neighbours. This monomial is a
spin state of the spin `n / 2` representation before normalisation. The coefficient of the basis
monomial with index `l` comes from the left-handed Weyl matrix `leftHandedWeylRepresentation Y`. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply (n : ℕ)
    (Y : lorentzAlgebra) (l k : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis ℂ n).repr
        (homogeneousPolynomialRepresentation n Y (homogeneousSubmoduleFinTwoBasis ℂ n k)) l =
      if l = k then
        (n - k) * leftHandedWeylRepresentation Y 0 0 + k * leftHandedWeylRepresentation Y 1 1
      else if (l : ℕ) + 1 = k then k * leftHandedWeylRepresentation Y 0 1
      else if (k : ℕ) + 1 = l then (n - k) * leftHandedWeylRepresentation Y 1 0
      else 0 := by
  rw [homogeneousSubmoduleFinTwoBasis_repr_apply, coe_homogeneousPolynomialRepresentation_apply,
    ← lcoeff_apply ℂ]
  simp only [map_smul, map_add, Fin.sum_univ_two, lcoeff_apply,
    coeff_X_mul_pderiv_homogeneousSubmoduleFinTwoBasis,
    coeff_X_zero_mul_pderiv_one_homogeneousSubmoduleFinTwoBasis,
    coeff_X_one_mul_pderiv_zero_homogeneousSubmoduleFinTwoBasis, smul_eq_mul, cons_val_zero,
    cons_val_one, Nat.cast_sub (Nat.le_of_lt_succ k.2)]
  split_ifs with h <;> first | (subst h; omega) | omega | ring

/-- On the spin `n / 2` states, the boost generator along the axis `i` acts as minus the imaginary
unit `I` times the rotation generator about the same axis. This holds because the representation is
built from left-handed Weyl spinors. So it has one chirality. It is the representation
`(n / 2, 0)` of the Lorentz algebra. -/
lemma homogeneousPolynomialRepresentation_boost_eq_smul_rotation (n : ℕ) (i : Fin 3) :
    homogeneousPolynomialRepresentation n (boost i) =
      (-I) • homogeneousPolynomialRepresentation n (rotation i) := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, coe_homogeneousPolynomialRepresentation_apply,
    coe_homogeneousPolynomialRepresentation_apply,
    leftHandedWeylRepresentation_boost_eq_smul_rotation]
  simp only [Matrix.smul_apply, Finset.smul_sum, smul_assoc]

/-!

## B. Spin zero and spin one-half

-/

/-- The polynomials of degree zero are the constants, the states of spin zero. Every element `Y`
of the Lorentz algebra annihilates them. -/
lemma homogeneousPolynomialRepresentation_zero_apply (Y : lorentzAlgebra)
    (f : homogeneousSubmodule (Fin 2) ℂ 0) :
    homogeneousPolynomialRepresentation 0 Y f = 0 := by
  have hf := (mem_homogeneousSubmodule _ _).1 f.2
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_apply, hf]
  simp

/-- For `n = 1` the representation is the representation on left-handed Weyl spinors. Take a
left-handed Weyl spinor `ψ` and an element `Y` of the Lorentz algebra. Changing `ψ` by the matrix
`leftHandedWeylRepresentation Y`, and then passing to the linear polynomial
`∑ i, ψ.val i • X i`, is the same as passing to the polynomial and then acting with `Y`. -/
lemma homogeneousPolynomialRepresentationOneEquiv_leftHandedWeylRepresentation_mulVec
    (Y : lorentzAlgebra) (ψ : Fermion.LeftHandedWeyl) :
    Lorentz.SL2C.homogeneousPolynomialRepresentationOneEquiv
        ⟨leftHandedWeylRepresentation Y *ᵥ ψ.val⟩ =
      homogeneousPolynomialRepresentation 1 Y
        (Lorentz.SL2C.homogeneousPolynomialRepresentationOneEquiv ψ) := by
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_apply,
    Lorentz.SL2C.coe_homogeneousPolynomialRepresentationOneEquiv_apply,
    Lorentz.SL2C.coe_homogeneousPolynomialRepresentationOneEquiv_apply]
  simp [Fin.sum_univ_two, mulVec, dotProduct, pderiv_X, smul_eq_C_mul]
  ring

/-!

## C. Spin along the z axis

-/

/-- The basis vector with index `k`, the monomial `X 0 ^ (n - k) * X 1 ^ k`, is a state of spin
component `n / 2 - k` along the z axis. The rotation generator about the z axis multiplies it by
`-I (n / 2 - k)`, with `I` the imaginary unit. So the Hermitian spin operator, `I` times this
generator, has the eigenvalue `n / 2 - k`. -/
lemma homogeneousPolynomialRepresentation_rotation_two_homogeneousSubmoduleFinTwoBasis (n : ℕ)
    (k : Fin (n + 1)) :
    homogeneousPolynomialRepresentation n (rotation 2) (homogeneousSubmoduleFinTwoBasis ℂ n k) =
      (-(I * (n / 2 - k))) • homogeneousSubmoduleFinTwoBasis ℂ n k := by
  have hb : (homogeneousSubmoduleFinTwoBasis ℂ n k : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single (0 : Fin 2) (n - k) + Finsupp.single (1 : Fin 2) (k : ℕ)) 1 := by
    rw [coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_apply, Submodule.coe_smul, hb,
    leftHandedWeylRepresentation_rotation, pauliMatrix_inr_two]
  simp [Fin.sum_univ_two, X_mul_pderiv_monomial, -pderiv_monomial,
    Nat.cast_sub (Nat.le_of_lt_succ k.2)]
  simp only [← map_natCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ), ← map_sub, ← smul_eq_C_mul,
    smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

/-!

## D. The square of the Pauli–Lubanski vector

-/

/-- On the spin `n / 2` states, the sum over the three coordinate axes of the squared rotation
generators is `-(n / 2) (n / 2 + 1)` times the identity. The spin operators are the imaginary unit
times these generators. So the square of the total spin is `(n / 2) (n / 2 + 1)`. -/
lemma sum_homogeneousPolynomialRepresentation_rotation_mul_self (n : ℕ) :
    ∑ j, homogeneousPolynomialRepresentation n (rotation j) *
      homogeneousPolynomialRepresentation n (rotation j) = (-(n / 2 * (n / 2 + 1) : ℂ)) • 1 := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  set E : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
    ∑ i, LinearMap.mulLeft ℂ (X i) ∘ₗ (pderiv i).toLinearMap with hEdef
  have hE : E f = n • (f : MvPolynomial (Fin 2) ℂ) := by
    simpa [hEdef] using ((mem_homogeneousSubmodule _ _).1 f.2).sum_X_mul_pderiv
  have h := pderiv_comm (R := ℂ) 1 0 (f : MvPolynomial (Fin 2) ℂ)
  have hI2 : (C I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  have hI4 : (C I : MvPolynomial (Fin 2) ℂ) ^ 4 = 1 := by rw [← map_pow, I_pow_four, map_one]
  calc _ = C (-(1 / 4 : ℂ)) * (E (E f) + 2 * E f) := by
        simp [hEdef, coe_homogeneousPolynomialRepresentation_apply, Fin.sum_univ_three,
          leftHandedWeylRepresentation_rotation, pauliMatrix_inr_zero, pauliMatrix_inr_one,
          pauliMatrix_inr_two, Fin.sum_univ_two, pderiv_X, smul_eq_C_mul, h, div_eq_mul_inv]
        rw [show (C (4⁻¹ : ℂ) : MvPolynomial (Fin 2) ℂ) = C 2⁻¹ ^ 2 by rw [← map_pow]; norm_num]
        ring_nf
        rw [hI4, hI2]
        ring
    _ = _ := by
        rw [hE, map_nsmul, hE, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul,
          smul_eq_C_mul, show (-(n / 2 * (n / 2 + 1)) : ℂ) = -(1 / 4) * (n * n + 2 * n) by ring]
        simp only [nsmul_eq_mul, map_mul, map_add, map_natCast, map_ofNat]
        ring

variable {c : SpeedOfLight} {m : ℝ}

open Lorentz.Vector in
/-- On the spin `n / 2` states, the square of the Pauli–Lubanski vector at every four-momentum `p`
is `j (j + 1) ⟪p, p⟫ₘ` times the identity, with `j = n / 2`. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation (n : ℕ) (p : Lorentz.Vector 3) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) p =
      ((n / 2 * (n / 2 + 1) : ℝ) * ⟪p, p⟫ₘ) • 1 := by
  rw [pauliLubanskiSquare_of_boost_eq_smul_rotation _ (by rw [neg_sq, I_sq])
      (homogeneousPolynomialRepresentation_boost_eq_smul_rotation n),
    sum_homogeneousPolynomialRepresentation_rotation_mul_self]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.smul_apply, one_apply_eq_self]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- On the polynomials of degree `n`, the square of the Pauli–Lubanski vector at a four-momentum
`p` on the positive-energy mass shell of mass `m` is `(m c)² j (j + 1)` times the identity, the
value for spin `j = n / 2`, with `c` the speed of light. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_of_mem_massShell (n : ℕ)
    {p : Lorentz.Vector 3} (hp : p ∈ Lorentz.Vector.massShell c m) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) p =
      ((n / 2 * (n / 2 + 1) : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_homogeneousPolynomialRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

/-!

## E. The matrix in the basis of spin states

An element `Y` of the Lorentz algebra acts on left-handed Weyl spinors by the two by two matrix
`leftHandedWeylRepresentation Y`. Its diagonal entries keep the spin component along the z axis.
Its entry in row `0` and column `1` raises the spin component by one. Its entry in row `1` and
column `0` lowers it by one. The same holds for the spin `n / 2` states.

-/

open Lorentz.SL2C (spinStateBasis spinStateBasis_apply spinStateBasis_repr_apply)

/-- The matrix entry of an element `Y` of the Lorentz algebra between the spin states with indices
`k` and `l` of the spin `n / 2` representation. It is the entry between the corresponding monomials
`X 0 ^ (n - k) * X 1 ^ k` and `X 0 ^ (n - l) * X 1 ^ l`, times the ratio of the normalisation
factors of the two spin states. -/
lemma toMatrix_homogeneousPolynomialRepresentation_apply_eq_mul_repr (n : ℕ) (Y : lorentzAlgebra)
    (l k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n Y) l k =
      (√(((n - l).factorial * (l : ℕ).factorial : ℕ) : ℝ) /
          √(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ) : ℝ) *
        (homogeneousSubmoduleFinTwoBasis ℂ n).repr
          (homogeneousPolynomialRepresentation n Y (homogeneousSubmoduleFinTwoBasis ℂ n k)) l := by
  rw [LinearMap.toMatrix_apply, spinStateBasis_repr_apply, spinStateBasis_apply, map_smul,
    map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv, ofReal_mul, mul_assoc]

/-- The expectation value of an element `Y` of the Lorentz algebra in the spin state with index `k`
of the spin `n / 2` representation. It is `n - k` times its value for a spin-up Weyl spinor plus `k`
times its value for a spin-down Weyl spinor. -/
lemma toMatrix_homogeneousPolynomialRepresentation_apply_self (n : ℕ) (Y : lorentzAlgebra)
    (k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n Y) k k =
      (n - k) * leftHandedWeylRepresentation Y 0 0 + k * leftHandedWeylRepresentation Y 1 1 := by
  rw [toMatrix_homogeneousPolynomialRepresentation_apply_eq_mul_repr,
    homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply,
    div_self (Real.sqrt_ne_zero'.2 (by positivity)), ofReal_one, one_mul, ite_eq_left rfl]

/-- The amplitude with which an element `Y` of the Lorentz algebra raises the spin component along
the z axis by one. It takes the spin state with index `k` to the one with index `l`. Their spin
components are `m = n / 2 - k` and `m' = n / 2 - l = m + 1`. The amplitude is the raising entry of
the left-handed Weyl matrix of `Y` times `√(j (j + 1) - m m')`, with `j = n / 2` the spin. -/
lemma toMatrix_homogeneousPolynomialRepresentation_apply_of_add_one_eq (n : ℕ)
    (Y : lorentzAlgebra) {l k : Fin (n + 1)} (h : (l : ℕ) + 1 = k) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n Y) l k =
      leftHandedWeylRepresentation Y 0 1 *
        √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) := by
  obtain ⟨a, ha⟩ : ∃ a, n = a + l + 1 := ⟨n - k, by omega⟩
  have hs : √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) =
      √(((n - l).factorial * (l : ℕ).factorial : ℕ) : ℝ) /
        √(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ) * (k : ℕ) := by
    rw [← h, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), show n - l = a + 1 by omega,
      show n - (l + 1) = a by omega, show (n : ℝ) = a + l + 1 by exact_mod_cast ha]
    push_cast [Nat.factorial_succ]
    field_simp
    ring
  rw [toMatrix_homogeneousPolynomialRepresentation_apply_eq_mul_repr,
    homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply, hs,
    ite_eq_right (by omega), ite_eq_left h]
  push_cast
  ring

/-- The amplitude with which an element `Y` of the Lorentz algebra lowers the spin component along
the z axis by one. It takes the spin state with index `k` to the one with index `l`. Their spin
components are `m = n / 2 - k` and `m' = n / 2 - l = m - 1`. The amplitude is the lowering entry of
the left-handed Weyl matrix of `Y` times `√(j (j + 1) - m m')`, with `j = n / 2` the spin. -/
lemma toMatrix_homogeneousPolynomialRepresentation_apply_of_eq_add_one (n : ℕ)
    (Y : lorentzAlgebra) {l k : Fin (n + 1)} (h : (l : ℕ) = k + 1) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n Y) l k =
      leftHandedWeylRepresentation Y 1 0 *
        √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) := by
  obtain ⟨a, ha⟩ : ∃ a, n = a + k + 1 := ⟨n - l, by omega⟩
  have hn : (n : ℝ) = a + k + 1 := by exact_mod_cast ha
  have hs : √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l)) =
      √(((n - l).factorial * (l : ℕ).factorial : ℕ) : ℝ) /
        √(((n - k).factorial * (k : ℕ).factorial : ℕ) : ℝ) * (n - k) := by
    rw [show (n : ℝ) - k = a + 1 by rw [hn]; ring, h,
      Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), show n - k = a + 1 by omega,
      show n - (k + 1) = a by omega, hn]
    push_cast [Nat.factorial_succ]
    field_simp
    ring
  rw [toMatrix_homogeneousPolynomialRepresentation_apply_eq_mul_repr,
    homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply, hs,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h.symm]
  push_cast
  ring

/-- The matrix of an element `Y` of the Lorentz algebra in the orthonormal basis of spin states of
the spin `n / 2` representation, in terms of its left-handed Weyl matrix
`leftHandedWeylRepresentation Y`. The basis vectors with indices `k` and `l` have the spin
components `m = n / 2 - k` and `m' = n / 2 - l` along the z axis. The entry in row `l` and column
`k` is nonzero only for equal and neighbouring spin states. Between neighbours it is an
off-diagonal entry of the Weyl matrix times `√(j (j + 1) - m m')`, with `j = n / 2` the spin. -/
lemma toMatrix_homogeneousPolynomialRepresentation_apply (n : ℕ) (Y : lorentzAlgebra)
    (l k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n Y) l k =
      if l = k then
        (n - k) * leftHandedWeylRepresentation Y 0 0 + k * leftHandedWeylRepresentation Y 1 1
      else if (l : ℕ) + 1 = k then
        leftHandedWeylRepresentation Y 0 1 *
          √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else if (k : ℕ) + 1 = l then
        leftHandedWeylRepresentation Y 1 0 *
          √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else 0 := by
  split_ifs with h₀ h₁ h₂
  · rw [h₀, toMatrix_homogeneousPolynomialRepresentation_apply_self]
  · exact toMatrix_homogeneousPolynomialRepresentation_apply_of_add_one_eq n Y h₁
  · exact toMatrix_homogeneousPolynomialRepresentation_apply_of_eq_add_one n Y h₂.symm
  · rw [toMatrix_homogeneousPolynomialRepresentation_apply_eq_mul_repr,
      homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply,
      ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, mul_zero]

/-!

## F. Lorentz covariance

-/

/-- On the spin `n / 2` states, conjugating an element `Y` of the Lorentz algebra by the Lorentz
transformation of an `SL(2, ℂ)` matrix `A` conjugates the action of `Y` by the group action of
`A`. -/
lemma homogeneousPolynomialRepresentation_adjointAction (n : ℕ) (A : SL(2, ℂ))
    (Y : lorentzAlgebra) :
    homogeneousPolynomialRepresentation n (adjointAction (Lorentz.SL2C.toLorentzGroup A) Y) =
      Lorentz.SL2C.homogeneousPolynomialRepresentation n A *
        homogeneousPolynomialRepresentation n Y *
          Lorentz.SL2C.homogeneousPolynomialRepresentation n A⁻¹ := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  obtain ⟨g, rfl⟩ : ∃ g, f = Lorentz.SL2C.homogeneousPolynomialRepresentation n A g :=
    ⟨_, (Representation.self_inv_apply _ A f).symm⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply,
    coe_homogeneousPolynomialRepresentation_apply, leftHandedWeylRepresentation_adjointAction,
    Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_apply,
    Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_apply,
    coe_homogeneousPolynomialRepresentation_apply]
  set S : Fin 2 → MvPolynomial (Fin 2) ℂ := fun i => ∑ k, A.1 k i • X k with hSdef
  have hS (j : Fin 2) : S j = C (A.1 0 j) * X 0 + C (A.1 1 j) * X 1 := by
    simp [hSdef, Fin.sum_univ_two, smul_eq_C_mul]
  clear_value S
  have hN : A.1 * leftHandedWeylRepresentation Y * (A⁻¹).1 * A.1 =
      A.1 * leftHandedWeylRepresentation Y := by
    rw [Matrix.mul_assoc, ← Lorentz.SL2C.inverse_coe, Matrix.nonsing_inv_mul _
      (by rw [A.2]; exact isUnit_one), Matrix.mul_one]
  generalize A.1 * leftHandedWeylRepresentation Y * (A⁻¹).1 = N' at hN ⊢
  generalize leftHandedWeylRepresentation Y = N at hN ⊢
  induction (g : MvPolynomial (Fin 2) ℂ) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p j hp =>
    have h0 := congrArg (C : ℂ → MvPolynomial (Fin 2) ℂ) (congrFun (congrFun hN 0) j)
    have h1 := congrArg (C : ℂ → MvPolynomial (Fin 2) ℂ) (congrFun (congrFun hN 1) j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] at h0 h1
    simp only [Fin.sum_univ_two, map_add, map_mul, aeval_X, Derivation.leibniz, pderiv_X,
      smul_eq_C_mul, aeval_C, algebraMap_eq, hS] at hp ⊢
    fin_cases j <;> simp at h0 h1 ⊢ <;> simp only [hS] at hp ⊢
    · linear_combination (C (A.1 0 0) * X 0 + C (A.1 1 0) * X 1) * hp +
        aeval S p * (X 0 * h0 + X 1 * h1)
    · linear_combination (C (A.1 0 1) * X 0 + C (A.1 1 1) * X 1) * hp +
        aeval S p * (X 0 * h0 + X 1 * h1)

/-- The rotation generators on the spin `n / 2` states transform as a vector under spin rotations.
Let `A` be an `SL(2, ℂ)` matrix in `SU(2)`. Conjugate the rotation generator about the axis `i` by
the rotation of `A`. It acts as the sum over the axes `j` of the entry in row `j` and column `i` of
the rotation times the rotation generator about the axis `j`. -/
lemma homogeneousPolynomialRepresentation_adjointAction_rotation (n : ℕ) {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    homogeneousPolynomialRepresentation n
        (adjointAction (Lorentz.SL2C.toLorentzGroup A) (rotation i)) =
      ∑ j, (Lorentz.SL2C.toLorentzGroup A).1 (Sum.inr j) (Sum.inr i) •
        homogeneousPolynomialRepresentation n (rotation j) := by
  have h : adjointAction (Lorentz.SL2C.toLorentzGroup A) (rotation i) =
      ∑ j, (Lorentz.SL2C.toLorentzGroup A).1 (Sum.inr j) (Sum.inr i) • rotation j := by
    refine leftHandedWeylRepresentation_injective ?_
    rw [leftHandedWeylRepresentation_adjointAction_rotation hA, map_sum]
    simp only [map_smul]
  rw [h, map_sum]
  simp only [map_smul]

end lorentzAlgebra
