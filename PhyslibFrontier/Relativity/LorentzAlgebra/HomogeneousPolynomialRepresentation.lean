/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.OneEquiv
/-!

# The Lorentz algebra on spin `n / 2` states

## i. Overview

The spin `n / 2` representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` of
`SL(2, ℂ)` acts on the homogeneous polynomials of degree `n` in two variables `X 0` and `X 1`.
These are the totally symmetric spinors with `n` left-handed indices. A matrix acts by a linear
substitution of the variables. Here we give the infinitesimal version: a representation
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

The polynomials of degree zero are the constants. The Lorentz algebra annihilates them: they have
spin zero. The monomial `X 0 ^ (n - k) * X 1 ^ k` is a state of spin component `n / 2 - k` along
the z axis. The rotation generator about the z axis multiplies it by `-I (n / 2 - k)`, with `I`
the imaginary unit. The Hermitian spin operator is `I` times this generator, so its eigenvalue
is `n / 2 - k`. This agrees with the phases of the lifted rotations about the z axis in the group
representation.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, measures the spin. At rest it is
minus the square of the product of the mass and the speed of light, times the sum of the squared
rotation generators. We show that this sum is `-(n / 2) (n / 2 + 1)` times the identity on the
polynomials of degree `n`. The proof writes the sum through the Euler operator
`f ↦ X 0 * pderiv 0 f + X 1 * pderiv 1 f`. By Euler's identity this operator multiplies a
homogeneous polynomial of degree `n` by `n`. So for a particle of mass `m` at rest, the square of
the Pauli–Lubanski vector is `(m c)² j (j + 1)` with `c` the speed of light and `j = n / 2`. This
is the spin `j` of Wigner's classification of massive particles. For a massless particle moving
along the z axis it vanishes. Only the two generators of null rotations contribute there. They act
on a polynomial `f` by `-I` and `1` times `X 1 * pderiv 0 f`, so the sum of their squares is zero.

## ii. Key results

- `lorentzAlgebra.homogeneousPolynomialRepresentation` : the representation of the Lorentz algebra
  on the homogeneous polynomials of degree `n` in two variables.
- `lorentzAlgebra.coe_homogeneousPolynomialRepresentation_apply` : its action as a first-order
  differential operator.
- `lorentzAlgebra.homogeneousPolynomialRepresentation_zero_apply` : for `n = 0` the Lorentz
  algebra acts by zero, spin zero.
- `homogeneousPolynomialRepresentationOneEquiv_leftHandedWeylRepresentation_mulVec` : for `n = 1`
  it is the representation on left-handed Weyl spinors (in the namespace `lorentzAlgebra`).
- `homogeneousPolynomialRepresentation_rotation_two_homogeneousSubmoduleFinTwoBasis` : the
  monomials are the states of definite spin along the z axis (in the namespace `lorentzAlgebra`).
- `lorentzAlgebra.sum_homogeneousPolynomialRepresentation_rotation_mul_self` : the sum of the
  squared rotation generators is `-(n / 2) (n / 2 + 1)` times the identity.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_restMomentum` : at rest
  the square of the Pauli–Lubanski vector gives spin `n / 2`.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_masslessMomentum` : for
  a massless particle moving along the z axis it vanishes.

## iii. Table of contents

- A. The representation
- B. Spin zero and spin one-half
- C. Spin along the z axis
- D. The square of the Pauli–Lubanski vector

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

-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

open Matrix Complex MvPolynomial PauliMatrix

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
`Lorentz.SL2C.homogeneousPolynomialRepresentation n`: the derivative of the substitution by
`exp(t leftHandedWeylRepresentation Y)` at `t = 0`. That derivative is not proved here. -/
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

open Lorentz.Vector (restMomentum masslessMomentum)

variable {c : SpeedOfLight} {m E : ℝ}

/-- For a particle of mass `m` at rest with spin states the polynomials of degree `n`, the square
of the Pauli–Lubanski vector is `(m c)² j (j + 1)` times the identity, with `c` the speed of light
and `j = n / 2`. So these states have spin `n / 2`, as in Wigner's classification of massive
particles. For `n = 1` this is the value `(3 / 4) (m c)²` on left-handed Weyl spinors. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_restMomentum (n : ℕ) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) (restMomentum c m) =
      ((n / 2 * (n / 2 + 1) : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_restMomentum, sum_homogeneousPolynomialRepresentation_rotation_mul_self]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.smul_apply, one_apply_eq_self]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- For a massless particle of energy `E` moving along the z axis, with spin states the
polynomials of degree `n`, the square of the Pauli–Lubanski vector vanishes. Only the two
generators of null rotations, `rotation 0 + boost 1` and `rotation 1 - boost 0`, contribute. They
act on a polynomial `f` by `-I` and `1` times `X 1 * pderiv 0 f`, with `I` the imaginary unit. So
the sum of their squares is zero. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_masslessMomentum (n : ℕ) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) (masslessMomentum c E 2) = 0 := by
  have h : homogeneousPolynomialRepresentation n (rotation 0 + boost 1) *
        homogeneousPolynomialRepresentation n (rotation 0 + boost 1) +
      homogeneousPolynomialRepresentation n (rotation 1 - boost 0) *
        homogeneousPolynomialRepresentation n (rotation 1 - boost 0) = 0 := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    have h := pderiv_comm (R := ℂ) 1 0 (f : MvPolynomial (Fin 2) ℂ)
    have hI2 : (C I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
    have hI4 : (C I : MvPolynomial (Fin 2) ℂ) ^ 4 = 1 := by rw [← map_pow, I_pow_four, map_one]
    simp [coe_homogeneousPolynomialRepresentation_apply, leftHandedWeylRepresentation_rotation,
      leftHandedWeylRepresentation_boost, pauliMatrix_inr_zero, pauliMatrix_inr_one,
      Fin.sum_univ_two, pderiv_X, smul_eq_C_mul, h, div_eq_mul_inv]
    ring_nf
    rw [hI4, hI2]
    ring
  rw [pauliLubanskiSquare_masslessMomentum, h, smul_zero]

end lorentzAlgebra
