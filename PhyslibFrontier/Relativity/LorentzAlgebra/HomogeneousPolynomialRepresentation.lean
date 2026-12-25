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
states whose spin components along the z axis are equal or differ by one. From it we get the
matrices of the three rotation generators. The generator about the z axis is diagonal. The
generators about the x and y axes only connect states whose spin components differ by one. Their
entries contain the square root `√(j (j + 1) - m m')`. Here `j = n / 2` is the spin, and `m`, `m'`
are the spin components of the two states. The imaginary unit `I` times these matrices are the
standard spin matrices of a particle of spin `j`. They are Hermitian. This is the infinitesimal
form of the unitarity of the rotations.

The square of the Pauli–Lubanski vector, `pauliLubanskiSquare`, measures the spin. At rest it is
minus the square of the product of the mass and the speed of light, times the sum of the squared
rotation generators. We show that this sum is `-(n / 2) (n / 2 + 1)` times the identity on the
polynomials of degree `n`. The proof writes the sum through the Euler operator
`f ↦ X 0 * pderiv 0 f + X 1 * pderiv 1 f`. By Euler's identity this operator multiplies a
homogeneous polynomial of degree `n` by `n`. So for a particle of mass `m` at rest, the square of
the Pauli–Lubanski vector is `(m c)² j (j + 1)` with `c` the speed of light and `j = n / 2`. This
is the spin `j` of Wigner's classification of massive particles.

The same holds in every frame. The representation is built from left-handed Weyl spinors, so each
boost generator acts as `-I` times the rotation generator about the same axis. It is the
representation `(n / 2, 0)` of the Lorentz algebra, of one chirality. By
`lorentzAlgebra.pauliLubanskiSquare_of_boost_eq_smul_rotation`, the square of the Pauli–Lubanski
vector at any four-momentum `p` is then `j (j + 1) ⟪p, p⟫ₘ` times the identity. On the whole
positive-energy mass shell of mass `m` this is `(m c)² j (j + 1)`. For every massless
four-momentum it vanishes.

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
- `lorentzAlgebra.toMatrix_homogeneousPolynomialRepresentation_apply` : the matrix of every
  element of the Lorentz algebra in the basis of spin states.
- `lorentzAlgebra.toMatrix_homogeneousPolynomialRepresentation_rotation_zero_apply`,
  `lorentzAlgebra.toMatrix_homogeneousPolynomialRepresentation_rotation_one_apply` and
  `lorentzAlgebra.toMatrix_homogeneousPolynomialRepresentation_rotation_two_apply` : the entries
  of the matrices of the rotation generators about the x, y and z axes in the basis of spin states.
- `lorentzAlgebra.conjTranspose_toMatrix_homogeneousPolynomialRepresentation_rotation` : these
  matrices are anti-Hermitian.
- `isHermitian_I_smul_toMatrix_homogeneousPolynomialRepresentation_rotation` : the spin matrices,
  `I` times them, are Hermitian (in the namespace `lorentzAlgebra`).
- `lorentzAlgebra.sum_homogeneousPolynomialRepresentation_rotation_mul_self` : the sum of the
  squared rotation generators is `-(n / 2) (n / 2 + 1)` times the identity.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation` : the square of the
  Pauli–Lubanski vector is `(n / 2) (n / 2 + 1) ⟪p, p⟫ₘ` times the identity at every
  four-momentum `p`.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_of_mem_massShell` : it
  gives spin `n / 2` at every four-momentum on a positive-energy mass shell.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_restMomentum` : at rest
  the square of the Pauli–Lubanski vector gives spin `n / 2`.
- `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_eq_zero` and
  `lorentzAlgebra.pauliLubanskiSquare_homogeneousPolynomialRepresentation_masslessMomentum` : for
  a massless particle it vanishes.

## iii. Table of contents

- A. The representation
- B. Spin zero and spin one-half
- C. Spin along the z axis
- D. The square of the Pauli–Lubanski vector
- E. The spin matrices

## iv. References

* Wikipedia contributors, Representation theory of SU(2), subsection The Casimir element (on the
  representation of highest weight `n` the Casimir element is `n (n + 2)`, which is
  `4 j (j + 1)` for `j = n / 2`).
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#The_Casimir_element>.
  [ref: wikipedia_representation_theory_of_su2]
* Wikipedia contributors, Spin (physics), section Higher spins (the entries `(S_x)_{ab}`,
  `(S_y)_{ab}` and `(S_z)_{ab}` of the spin matrices for spin `s`, with `ħ = 1`; the row `l` and
  the column `k` here are `a = l + 1` and `b = k + 1`).
  <https://en.wikipedia.org/wiki/Spin_(physics)#Higher_spins>. [ref: wikipedia_spin_physics]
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

open Lorentz.Vector (restMomentum masslessMomentum massShell)

variable {c : SpeedOfLight} {m E : ℝ}

open Lorentz.Vector in
/-- On the spin `n / 2` states, the square of the Pauli–Lubanski vector at every four-momentum `p`
is `j (j + 1) ⟪p, p⟫ₘ` times the identity, with `j = n / 2`. The boost generators act as `-I` times
the rotation generators, with `I` the imaginary unit. So the square is `-⟪p, p⟫ₘ` times the sum
of the squared rotation generators, which is `-j (j + 1)` times the identity. -/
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

/-- For a particle of mass `m` with spin states the polynomials of degree `n`, take any
four-momentum `p` on the positive-energy mass shell. The square of the Pauli–Lubanski vector at `p`
is `(m c)² j (j + 1)` times the identity, with `c` the speed of light and `j = n / 2`. So the
particle has spin `n / 2` in every frame, not only at rest. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_of_mem_massShell (n : ℕ)
    {p : Lorentz.Vector 3} (hp : p ∈ massShell c m) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) p =
      ((n / 2 * (n / 2 + 1) : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_homogeneousPolynomialRepresentation,
    Lorentz.Vector.minkowskiProduct_self_eq_of_mem_massShell hp]

open Lorentz.Vector in
/-- On the spin `n / 2` states, the square of the Pauli–Lubanski vector vanishes at every
four-momentum `p` with `⟪p, p⟫ₘ = 0`, the four-momenta of massless particles. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_eq_zero (n : ℕ)
    {p : Lorentz.Vector 3} (hp : ⟪p, p⟫ₘ = 0) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) p = 0 := by
  rw [pauliLubanskiSquare_homogeneousPolynomialRepresentation, hp, mul_zero, zero_smul]

/-- For a particle of mass `m` at rest with spin states the polynomials of degree `n`, the square
of the Pauli–Lubanski vector is `(m c)² j (j + 1)` times the identity, with `c` the speed of light
and `j = n / 2`. So these states have spin `n / 2`, as in Wigner's classification of massive
particles (Wigner, 1939, section 7, part A). For `n = 1` this is the value `(3 / 4) (m c)²` on
left-handed Weyl spinors. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_restMomentum (n : ℕ) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) (restMomentum c m) =
      ((n / 2 * (n / 2 + 1) : ℝ) * (m * c.val) ^ 2) • 1 := by
  rw [pauliLubanskiSquare_homogeneousPolynomialRepresentation,
    Lorentz.Vector.minkowskiProduct_restMomentum_self]

/-- For a massless particle of energy `E` moving along the z axis, with spin states the
polynomials of degree `n`, the square of the Pauli–Lubanski vector vanishes, as for every massless
four-momentum. -/
lemma pauliLubanskiSquare_homogeneousPolynomialRepresentation_masslessMomentum (n : ℕ) :
    pauliLubanskiSquare (homogeneousPolynomialRepresentation n) (masslessMomentum c E 2) = 0 :=
  pauliLubanskiSquare_homogeneousPolynomialRepresentation_eq_zero n
    (Lorentz.Vector.minkowskiProduct_masslessMomentum_self 2)

/-!

## E. The spin matrices

-/

open Lorentz.SL2C (spinStateBasis spinStateBasis_apply spinStateBasis_repr_apply)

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
  have key (a b : ℕ) : √(((a + 1).factorial * b.factorial : ℕ) : ℝ) *
      (√((a.factorial * (b + 1).factorial : ℕ) : ℝ))⁻¹ * (b + 1) = √((a + 1) * (b + 1)) := by
    calc _ = √(((a + 1).factorial * b.factorial : ℕ) / (a.factorial * (b + 1).factorial : ℕ) *
          (b + 1) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
            Real.sqrt_sq (by positivity), div_eq_mul_inv]
      _ = _ := by
          congr 1
          push_cast [Nat.factorial_succ]
          field_simp
  have hk := k.2
  have hl := l.2
  rw [LinearMap.toMatrix_apply, spinStateBasis_repr_apply, spinStateBasis_apply, map_smul,
    map_smul, smul_apply, smul_eq_mul,
    homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply]
  rcases eq_or_ne l k with rfl | hlk
  · simp only [↓reduceIte, ofReal_inv]
    exact mul_inv_cancel_left₀ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))) _
  by_cases h1 : (l : ℕ) + 1 = k
  · obtain ⟨a, ha⟩ : ∃ a, n = a + k := ⟨n - k, by omega⟩
    have hT : (n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l) = (a + 1) * (l + 1) := by
      rw [show (n : ℝ) = a + l + 1 by exact_mod_cast (show n = a + l + 1 by omega),
        show ((k : ℕ) : ℝ) = l + 1 by exact_mod_cast h1.symm]
      ring
    simp only [hlk, h1, ↓reduceIte]
    rw [show n - l = a + 1 by omega, show n - k = a by omega, hT, ← h1, ← key a l]
    push_cast
    ring
  by_cases h2 : (k : ℕ) + 1 = l
  · obtain ⟨a, ha⟩ : ∃ a, n = a + l := ⟨n - l, by omega⟩
    have hn : (n : ℂ) - k = a + 1 := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show n = a + 1 + k by omega)
    have hT : (n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l) = (k + 1) * (a + 1) := by
      rw [show (n : ℝ) = a + k + 1 by exact_mod_cast (show n = a + k + 1 by omega),
        show ((l : ℕ) : ℝ) = k + 1 by exact_mod_cast h2.symm]
      ring
    simp only [hlk, h1, h2, ↓reduceIte]
    rw [show n - k = a + 1 by omega, show n - l = a by omega, hT, ← h2, Nat.mul_comm a.factorial,
      Nat.mul_comm (a + 1).factorial, ← key k a, hn]
    push_cast
    ring
  · simp [hlk, h1, h2]

/-- The matrix of the rotation generator about the x axis in the orthonormal basis of spin states of
the spin `n / 2` representation. The entry in row `l` and column `k` is nonzero only for
neighbouring spin states, where it is `-(I / 2) * √(j (j + 1) - m m')`. Here `I` is the imaginary
unit and `j = n / 2` is the spin. The basis vectors with indices `k` and `l` have the spin
components `m = n / 2 - k` and `m' = n / 2 - l` along the z axis. -/
lemma toMatrix_homogeneousPolynomialRepresentation_rotation_zero_apply (n : ℕ)
    (l k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n (rotation 0)) l k =
      if (l : ℕ) + 1 = k ∨ (k : ℕ) + 1 = l then
        -(I / 2) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else 0 := by
  rw [toMatrix_homogeneousPolynomialRepresentation_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_zero]
  split_ifs <;> simp_all

/-- The matrix of the rotation generator about the y axis in the orthonormal basis of spin states of
the spin `n / 2` representation. It only connects neighbouring spin states. The entry in row `l`
and column `k` is `-(1 / 2) * √(j (j + 1) - m m')` for `l + 1 = k`, and minus this for `k + 1 = l`.
Here `j = n / 2` is the spin. The basis vectors with indices `k` and `l` have the spin components
`m = n / 2 - k` and `m' = n / 2 - l` along the z axis. -/
lemma toMatrix_homogeneousPolynomialRepresentation_rotation_one_apply (n : ℕ)
    (l k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n (rotation 1)) l k =
      if (l : ℕ) + 1 = k then
        -(1 / 2 : ℂ) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else if (k : ℕ) + 1 = l then
        (1 / 2 : ℂ) * √((n / 2 : ℝ) * (n / 2 + 1) - (n / 2 - k) * (n / 2 - l))
      else 0 := by
  rw [toMatrix_homogeneousPolynomialRepresentation_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_one, div_mul_eq_mul_div]
  split_ifs with h <;> first | (subst h; omega) | ring

/-- The matrix of the rotation generator about the z axis in the orthonormal basis of spin states of
the spin `n / 2` representation is diagonal. Its entry for the basis vector with index `k` is
`-(I * (n / 2 - k))`. Here `I` is the imaginary unit and `n / 2 - k` is the spin component of this
basis vector along the z axis. -/
lemma toMatrix_homogeneousPolynomialRepresentation_rotation_two_apply (n : ℕ)
    (l k : Fin (n + 1)) :
    LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n (rotation 2)) l k =
      if l = k then -(I * (n / 2 - k)) else 0 := by
  rw [toMatrix_homogeneousPolynomialRepresentation_apply]
  simp [leftHandedWeylRepresentation_rotation, pauliMatrix_inr_two]
  split_ifs <;> ring

/-- The matrices of the three rotation generators in the orthonormal basis of spin states of the
spin `n / 2` representation are anti-Hermitian. Each has minus itself as its conjugate transpose.
This is the infinitesimal form of the unitarity of the lifted rotations in this basis,
`Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup`. -/
lemma conjTranspose_toMatrix_homogeneousPolynomialRepresentation_rotation (n : ℕ) (i : Fin 3) :
    (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n (rotation i)))ᴴ =
      -LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n (rotation i)) := by
  ext l k
  rw [conjTranspose_apply, Matrix.neg_apply]
  match i with
  | 0 =>
    rw [toMatrix_homogeneousPolynomialRepresentation_rotation_zero_apply,
      toMatrix_homogeneousPolynomialRepresentation_rotation_zero_apply, mul_comm (_ - (k : ℝ))]
    split_ifs <;> (try omega) <;> simp [Complex.ext_iff]
    ring
  | 1 =>
    rw [toMatrix_homogeneousPolynomialRepresentation_rotation_one_apply,
      toMatrix_homogeneousPolynomialRepresentation_rotation_one_apply, mul_comm (_ - (k : ℝ))]
    split_ifs <;> (try omega) <;> simp
  | 2 =>
    rw [toMatrix_homogeneousPolynomialRepresentation_rotation_two_apply,
      toMatrix_homogeneousPolynomialRepresentation_rotation_two_apply]
    rcases eq_or_ne l k with rfl | h
    · simp
    · simp [h, Ne.symm h]

/-- The spin matrices of a particle of spin `n / 2` are Hermitian. They are the imaginary unit `I`
times the matrices of the rotation generators about the three coordinate axes, in the orthonormal
basis of spin states. As Hermitian matrices they are the observables for the spin components along
these axes. -/
lemma isHermitian_I_smul_toMatrix_homogeneousPolynomialRepresentation_rotation (n : ℕ)
    (i : Fin 3) :
    (I • LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
      (homogeneousPolynomialRepresentation n (rotation i))).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul,
    conjTranspose_toMatrix_homogeneousPolynomialRepresentation_rotation, smul_neg, ← neg_smul]
  simp

end lorentzAlgebra
