/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.RingTheory.MvPolynomial.Homogeneous
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
/-!

# The spin `n / 2` representations of `SL(2, ℂ)`

## i. Overview

A massive particle of spin `j` has `2 j + 1` spin states. In its rest frame they form a
representation of `SU(2)`, the lifted little group of the rest momentum. The spin `j`
representation of `SU(2)` is the restriction of a representation of all of `SL(2, ℂ)`, the double
cover of the restricted Lorentz group. In this module we build these representations of
`SL(2, ℂ)` for every spin, in the standard way.

A left-handed Weyl spinor `ψ` has two components `ψ.val 0` and `ψ.val 1`. An `SL(2, ℂ)` matrix
`A` sends it to `A ψ`. A totally symmetric spinor with `n` left-handed indices has `n + 1`
independent components. It is the same as a homogeneous polynomial of degree `n` in two variables
`X 0` and `X 1`: the coefficient of the monomial `X 0 ^ a * X 1 ^ b`, with `a + b = n`, is the
component with `a` indices equal to `0` and `b` indices equal to `1`. The matrix `A` acts by the
linear substitution `X i ↦ ∑ k, A.1 k i • X k`. On the polynomials of degree one this is the
action `ψ ↦ A ψ` on Weyl spinors. In general it is the product of `n` such actions, one for each
index. For example, a polynomial of degree two can be written `∑ i, ∑ j, N i j • (X i * X j)` with
a two by two matrix `N` of components. The matrix `A` changes `N` to `A.1 * N * A.1ᵀ`, the
transformation law of a spinor with two indices.

This is `Lorentz.SL2C.homogeneousPolynomialRepresentation n`, on Mathlib's homogeneous
polynomials `MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n`. It is the `(n / 2, 0)`
representation of the Lorentz group, and has spin `j = n / 2`.

We check that it has the expected physics:

- the monomial `X 0 ^ a * X 1 ^ b` is a state of definite spin along the z axis. The lifted rotation
  by `θ` about the z axis multiplies it by `exp(((b - a) θ / 2) I)`, with `I` the imaginary unit. In
  the usual convention a state of spin component `m` picks up `exp(-I m θ)`, so here
  `m = (a - b) / 2`. It runs over `-j, -j + 1, …, j`;
- the matrix `-1`, the lift of the rotation by `2 π`, acts by `(-1) ^ n`. So the states of integer
  spin come back to themselves after a full turn. The states of half-integer spin change sign;
- for `n = 0` it is the trivial representation, spin zero.

The monomials `X 0 ^ (n - k) * X 1 ^ k`, for `k = 0, 1, …, n`, form the basis
`MvPolynomial.homogeneousSubmoduleFinTwoBasis ℂ n` of the representation space. So a spin
`j = n / 2` particle at rest has `n + 1 = 2 j + 1` independent spin states. The basis vector with
index `k` has spin component `n / 2 - k` along the z axis, which runs from `j` down to `-j`. In
this basis the rotations about the z axis are diagonal matrices of phases. The `n + 1` spin
components are all different. So the states of a given spin component `n / 2 - k` are exactly the
multiples of the basis vector with index `k`: each spin component occurs once.

A matrix `A` sends the state of spin component `j` along the z axis, the basis vector `X 0 ^ n`,
to a superposition of the spin states with binomial amplitudes. Every spin component occurs when
the entries `A.1 0 0` and `A.1 1 0` are nonzero. This holds for the rotation by `π / 2` about the
y axis.

The irreducibility of the representation under rotations is in the module
`HomogeneousPolynomialRepresentation.Irreducible`. The action of the massless little group on
these polynomials is in the module `HomogeneousPolynomialRepresentation.HelicityRep`. The
equivalence with Physlib's left-handed Weyl spinors for `n = 1` is in the module
`HomogeneousPolynomialRepresentation.OneEquiv`.
The orthonormal basis of spin states, in which rotations act by unitary matrices, is in the module
`HomogeneousPolynomialRepresentation.SpinStateBasis`. The infinitesimal version, the
representation of the Lorentz algebra on the same polynomials by first-order differential
operators, is `lorentzAlgebra.homogeneousPolynomialRepresentation` in
`PhyslibFrontier/Relativity/LorentzAlgebra/HomogeneousPolynomialRepresentation/Basic.lean`.
There the square of the Pauli–Lubanski vector gives spin `n / 2`.

## ii. Key results

- `Lorentz.SL2C.homogeneousPolynomialRepresentation` : the spin `n / 2` representation of
  `SL(2, ℂ)` on the homogeneous polynomials of degree `n` in two variables.
- `Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_X_pow_mul_X_pow` : its action on a
  monomial.
- `Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_two_of_eq_sum_smul_X_mul_X` : on the
  polynomials of degree two, the matrix `A` acts on the matrix of coefficients `N` by
  `A.1 * N * A.1ᵀ`.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_zero_apply` : spin zero is the trivial
  representation.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_neg_one_apply` : the matrix `-1` acts by
  `(-1) ^ n`.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_X_pow_mul_X_pow` : the
  monomials are the states of definite spin along the z axis.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_pi_apply` : the rotation by
  `2 π` about any of the three coordinate axes acts by `(-1) ^ n`.
- `Lorentz.SL2C.toMatrix_homogeneousPolynomialRepresentation_rotationAxis_two` : the rotations
  about the z axis are diagonal in the basis of monomials.
- `homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_rotationAxis_two` :
  the rotations about the z axis multiply each coordinate of a state by its phase (in the
  namespace `Lorentz.SL2C`, like the other key results).
- `Lorentz.SL2C.forall_homogeneousPolynomialRepresentation_rotationAxis_two_apply_eq_smul_iff` :
  the states of spin component `n / 2 - k` are the multiples of the basis vector with index `k`.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_homogeneousSubmoduleFinTwoBasis_zero` : the
  state of spin component `n / 2` transformed by any matrix, with binomial amplitudes.
- `homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply_zero` : the
  amplitude of a transformed basis vector on the state of spin component `n / 2` (in the
  namespace `Lorentz.SL2C`).

## iii. Table of contents

- A. The spin `n / 2` representation
- B. Spin zero and the matrix `-1`
- C. Rotations
- D. The basis of spin states along the z axis
- E. Transforming the spin states

## iv. References

* Wikipedia, Representation theory of SU(2), section Action on polynomials, the realization of
  the spin `n / 2` representations on homogeneous polynomials of degree `n` in two variables.
  It substitutes `U⁻¹ z` for the variables `z` instead, which gives an equivalent representation.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial
open scoped Matrix

/-!

## A. The spin `n / 2` representation

-/

/-- The spin `n / 2` representation of `SL(2, ℂ)`, the `(n / 2, 0)` representation of the Lorentz
group. It acts on the homogeneous polynomials of degree `n` in the two variables `X 0` and `X 1`,
the totally symmetric spinors with `n` left-handed indices. The matrix `A` acts by the linear
substitution `X i ↦ ∑ k, A.1 k i • X k`. For `n = 1` this is the action `ψ ↦ A ψ` on left-handed
Weyl spinors. -/
noncomputable def homogeneousPolynomialRepresentation (n : ℕ) :
    Representation ℂ SL(2, ℂ) (homogeneousSubmodule (Fin 2) ℂ n) where
  toFun A := (aeval fun i => ∑ k, A.1 k i • (X k : MvPolynomial (Fin 2) ℂ)).toLinearMap.restrict
    fun f hf => by
      simpa only [one_mul, mem_homogeneousSubmodule, AlgHom.toLinearMap_apply] using
        ((mem_homogeneousSubmodule _ _).1 hf).aeval _ fun i =>
          (homogeneousSubmodule (Fin 2) ℂ 1).sum_mem fun k _ =>
            Submodule.smul_mem _ _ (isHomogeneous_X ℂ k)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp [Matrix.one_apply, aeval_X_left_apply]
  map_mul' A B := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, mul_apply_eq_comp, AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [Matrix.mul_apply, smul_smul, Fin.sum_univ_two]
    module

/-- The matrix `A` acts on a homogeneous polynomial by the linear substitution
`X i ↦ ∑ k, A.1 k i • X k` of its two variables. -/
lemma coe_homogeneousPolynomialRepresentation_apply (n : ℕ) (A : SL(2, ℂ))
    (f : homogeneousSubmodule (Fin 2) ℂ n) :
    (homogeneousPolynomialRepresentation n A f : MvPolynomial (Fin 2) ℂ) =
      aeval (fun i => ∑ k, A.1 k i • (X k : MvPolynomial (Fin 2) ℂ)) (f : MvPolynomial (Fin 2) ℂ) :=
  rfl

/-- The matrix `A` sends the monomial `X 0 ^ a * X 1 ^ b` of degree `a + b` to
`(A.1 0 0 • X 0 + A.1 1 0 • X 1) ^ a * (A.1 0 1 • X 0 + A.1 1 1 • X 1) ^ b`. This is the
transformation of the spinor component with `a` indices equal to `0` and `b` indices equal to
`1`. -/
lemma coe_homogeneousPolynomialRepresentation_X_pow_mul_X_pow (a b : ℕ) (A : SL(2, ℂ)) :
    (homogeneousPolynomialRepresentation (a + b) A
        ⟨X 0 ^ a * X 1 ^ b, (isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)⟩ :
        MvPolynomial (Fin 2) ℂ) =
      (A.1 0 0 • X 0 + A.1 1 0 • X 1) ^ a * (A.1 0 1 • X 0 + A.1 1 1 • X 1) ^ b := by
  rw [coe_homogeneousPolynomialRepresentation_apply, map_mul, map_pow, map_pow, aeval_X, aeval_X,
    Fin.sum_univ_two, Fin.sum_univ_two]

/-- The matrix `A` sends the polynomial `∑ i, ∑ j, N i j • (X i * X j)` of a spinor with two
left-handed indices to the polynomial of the spinor with components `A.1 * N * A.1ᵀ`. -/
lemma coe_homogeneousPolynomialRepresentation_two_of_eq_sum_smul_X_mul_X (A : SL(2, ℂ))
    (N : Matrix (Fin 2) (Fin 2) ℂ) (f : homogeneousSubmodule (Fin 2) ℂ 2)
    (hf : (f : MvPolynomial (Fin 2) ℂ) = ∑ i, ∑ j, N i j • (X i * X j)) :
    (homogeneousPolynomialRepresentation 2 A f : MvPolynomial (Fin 2) ℂ) =
      ∑ i, ∑ j, (A.1 * N * A.1ᵀ) i j • (X i * X j) := by
  rw [coe_homogeneousPolynomialRepresentation_apply, hf]
  simp only [smul_eq_C_mul, map_mul, aeval_X, aeval_C, algebraMap_eq, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.transpose_apply, map_add]
  ring

/-!

## B. Spin zero and the matrix `-1`

-/

/-- For `n = 0` the representation is trivial: every matrix fixes the constant polynomials. This
is spin zero. -/
lemma homogeneousPolynomialRepresentation_zero_apply (A : SL(2, ℂ))
    (f : homogeneousSubmodule (Fin 2) ℂ 0) :
    homogeneousPolynomialRepresentation 0 A f = f := by
  refine Subtype.ext ?_
  have hf : (f : MvPolynomial (Fin 2) ℂ) = C ((f : MvPolynomial (Fin 2) ℂ).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 f.2)
  rw [coe_homogeneousPolynomialRepresentation_apply, hf, aeval_C, algebraMap_eq]

/-- The matrix `-1` acts by the sign `(-1) ^ n`. It lifts the identity of the Lorentz group, and is
the lift of the rotation by `2 π`. So it fixes the states of integer spin `n / 2` and changes
the sign of the states of half-integer spin. -/
lemma homogeneousPolynomialRepresentation_neg_one_apply (n : ℕ)
    (f : homogeneousSubmodule (Fin 2) ℂ n) :
    homogeneousPolynomialRepresentation n (-1) f = (-1 : ℂ) ^ n • f := by
  refine Subtype.ext ?_
  have h : (fun i => ∑ k, (-1 : SL(2, ℂ)).1 k i • (X k : MvPolynomial (Fin 2) ℂ)) =
      (-1 : ℂ) • X := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  rw [coe_homogeneousPolynomialRepresentation_apply, h, f.2.aeval_smul, aeval_X_left_apply,
    Submodule.coe_smul]

/-!

## C. Rotations

-/

/-- The monomial `X 0 ^ a * X 1 ^ b` is a state of definite spin along the z axis. The lifted
rotation by the angle `θ` about the z axis multiplies it by the phase `exp(((b - a) θ / 2) I)`.
Here `I` is the imaginary unit. A state of spin component `m` along the z axis picks up
`exp(-I m θ)`, so the spin component of this monomial is `(a - b) / 2`. -/
lemma homogeneousPolynomialRepresentation_rotationAxis_two_X_pow_mul_X_pow (a b : ℕ) (θ : ℝ) :
    homogeneousPolynomialRepresentation (a + b) (rotationAxis 2 θ)
        ⟨X 0 ^ a * X 1 ^ b, (isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)⟩ =
      Complex.exp (((b - a) * θ / 2 : ℝ) * Complex.I) •
        ⟨X 0 ^ a * X 1 ^ b, (isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)⟩ := by
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_X_pow_mul_X_pow, coe_rotationAxis_two_zero_zero,
    coe_rotationAxis_two_one_zero, coe_rotationAxis_two_zero_one, coe_rotationAxis_two_one_one,
    zero_smul, add_zero, zero_smul, zero_add, smul_pow, smul_pow, smul_mul_smul_comm,
    Submodule.coe_smul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The lifted rotation by `2 π` about the coordinate axis `i` acts by the sign `(-1) ^ n`. The
states of integer spin `n / 2` come back to themselves after a full turn. The states of
half-integer spin change sign. -/
lemma homogeneousPolynomialRepresentation_rotationAxis_two_pi_apply (n : ℕ) (i : Fin 3)
    (f : homogeneousSubmodule (Fin 2) ℂ n) :
    homogeneousPolynomialRepresentation n (rotationAxis i (2 * Real.pi)) f = (-1 : ℂ) ^ n • f := by
  rw [rotationAxis_two_pi, homogeneousPolynomialRepresentation_neg_one_apply]

/-!

## D. The basis of spin states along the z axis

-/

/-- The basis of monomials consists of states of definite spin along the z axis. The lifted
rotation by the angle `θ` about the z axis multiplies the basis vector with index `k`, the monomial
`X 0 ^ (n - k) * X 1 ^ k`, by the phase `exp(((2 k - n) θ / 2) I)`. Here `I` is the imaginary
unit. A state of spin component `m` along the z axis picks up `exp(-I m θ)`. So this basis vector
has spin component `n / 2 - k`. -/
lemma homogeneousPolynomialRepresentation_rotationAxis_two_homogeneousSubmoduleFinTwoBasis
    (n : ℕ) (θ : ℝ) (k : Fin (n + 1)) :
    homogeneousPolynomialRepresentation n (rotationAxis 2 θ)
        (homogeneousSubmoduleFinTwoBasis ℂ n k) =
      Complex.exp (((2 * k - n) * θ / 2 : ℝ) * Complex.I) •
        homogeneousSubmoduleFinTwoBasis ℂ n k := by
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_apply, Submodule.coe_smul,
    coe_homogeneousSubmoduleFinTwoBasis, map_mul, map_pow, map_pow, aeval_X, aeval_X,
    Fin.sum_univ_two, Fin.sum_univ_two, coe_rotationAxis_two_zero_zero,
    coe_rotationAxis_two_one_zero, coe_rotationAxis_two_zero_one, coe_rotationAxis_two_one_one,
    zero_smul, add_zero, zero_smul, zero_add, smul_pow, smul_pow, smul_mul_smul_comm,
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 2
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]
  push_cast
  ring

/-- In the basis of monomials, the lifted rotation by the angle `θ` about the z axis is the
diagonal matrix of the phases `exp(((2 k - n) θ / 2) I)`, for `k = 0, 1, …, n`. Here `I` is the
imaginary unit. -/
lemma toMatrix_homogeneousPolynomialRepresentation_rotationAxis_two (n : ℕ) (θ : ℝ) :
    LinearMap.toMatrix (homogeneousSubmoduleFinTwoBasis ℂ n) (homogeneousSubmoduleFinTwoBasis ℂ n)
      (homogeneousPolynomialRepresentation n (rotationAxis 2 θ)) =
      Matrix.diagonal fun k : Fin (n + 1) =>
        Complex.exp (((2 * k - n) * θ / 2 : ℝ) * Complex.I) := by
  ext k l
  rw [LinearMap.toMatrix_apply,
    homogeneousPolynomialRepresentation_rotationAxis_two_homogeneousSubmoduleFinTwoBasis,
    map_smul, Module.Basis.repr_self]
  rcases eq_or_ne l k with rfl | h
  · simp
  · simp [h.symm]

/-- The lifted rotation by the angle `θ` about the z axis multiplies the coordinate of a state
along the basis vector with index `l` by the phase `exp(((2 l - n) θ / 2) I)`. Here `I` is the
imaginary unit. The coordinates are those in the basis of monomials. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_rotationAxis_two
    (n : ℕ) (θ : ℝ) (f : homogeneousSubmodule (Fin 2) ℂ n) (l : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis ℂ n).repr
        (homogeneousPolynomialRepresentation n (rotationAxis 2 θ) f) l =
      Complex.exp (((2 * l - n) * θ / 2 : ℝ) * Complex.I) *
        (homogeneousSubmoduleFinTwoBasis ℂ n).repr f l := by
  rw [← LinearMap.toMatrix_mulVec_repr (homogeneousSubmoduleFinTwoBasis ℂ n)
      (homogeneousSubmoduleFinTwoBasis ℂ n),
    toMatrix_homogeneousPolynomialRepresentation_rotationAxis_two, Matrix.mulVec_diagonal]

/-- The lifted rotation about the z axis by the angle `π / (l - k)` tells the spin components
`n / 2 - k` and `n / 2 - l` apart. Here `k ≠ l` are two indices of the basis of monomials. This
rotation multiplies the coordinate along the basis vector with index `l` by minus the phase of the
basis vector with index `k`. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_rotationAxis_two_pi_div
    (n : ℕ) {k l : Fin (n + 1)} (hkl : k ≠ l) (f : homogeneousSubmodule (Fin 2) ℂ n) :
    (homogeneousSubmoduleFinTwoBasis ℂ n).repr
        (homogeneousPolynomialRepresentation n (rotationAxis 2 (Real.pi / (l - k))) f) l =
      -Complex.exp (((2 * k - n) * (Real.pi / (l - k)) / 2 : ℝ) * Complex.I) *
        (homogeneousSubmoduleFinTwoBasis ℂ n).repr f l := by
  have hlk : ((l : ℝ) - k) ≠ 0 := by
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h => hkl (Fin.ext h).symm
  have hphase : ((2 * (l : ℕ) - n) * (Real.pi / (l - k)) / 2 : ℝ) =
      (2 * (k : ℕ) - n) * (Real.pi / (l - k)) / 2 + Real.pi := by
    field_simp
    ring
  rw [homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_rotationAxis_two,
    hphase, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- The states of spin component `n / 2 - k` along the z axis are the multiples of the basis
vector with index `k`, the monomial `X 0 ^ (n - k) * X 1 ^ k`. A state has this spin component
when the lifted rotation by every angle `θ` about the z axis multiplies it by the phase
`exp(((2 k - n) θ / 2) I)`. Here `I` is the imaginary unit. Each spin component occurs only once,
since the phases of two different spin components differ at some angle. -/
lemma forall_homogeneousPolynomialRepresentation_rotationAxis_two_apply_eq_smul_iff (n : ℕ)
    (k : Fin (n + 1)) (f : homogeneousSubmodule (Fin 2) ℂ n) :
    (∀ θ : ℝ, homogeneousPolynomialRepresentation n (rotationAxis 2 θ) f =
      Complex.exp (((2 * k - n) * θ / 2 : ℝ) * Complex.I) • f) ↔
      ∃ a : ℂ, f = a • homogeneousSubmoduleFinTwoBasis ℂ n k := by
  let b := homogeneousSubmoduleFinTwoBasis ℂ n
  constructor
  · intro h
    refine ⟨b.repr f k, ?_⟩
    have hl : ∀ l, l ≠ k → b.repr f l = 0 := by
      intro l hlk
      have h1 :=
        homogeneousSubmoduleFinTwoBasis_repr_rotationAxis_two_pi_div
          n (Ne.symm hlk) f
      rw [h, map_smul, smul_apply, smul_eq_mul] at h1
      have hne := Complex.exp_ne_zero (((2 * (k : ℕ) - n) * (Real.pi / (l - k)) / 2 : ℝ) *
        Complex.I)
      have h3 : (2 : ℂ) * Complex.exp (((2 * (k : ℕ) - n) * (Real.pi / (l - k)) / 2 : ℝ) *
          Complex.I) * b.repr f l = 0 := by linear_combination h1
      simpa [hne] using h3
    conv_lhs => rw [← b.sum_repr f]
    exact Finset.sum_eq_single k (fun l _ hlk => by rw [hl l hlk, zero_smul])
      (fun hk => absurd (Finset.mem_univ k) hk)
  · rintro ⟨a, rfl⟩ θ
    rw [map_smul,
      homogeneousPolynomialRepresentation_rotationAxis_two_homogeneousSubmoduleFinTwoBasis,
      smul_comm]

/-!

## E. Transforming the spin states

-/

/-- The matrix `A` sends the state of spin component `n / 2` along the z axis, the basis vector
`X 0 ^ n`, to a superposition of the spin states. Its amplitude on the basis vector with index `l`
is `choose n l * (A.1 0 0) ^ (n - l) * (A.1 1 0) ^ l`, by the binomial theorem. When both entries
`A.1 0 0` and `A.1 1 0` are nonzero, every spin component occurs. -/
lemma homogeneousPolynomialRepresentation_homogeneousSubmoduleFinTwoBasis_zero (n : ℕ)
    (A : SL(2, ℂ)) :
    homogeneousPolynomialRepresentation n A (homogeneousSubmoduleFinTwoBasis ℂ n 0) =
      ∑ l : Fin (n + 1), ((n.choose l : ℂ) * A.1 0 0 ^ (n - l) * A.1 1 0 ^ (l : ℕ)) •
        homogeneousSubmoduleFinTwoBasis ℂ n l := by
  refine Subtype.ext ?_
  rw [coe_homogeneousPolynomialRepresentation_apply, coe_homogeneousSubmoduleFinTwoBasis,
    Submodule.coe_sum]
  simp only [Submodule.coe_smul, coe_homogeneousSubmoduleFinTwoBasis, Fin.val_zero,
    Nat.sub_zero, pow_zero, mul_one, map_pow, aeval_X, Fin.sum_univ_two]
  rw [add_comm, add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_eq_C_mul, mul_pow, map_mul, map_pow, map_natCast]
  ring

/-- The matrix `A` sends the basis vector with index `k`, the monomial `X 0 ^ (n - k) * X 1 ^ k`,
to a state whose amplitude on the state of spin component `n / 2` along the z axis is
`(A.1 0 0) ^ (n - k) * (A.1 0 1) ^ k`. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_homogeneousPolynomialRepresentation_apply_zero
    (n : ℕ) (A : SL(2, ℂ)) (k : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis ℂ n).repr
        (homogeneousPolynomialRepresentation n A (homogeneousSubmoduleFinTwoBasis ℂ n k)) 0 =
      A.1 0 0 ^ (n - k) * A.1 0 1 ^ (k : ℕ) := by
  rw [homogeneousSubmoduleFinTwoBasis_repr_apply_zero_eq_eval,
    coe_homogeneousPolynomialRepresentation_apply, coe_homogeneousSubmoduleFinTwoBasis]
  simp [Fin.sum_univ_two]

end SL2C

end Lorentz
