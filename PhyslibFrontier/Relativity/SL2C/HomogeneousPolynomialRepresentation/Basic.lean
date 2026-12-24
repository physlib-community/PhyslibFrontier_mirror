/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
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
index.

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

The action of the massless little group on these polynomials is in the module
`HomogeneousPolynomialRepresentation.HelicityRep`. The equivalence with Physlib's left-handed Weyl
spinors for `n = 1` is in the module `HomogeneousPolynomialRepresentation.OneEquiv`.

## ii. Key results

- `Lorentz.SL2C.homogeneousPolynomialRepresentation` : the spin `n / 2` representation of
  `SL(2, ℂ)` on the homogeneous polynomials of degree `n` in two variables.
- `Lorentz.SL2C.coe_homogeneousPolynomialRepresentation_X_pow_mul_X_pow` : its action on a
  monomial.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_zero_apply` : spin zero is the trivial
  representation.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_neg_one_apply` : the matrix `-1` acts by
  `(-1) ^ n`.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_X_pow_mul_X_pow` : the
  monomials are the states of definite spin along the z axis.
- `Lorentz.SL2C.homogeneousPolynomialRepresentation_rotationAxis_two_pi_apply` : the rotation by
  `2 π` about any of the three coordinate axes acts by `(-1) ^ n`.

## iii. Table of contents

- A. The spin `n / 2` representation
- B. Spin zero and the matrix `-1`
- C. Rotations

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

end SL2C

end Lorentz
