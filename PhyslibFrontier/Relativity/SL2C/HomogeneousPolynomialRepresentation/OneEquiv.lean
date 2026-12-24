/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.Basic
/-!

# Spin one-half as linear polynomials

## i. Overview

The spin `n / 2` representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` acts on the
homogeneous polynomials of degree `n` in two variables `X 0` and `X 1`. For `n = 1` these are the
linear polynomials `∑ i, ψ.val i • X i`. Their two coefficients are the two components
`ψ.val 0` and `ψ.val 1` of a left-handed Weyl spinor `ψ`.

In this module we show that the spin one-half representation is Physlib's left-handed Weyl
representation `Fermion.LeftHandedWeyl.rep`, the fundamental representation `ψ ↦ A ψ` of
`SL(2, ℂ)`. The equivalence sends the left-handed Weyl spinor `ψ` to the linear polynomial
`∑ i, ψ.val i • X i`. It sends the spinor basis vector `basis i` to the variable `X i`. So the
spin-up spinor `basis 0` is `X 0`, of spin component `1 / 2` along the z axis. The spin-down
spinor `basis 1` is `X 1`, of spin component `-1 / 2`.

This links the spin `n / 2` representations to the spinors already in Physlib. The polynomial of
degree `n` is the totally symmetric product of `n` such left-handed Weyl spinors.

## ii. Key results

- `Lorentz.SL2C.homogeneousPolynomialRepresentationOneEquiv` : the equivalence of the left-handed
  Weyl representation with the spin one-half representation on linear polynomials.
- `Lorentz.SL2C.coe_homogeneousPolynomialRepresentationOneEquiv_apply` : it sends the spinor `ψ`
  to the polynomial `∑ i, ψ.val i • X i`.
- `Lorentz.SL2C.homogeneousPolynomialRepresentationOneEquiv_rep_apply` : it intertwines the two
  actions of `SL(2, ℂ)`.

## iii. Table of contents

- A. The equivalence with left-handed Weyl spinors

## iv. References

* Wikipedia, Representation theory of SU(2), section Action on polynomials, the realization of
  the spin `n / 2` representations on homogeneous polynomials of degree `n` in two variables.
  It substitutes `U⁻¹ z` for the variables `z` instead, which gives an equivalent representation.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial Fermion

/-!

## A. The equivalence with left-handed Weyl spinors

-/

/-- The equivalence of Physlib's left-handed Weyl representation `ψ ↦ A ψ` with the spin one-half
representation of `SL(2, ℂ)` on the linear polynomials in `X 0` and `X 1`. It sends the spinor
basis vector `basis i` to the variable `X i`. The variables `X 0` and `X 1` form a basis of the
linear polynomials. -/
noncomputable def homogeneousPolynomialRepresentationOneEquiv :
    LeftHandedWeyl.rep.Equiv (homogeneousPolynomialRepresentation 1) :=
  Representation.Equiv.mk
    (LeftHandedWeyl.basis.equiv ((Module.Basis.span (linearIndependent_X (Fin 2) ℂ)).map
      (LinearEquiv.ofEq _ _ homogeneousSubmodule_one_eq_span_X.symm)) (Equiv.refl _))
    fun A => LeftHandedWeyl.basis.ext fun i => by
      refine Subtype.ext ?_
      simp [LeftHandedWeyl.rep_apply_basis, Module.Basis.span_apply,
        coe_homogeneousPolynomialRepresentation_apply]

/-- The equivalence sends the spinor basis vector `basis i` to the variable `X i`. So the spin-up
spinor `basis 0` is `X 0`, and the spin-down spinor `basis 1` is `X 1`. -/
@[simp]
lemma homogeneousPolynomialRepresentationOneEquiv_basis (i : Fin 2) :
    homogeneousPolynomialRepresentationOneEquiv (LeftHandedWeyl.basis i) =
      ⟨X i, isHomogeneous_X ℂ i⟩ := by
  refine Subtype.ext ?_
  simp [homogeneousPolynomialRepresentationOneEquiv]

/-- The equivalence sends the left-handed Weyl spinor `ψ` to the linear polynomial
`∑ i, ψ.val i • X i`, whose coefficients are the components of `ψ`. -/
lemma coe_homogeneousPolynomialRepresentationOneEquiv_apply (ψ : LeftHandedWeyl) :
    (homogeneousPolynomialRepresentationOneEquiv ψ : MvPolynomial (Fin 2) ℂ) =
      ∑ i, ψ.val i • X i := by
  conv_lhs => rw [LeftHandedWeyl.eq_sum_basis ψ]
  simp

/-- The equivalence intertwines the two actions of `SL(2, ℂ)`. Acting with the matrix `A` on the
left-handed Weyl spinor `ψ`, and then passing to the polynomial, is the same as passing to the
polynomial and then acting with `A` by the linear substitution of the variables. -/
lemma homogeneousPolynomialRepresentationOneEquiv_rep_apply (A : SL(2, ℂ)) (ψ : LeftHandedWeyl) :
    homogeneousPolynomialRepresentationOneEquiv (LeftHandedWeyl.rep A ψ) =
      homogeneousPolynomialRepresentation 1 A (homogeneousPolynomialRepresentationOneEquiv ψ) :=
  Representation.IntertwiningMap.isIntertwining _ _
    homogeneousPolynomialRepresentationOneEquiv.toIntertwiningMap A ψ

end SL2C

end Lorentz
