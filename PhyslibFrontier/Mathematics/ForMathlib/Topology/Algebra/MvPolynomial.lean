/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Ring.Basic
/-!

# Continuity of the coefficients of a substituted polynomial

## i. Overview

Substituting polynomials `f i` for the variables `X i` of a polynomial `p` gives the polynomial
`aeval f p`. Its coefficients are sums of products of the coefficients of the `f i`. So when the
polynomials `f t i` depend on a parameter `t` and each of their coefficients is continuous in
`t`, every coefficient of `aeval (f t) p` is continuous in `t` too. An example is a linear change
of variables `X i ↦ ∑ j, A j i • X j`, whose coefficients are the entries of the matrix `A`.

## ii. Key results

- `MvPolynomial.continuous_coeff_aeval` : the coefficients of `aeval (f t) p` are continuous in
  `t`.

## iii. Table of contents

- A. Continuity of the coefficients

## iv. References

* Wikipedia, Polynomial, section Operations, subsection Composition, substituting polynomials for
  the variables of a polynomial. <https://en.wikipedia.org/wiki/Polynomial#Composition>. [ref: wikipedia_polynomial]

-/

@[expose] public section

namespace MvPolynomial

/-!

## A. Continuity of the coefficients

-/

variable {T R σ τ : Type*} [TopologicalSpace T] [CommSemiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R]

/-- If the coefficients of the polynomials `f t i` depend continuously on `t`, then so does every
coefficient of the polynomial `aeval (f t) p`, obtained from `p` by substituting `f t i` for the
variable `X i`. -/
lemma continuous_coeff_aeval {f : T → σ → MvPolynomial τ R}
    (hf : ∀ i s, Continuous fun t => (f t i).coeff s) (p : MvPolynomial σ R) (s : τ →₀ ℕ) :
    Continuous fun t => (aeval (f t) p).coeff s := by
  classical
  induction p using MvPolynomial.induction_on generalizing s with
  | C a => simpa only [aeval_C, algebraMap_eq] using continuous_const
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add]
    exact (hp s).add (hq s)
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hp x.1).mul (hf i x.2)

end MvPolynomial
