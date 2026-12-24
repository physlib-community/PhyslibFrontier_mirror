/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-!

# Homogeneous polynomials in two variables

## i. Overview

A homogeneous polynomial of degree `n` in the two variables `X 0` and `X 1` is a linear
combination of the `n + 1` monomials `X 0 ^ (n - k) * X 1 ^ k`, for `k = 0, 1, …, n`. These
monomials are linearly independent. So they form a basis of the homogeneous polynomials of
degree `n`, which therefore have dimension `n + 1` over a field. The coordinates of a polynomial
in this basis are its coefficients. Its coordinate along `X 0 ^ n` is also its value at the point
`(1, 0)`.

The operator `f ↦ X 0 * pderiv 1 f` keeps the degree. It sends the basis monomial with index `k`
to `k` times the basis monomial with index `k - 1`. Likewise `f ↦ X 1 * pderiv 0 f` sends it to
`n - k` times the basis monomial with index `k + 1`. The operator `f ↦ X i * pderiv i f`
multiplies each basis monomial by its power of `X i`. We state all three through the coefficients.

## ii. Key results

- `MvPolynomial.linearIndependent_X_pow_mul_X_pow` : the monomials `X 0 ^ (n - k) * X 1 ^ k` are
  linearly independent.
- `MvPolynomial.homogeneousSubmodule_fin_two_eq_span_X_pow_mul_X_pow` : they span the homogeneous
  polynomials of degree `n`.
- `MvPolynomial.finrank_homogeneousSubmodule_fin_two` : over a field, these polynomials have
  dimension `n + 1`.
- `MvPolynomial.homogeneousSubmoduleFinTwoBasis` : the basis of monomials, over a commutative
  ring.
- `MvPolynomial.homogeneousSubmoduleFinTwoBasis_repr_apply` : the coordinates are the
  coefficients of the monomials.
- `MvPolynomial.homogeneousSubmoduleFinTwoBasis_repr_apply_zero_eq_eval` : the coordinate along
  `X 0 ^ n` is the value of the polynomial at `(1, 0)`.
- `MvPolynomial.coeff_X_zero_mul_pderiv_one_homogeneousSubmoduleFinTwoBasis` : `X 0 * pderiv 1`
  on the basis monomials.
- `MvPolynomial.coeff_X_one_mul_pderiv_zero_homogeneousSubmoduleFinTwoBasis` : `X 1 * pderiv 0`
  on the basis monomials.
- `MvPolynomial.coeff_X_mul_pderiv_homogeneousSubmoduleFinTwoBasis` : `X i * pderiv i` on the
  basis monomials.

## iii. Table of contents

- A. The monomials of degree `n` in two variables
- B. The basis of monomials
- C. Moving a power from one variable to the other
- D. Counting the powers of a variable

## iv. References

* Wikipedia contributors, Homogeneous polynomial, section Properties (the number of monomials of
  a given degree). <https://en.wikipedia.org/wiki/Homogeneous_polynomial#Properties>.
  [ref: wikipedia_homogeneous_polynomial]

-/

@[expose] public section

namespace MvPolynomial

variable (R : Type*) [CommSemiring R]

/-!

## A. The monomials of degree `n` in two variables

-/

/-- The `n + 1` monomials `X 0 ^ (n - k) * X 1 ^ k` of degree `n` in two variables are linearly
independent. -/
lemma linearIndependent_X_pow_mul_X_pow (n : ℕ) :
    LinearIndependent R
      fun k : Fin (n + 1) => (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : MvPolynomial (Fin 2) R) := by
  have h : (fun k : Fin (n + 1) => (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : MvPolynomial (Fin 2) R)) =
      basisMonomials (Fin 2) R ∘
        fun k : Fin (n + 1) => Finsupp.single 0 (n - k) + Finsupp.single 1 (k : ℕ) := by
    funext k
    simp [X_pow_eq_monomial]
  rw [h]
  refine (basisMonomials (Fin 2) R).linearIndependent.comp _ fun k l hkl => ?_
  simpa [Fin.ext_iff] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) hkl

/-- The homogeneous polynomials of degree `n` in two variables are the linear combinations of the
`n + 1` monomials `X 0 ^ (n - k) * X 1 ^ k`. -/
lemma homogeneousSubmodule_fin_two_eq_span_X_pow_mul_X_pow (n : ℕ) :
    homogeneousSubmodule (Fin 2) R n = Submodule.span R
      (Set.range fun k : Fin (n + 1) => (X 0 ^ (n - k) * X 1 ^ (k : ℕ) :
        MvPolynomial (Fin 2) R)) := by
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have hd' : d = Finsupp.single 0 (n - d 1) + Finsupp.single 1 (d 1) := by
      ext i
      fin_cases i
      · simp
        omega
      · simp
    refine ⟨⟨d 1, by omega⟩, ?_⟩
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← hd', one_mul,
      single_eq_monomial]
  · rintro ⟨k, rfl⟩
    refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 (k : ℕ), ?_, ?_⟩
    · simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    · simp [X_pow_eq_monomial, single_eq_monomial]

/-- Over a field, the homogeneous polynomials of degree `n` in two variables form a vector space
of dimension `n + 1`. -/
lemma finrank_homogeneousSubmodule_fin_two (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 2) K n) = n + 1 := by
  rw [homogeneousSubmodule_fin_two_eq_span_X_pow_mul_X_pow,
    finrank_span_eq_card (linearIndependent_X_pow_mul_X_pow K n), Fintype.card_fin]

/-!

## B. The basis of monomials

-/

variable (S : Type*) [CommRing S]

/-- The basis of the homogeneous polynomials of degree `n` in two variables given by the
monomials. Its vector with index `k = 0, 1, …, n` is `X 0 ^ (n - k) * X 1 ^ k`. -/
noncomputable def homogeneousSubmoduleFinTwoBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) S (homogeneousSubmodule (Fin 2) S n) :=
  (Module.Basis.span (linearIndependent_X_pow_mul_X_pow S n)).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_fin_two_eq_span_X_pow_mul_X_pow S n).symm)

/-- The basis vector with index `k` is the monomial `X 0 ^ (n - k) * X 1 ^ k`. -/
lemma coe_homogeneousSubmoduleFinTwoBasis (n : ℕ) (k : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis S n k : MvPolynomial (Fin 2) S) =
      X 0 ^ (n - k) * X 1 ^ (k : ℕ) := by
  simp [homogeneousSubmoduleFinTwoBasis, Module.Basis.span_apply]

/-- The first basis vector is the monomial `X 0 ^ n`. -/
lemma homogeneousSubmoduleFinTwoBasis_zero (n : ℕ) :
    homogeneousSubmoduleFinTwoBasis S n 0 = ⟨X 0 ^ n, isHomogeneous_X_pow 0 n⟩ := by
  refine Subtype.ext ?_
  rw [coe_homogeneousSubmoduleFinTwoBasis]
  simp

/-- The last basis vector is the monomial `X 1 ^ n`. -/
lemma homogeneousSubmoduleFinTwoBasis_last (n : ℕ) :
    homogeneousSubmoduleFinTwoBasis S n (Fin.last n) = ⟨X 1 ^ n, isHomogeneous_X_pow 1 n⟩ := by
  refine Subtype.ext ?_
  rw [coe_homogeneousSubmoduleFinTwoBasis]
  simp

/-- The coordinate of a homogeneous polynomial of degree `n` along the basis vector with index `k`
is its coefficient of the monomial `X 0 ^ (n - k) * X 1 ^ k`. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_apply (n : ℕ) (f : homogeneousSubmodule (Fin 2) S n)
    (k : Fin (n + 1)) :
    (homogeneousSubmoduleFinTwoBasis S n).repr f k =
      (f : MvPolynomial (Fin 2) S).coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 (k : ℕ)) := by
  conv_rhs => rw [← (homogeneousSubmoduleFinTwoBasis S n).sum_repr f]
  rw [Submodule.coe_sum, coeff_sum, Finset.sum_eq_single k]
  · simp [coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial]
  · intro l _ hl
    have h : Finsupp.single 0 (n - k) + Finsupp.single 1 (k : ℕ) ≠
        Finsupp.single (0 : Fin 2) (n - l) + Finsupp.single 1 (l : ℕ) := fun h =>
      hl (Fin.ext (by simpa using (congrArg (fun d : Fin 2 →₀ ℕ => d 1) h).symm))
    rw [Submodule.coe_smul, coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial,
      X_pow_eq_monomial, monomial_mul_monomial, one_mul, AddMonoidAlgebra.coeff_smul_apply,
      coeff_monomial]
    simp only [h, ↓reduceIte, smul_zero]
  · simp

/-- The coordinate of a homogeneous polynomial of degree `n` along the first basis vector
`X 0 ^ n` is its value at the point `(1, 0)`. All the other monomials vanish there. -/
lemma homogeneousSubmoduleFinTwoBasis_repr_apply_zero_eq_eval (n : ℕ)
    (f : homogeneousSubmodule (Fin 2) S n) :
    (homogeneousSubmoduleFinTwoBasis S n).repr f 0 =
      eval ![1, 0] (f : MvPolynomial (Fin 2) S) := by
  conv_rhs => rw [← (homogeneousSubmoduleFinTwoBasis S n).sum_repr f]
  rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single 0]
  · simp [coe_homogeneousSubmoduleFinTwoBasis]
  · intro l _ hl
    simp [coe_homogeneousSubmoduleFinTwoBasis, Fin.val_ne_zero_iff.mpr hl]
  · simp

/-!

## C. Moving a power from one variable to the other

-/

/-- On the homogeneous polynomials of degree `n` in two variables, the operator
`f ↦ X 0 * pderiv 1 f` sends the basis monomial with index `k` to `k` times the basis monomial with
index `k - 1`. So its coefficient of the basis monomial with index `l` is `k`
if `l + 1 = k`, and zero otherwise. -/
lemma coeff_X_zero_mul_pderiv_one_homogeneousSubmoduleFinTwoBasis (n : ℕ) (k l : Fin (n + 1)) :
    (X 0 * pderiv 1 (homogeneousSubmoduleFinTwoBasis S n k : MvPolynomial (Fin 2) S)).coeff
        (Finsupp.single 0 (n - l) + Finsupp.single 1 (l : ℕ)) =
      if (l : ℕ) + 1 = k then ((k : ℕ) : S) else 0 := by
  rw [coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, pderiv_monomial, X, monomial_mul_monomial, one_mul, one_mul,
    coeff_monomial]
  have hk := k.2
  have hl := l.2
  split_ifs with h' h h
  · simp
  · have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h'
    simp at this
    simp [show (k : ℕ) = 0 by omega]
  · refine absurd ?_ h'
    ext i
    fin_cases i <;> simp <;> omega
  · rfl

/-- On the homogeneous polynomials of degree `n` in two variables, the operator
`f ↦ X 1 * pderiv 0 f` sends the basis monomial with index `k` to `n - k` times the basis monomial
with index `k + 1`. So its coefficient of the basis monomial with index `l` is
`n - k` if `k + 1 = l`, and zero otherwise. -/
lemma coeff_X_one_mul_pderiv_zero_homogeneousSubmoduleFinTwoBasis (n : ℕ) (k l : Fin (n + 1)) :
    (X 1 * pderiv 0 (homogeneousSubmoduleFinTwoBasis S n k : MvPolynomial (Fin 2) S)).coeff
        (Finsupp.single 0 (n - l) + Finsupp.single 1 (l : ℕ)) =
      if (k : ℕ) + 1 = l then ((n - k : ℕ) : S) else 0 := by
  rw [coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, pderiv_monomial, X, monomial_mul_monomial, one_mul, one_mul,
    coeff_monomial]
  have hk := k.2
  have hl := l.2
  split_ifs with h' h h
  · simp
  · have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h'
    simp at this
    simp [show n - (k : ℕ) = 0 by omega]
  · refine absurd ?_ h'
    ext i
    fin_cases i <;> simp <;> omega
  · rfl

/-!

## D. Counting the powers of a variable

-/

/-- On the homogeneous polynomials of degree `n` in two variables, the operator
`f ↦ X i * pderiv i f` multiplies the basis monomial with index `k` by its power of `X i`. This
power is `n - k` for `X 0` and `k` for `X 1`. -/
lemma coeff_X_mul_pderiv_homogeneousSubmoduleFinTwoBasis (n : ℕ) (i : Fin 2) (k l : Fin (n + 1)) :
    (X i * pderiv i (homogeneousSubmoduleFinTwoBasis S n k : MvPolynomial (Fin 2) S)).coeff
        (Finsupp.single 0 (n - l) + Finsupp.single 1 (l : ℕ)) =
      if l = k then ((![n - k, k] i : ℕ) : S) else 0 := by
  have h : Finsupp.single (0 : Fin 2) (n - l) + Finsupp.single 1 (l : ℕ) =
      Finsupp.single 0 (n - k) + Finsupp.single 1 (k : ℕ) ↔ l = k :=
    ⟨fun h => Fin.ext (by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h), fun h => by rw [h]⟩
  rw [coe_homogeneousSubmoduleFinTwoBasis, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, X_mul_pderiv_monomial, AddMonoidAlgebra.coeff_smul_apply,
    coeff_monomial]
  simp only [h]
  fin_cases i <;> simp

end MvPolynomial
