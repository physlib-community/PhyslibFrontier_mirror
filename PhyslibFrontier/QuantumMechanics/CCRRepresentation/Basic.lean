/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.QuantumMechanics.Operators.Uncertainty
/-!

# Hilbert space representations of the canonical commutation relations

## i. Overview

The canonical commutation relations (CCR) of a bosonic system are `[A(x), A(y)] = iω(x, y) 1`.
Here `x` and `y` are vectors of the phase space `V`, and `ω` is its symplectic form. For a particle
in `n` dimensions, `A(q, p) = q·Q + p·P` and these are the relations `[Q_j, P_k] = i δ_jk`.

Field operators with these relations cannot all be bounded, so they cannot be defined on every
state of a Hilbert space. A Hilbert space representation of the CCR therefore comes with a common
domain. This is a dense subspace of states on which every field operator `A(x)` is defined. Every
`A(x)` maps the common domain into itself. Products and commutators of field operators then make
sense on the common domain. For states `u` and `v` in it, the field operators satisfy
- `A(r x + s y) = r A(x) + s A(y)` for real `r`, `s`,
- `⟨A(x) u, v⟩ = ⟨u, A(x) v⟩`,
- `[A(x), A(y)] u = iω(x, y) u`.

The Schrödinger representation on `L²(ℝⁿ)`, whose common domain is the Schwartz functions, is
`CCRRepresentation.schrodingerRepresentation`.

A `CCRSystem` is the same set of relations in an algebra with an adjoint. The representations here
are not of that kind, because the operators on the common domain have no adjoint operation. They are
related to the *-algebra of polynomials in the field operators by
`CCRRepresentation.polynomialRepresentation`.

## ii. Key results

- `CCRRepresentation` : a Hilbert space representation of the CCR for a form `ω`.
- `CCRRepresentation.ext` : representations with the same common domain and field operators are
  equal.
- `CCRRepresentation.commutation_relation_apply` : `A(x) A(y) u - A(y) A(x) u = iω(x, y) u`.
- `CCRRepresentation.fieldOperator` : `A(x)` as an operator on the Hilbert space, defined on the
  common domain.
- `CCRRepresentation.fieldOperator_isSymmetric`, `CCRRepresentation.fieldOperator_isUnbounded` :
  it is symmetric, densely defined and closable.
- `CCRRepresentation.rawCommutatorExpectation_fieldOperator` : the expectation value of
  `[A(x), A(y)]` in a state `u` is `iω(x, y) ‖u‖²`.
- `CCRRepresentation.heisenberg_uncertainty` : Heisenberg's uncertainty relation
  `σ(A(x)) σ(A(y)) ≥ |ω(x, y)| / 2`.

## iii. Table of contents

- A. Hilbert space representations of the CCR
- B. The canonical commutation relations
- C. The field operators on the Hilbert space
- D. The uncertainty relation

## iv. References

* C. J. Fewster, K. Rejzner, Algebraic Quantum Field Theory – an introduction, Section 4.2
  (the free scalar field), https://arxiv.org/pdf/1904.04051#page=15.
  [ref: fewster_rejzner_2019]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 12 (the uncertainty principle).
  [ref: hall2013quantum]
* H. P. Robertson, The Uncertainty Principle, Phys. Rev. 34 (1929), 163–164, p. 163, fourth
  displayed equation, which is unnumbered (the uncertainty relation for any two observables, with
  their commutator on the right). The proof is on p. 164.
  <https://archive.org/details/sim_physical-review_1929-07-01_34_1/page/163>.
  [ref: robertson1929uncertainty]

-/

@[expose] public section

namespace QuantumMechanics

open Complex
open scoped InnerProductSpace

/-!

## A. Hilbert space representations of the CCR

-/

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)
variable? (H : Type*) [QuantumHilbertSpace H] =>
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A Hilbert space representation of the canonical commutation relations for the antisymmetric
form `ω` on the phase space `V`. It consists of a common domain and field operators `A(x)` on it.
The common domain is a dense subspace of the Hilbert space. The field operators are real-linear in
the phase-space vector `x`. They are symmetric, `⟨A(x) u, v⟩ = ⟨u, A(x) v⟩` for all states `u` and
`v` of the common domain. They satisfy `[A(x), A(y)] = iω(x, y) 1` there. -/
structure CCRRepresentation where
  /-- The common domain of the field operators, which each of them maps into itself. -/
  domain : Submodule ℂ H
  /-- The domain is dense in the Hilbert space. -/
  dense_domain' : Dense (domain : Set H)
  /-- The field operator of each phase-space vector, acting on the domain. It is real-linear in
  the phase-space vector. -/
  toLinearMap : V →ₗ[ℝ] Module.End ℂ domain
  /-- Each field operator is symmetric on the domain. -/
  inner_apply_left' : ∀ x (u v : domain),
    ⟪(toLinearMap x u : H), (v : H)⟫_ℂ = ⟪(u : H), (toLinearMap x v : H)⟫_ℂ
  /-- The field operators satisfy the canonical commutation relations on the domain. -/
  commutation_relation' : ∀ x y,
    toLinearMap x * toLinearMap y - toLinearMap y * toLinearMap x = (I * ω x y) • 1

namespace CCRRepresentation

variable {ω H}

omit [CompleteSpace H]

instance : CoeFun (CCRRepresentation ω H) (fun A => V → Module.End ℂ A.domain) :=
  ⟨fun A => A.toLinearMap⟩

/-- Two representations are equal when they have the same common domain and their field operators
act in the same way on it. -/
@[ext]
lemma ext {A B : CCRRepresentation ω H} (hdomain : A.domain = B.domain)
    (happly : ∀ x (u : H) (hA : u ∈ A.domain) (hB : u ∈ B.domain),
      (A x ⟨u, hA⟩ : H) = B x ⟨u, hB⟩) : A = B := by
  cases A
  cases B
  subst hdomain
  congr
  exact LinearMap.ext fun x => LinearMap.ext fun u => Subtype.ext (happly x u u.2 u.2)

variable (A : CCRRepresentation ω H)

/-- The common domain of the field operators is dense in the Hilbert space. -/
lemma dense_domain : Dense (A.domain : Set H) := A.dense_domain'

/-- Each field operator is symmetric, `⟨A(x) u, v⟩ = ⟨u, A(x) v⟩` for all states `u` and `v` of
the common domain. -/
lemma inner_apply_left (x : V) (u v : A.domain) :
    ⟪(A x u : H), (v : H)⟫_ℂ = ⟪(u : H), (A x v : H)⟫_ℂ :=
  A.inner_apply_left' x u v

/-- The field operators are real-linear in the phase-space vector,
`A(r x + s y) = r A(x) + s A(y)` for real `r` and `s`. -/
lemma apply_smul_add_smul (r s : ℝ) (x y : V) :
    A (r • x + s • y) = (r : ℂ) • A x + (s : ℂ) • A y := by
  ext u
  simp [Complex.coe_smul]

/-!

## B. The canonical commutation relations

-/

/-- The canonical commutation relations `[A(x), A(y)] = iω(x, y) 1` on the common domain. -/
lemma commutation_relation (x y : V) : A x * A y - A y * A x = (I * ω x y) • 1 :=
  A.commutation_relation' x y

/-- The canonical commutation relations `A(x) A(y) u - A(y) A(x) u = iω(x, y) u` on a state `u` of
the common domain. -/
lemma commutation_relation_apply (x y : V) (u : A.domain) :
    A x (A y u) - A y (A x u) = (I * ω x y) • u :=
  congrArg (fun T : Module.End ℂ A.domain => T u) (A.commutation_relation x y)

/-!

## C. The field operators on the Hilbert space

-/

/-- The field operator `A(x)` as an operator on the Hilbert space, defined on the common
domain. -/
def fieldOperator (x : V) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.domain.subtype ∘ₗ A x

lemma fieldOperator_domain (x : V) : (A.fieldOperator x).domain = A.domain := rfl

lemma fieldOperator_apply (x : V) (u : A.domain) : A.fieldOperator x u = A x u := rfl

/-- Each field operator is defined on a dense set of states. -/
lemma fieldOperator_hasDenseDomain (x : V) : (A.fieldOperator x).HasDenseDomain :=
  A.dense_domain

/-- Each field operator is a symmetric operator on the Hilbert space, so its expectation values
are real. -/
lemma fieldOperator_isSymmetric (x : V) : (A.fieldOperator x).IsSymmetric :=
  fun u v => A.inner_apply_left x u v

/-- Each field operator is densely defined and closable, so it has a closure. -/
lemma fieldOperator_isUnbounded [CompleteSpace H] (x : V) : (A.fieldOperator x).IsUnbounded :=
  ⟨A.fieldOperator_hasDenseDomain x,
    (A.fieldOperator_isSymmetric x).isClosable (A.fieldOperator_hasDenseDomain x)⟩

/-!

## D. The uncertainty relation

-/

/-- The expectation value of the commutator `[A(x), A(y)]` of two field operators in a state `u`
of the common domain is `iω(x, y) ‖u‖²`. -/
lemma rawCommutatorExpectation_fieldOperator (x y : V) (u : A.domain) :
    LinearPMap.rawCommutatorExpectation (A.fieldOperator x) (A.fieldOperator y) u u.2
      (A x u).2 (A y u).2 = I * ω x y * ‖(u : H)‖ ^ 2 :=
  (congrArg (fun φ : A.domain => ⟪(u : H), (φ : H)⟫_ℂ) (A.commutation_relation_apply x y u)).trans
    (by simp [inner_smul_right, inner_self_eq_norm_sq_to_K])

/-- In every normalised state `u` of the common domain, the standard deviations of the field
operators `A(x)` and `A(y)` satisfy Heisenberg's uncertainty relation
`σ(A(x)) σ(A(y)) ≥ |ω(x, y)| / 2`. It is Robertson's (1929) uncertainty relation for two
observables, applied to the commutator `[A(x), A(y)] = iω(x, y) 1`, as in Chapter 12 of Hall. -/
lemma heisenberg_uncertainty (x y : V) (u : A.domain) (hu : ‖(u : H)‖ = 1) :
    |ω x y| / 2 ≤ LinearPMap.standardDeviation (A.fieldOperator x) u *
      LinearPMap.standardDeviation (A.fieldOperator y) u := by
  refine LinearPMap.state_uncertainty_of_raw_commutator (A.fieldOperator x) (A.fieldOperator y)
    (A.fieldOperator_isSymmetric x) (A.fieldOperator_isSymmetric y) u u.2 hu
    (A x u).2 (A y u).2 ?_
  rw [A.rawCommutatorExpectation_fieldOperator, hu]
  simp

end CCRRepresentation

end QuantumMechanics
