/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.BigOperators.Fin
/-!

# Weyl systems

## i. Overview

The canonical commutation relation `[Q, P] = i` of quantum mechanics has no solution in bounded
operators, which makes position and momentum awkward to handle directly. Weyl's remedy is to work
with the unitary operators `W(q, p) = e^{i(q·Q + p·P)}` instead. These are bounded, and the
commutation relations turn into the Weyl relations
`W(x) W(y) = e^{-iω(x, y)/2} W(x + y)` (Hall, Section 14.2).

Here `x` and `y` are vectors of the classical phase space, a real vector space `V`. In field theory,
`V` is the space of test functions. The symplectic form `ω` is an antisymmetric bilinear form on
`V`. The literature often writes it as `Π`.

A Weyl system is a map `W` from `V` into an algebra with an adjoint operation `*`, such as a
C*-algebra, satisfying
- `W(0) = 1`,
- `W(x)* = W(-x)`,
- `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`.

By these relations, products and adjoints of Weyl operators are again Weyl operators, up to a phase.
So every polynomial in them is a finite superposition `∑_x c_x W(x)` with complex coefficients
`c_x`.

When the algebra is that of the bounded operators on a Hilbert space, a Weyl system is a Hilbert
space representation of the Weyl relations, such as the Schrödinger representation on `L²(ℝⁿ)`.
The properties of Weyl systems used in physics have their own files: generating a C*-algebra
(`IsCCRAlgebra`), regularity (`IsRegular`), irreducibility (`IsIrreducible`), and the generator of
the one-parameter groups `t ↦ W(t x)` (`Generator`).

## ii. Key results

- `WeylSystem` : a Weyl system for a bilinear form `ω` on `V`, valued in a star-algebra.
- `WeylSystem.apply_mul_apply_of_eq_zero`, `WeylSystem.commute_apply_of_eq_zero` : for the zero
  form the Weyl operators commute and `W(x) W(y) = W(x + y)`. For the form `ℏω` of a theory with
  Planck's constant `ℏ`, this is the case `ℏ = 0`.
- `WeylSystem.commute_apply_of_apply_eq_zero` : for an antisymmetric form, `W(x)` and `W(y)` commute
  if `ω(x, y) = 0`.
- `WeylSystem.prod_ofFn_apply` : a product of Weyl operators is a phase times a single Weyl
  operator.
- `WeylSystem.mem_unitary` : for an antisymmetric form every Weyl operator is unitary.
- `WeylSystem.norm_apply_le_one`, `WeylSystem.norm_smul_apply_le` : in a C*-algebra every Weyl
  operator has norm at most one, so `‖c • W(x)‖ ≤ ‖c‖` for a complex number `c`.
- `WeylSystem.apply_smul_mul_apply_smul` : the operators `W(t x)` along a line through the origin
  form a one-parameter group.
- `WeylSystem.apply_mul_apply_mul_apply_neg` : a shift by `y` multiplies `W(x)` by `e^{iω(x, y)}`.
- `WeylSystem.apply_mul_apply_sub_apply_mul_apply` : the commutator
  `[W(x), W(y)] = -2i sin(ω(x, y)/2) W(x + y)`.
- `WeylSystem.apply_mul_apply_mul_apply_neg_mul_apply_neg` : the group commutator
  `W(x) W(y) W(-x) W(-y) = e^{-iω(x, y)}`.
- `WeylSystem.exists_linearCombination_eq_of_mem_adjoin` : the polynomials in the Weyl operators and
  their adjoints are finite superpositions `∑_x c_x W(x)`.
- `WeylSystem.map`, `WeylSystem.prod` : the Weyl system after a *-homomorphism, and two Weyl systems
  side by side.
- `WeylSystem.comp` : the Weyl system in other linear coordinates on phase space.
- `WeylSystem.map_linearCombination` : a *-homomorphism keeps the coefficients of a superposition of
  Weyl operators.
- `WeylSystem.inner_apply_eq_inner_apply_neg` : on a Hilbert space, `⟨W(y) ψ, φ⟩ = ⟨ψ, W(-y) φ⟩`.
- `WeylSystem.inner_apply_apply` : the overlap of `W(x) ψ` and `W(y) φ` is a matrix element of
  `W(y - x)`.
- `WeylSystem.inner_apply_apply_apply` : displacing a state with `W(y)` multiplies the expectation
  value of `W(x)` by `e^{iω(y, x)}`.
- `WeylSystem.norm_linearCombination_apply_eq` : the norm of a superposition `∑_x c_x W(x) Ω`
  depends only on the coefficients `c_x` and the expectation values `⟨Ω, W(x) Ω⟩`.
- `WeylSystem.norm_apply_apply` : Weyl operators on a Hilbert space preserve norms.
- `WeylSystem.apply_neg_apply` : on a Hilbert space, `W(-y)` undoes `W(y)`.
- `WeylSystem.contDiff_inner_apply_smul_apply_apply_smul` : the matrix elements of Weyl operators
  between displaced states `W(s x) ψ` and `W(t x) ψ` are smooth if `⟨ψ, W(y) ψ⟩` is smooth in `y`.

## iii. Table of contents

- A. Weyl systems
- B. Unitarity, one-parameter groups and commutators
- C. Superpositions of Weyl operators
- D. New Weyl systems from old ones
- E. Weyl systems on a Hilbert space

## iv. References

* H. Weyl, Quantenmechanik und Gruppentheorie, Z. Phys. 46 (1927), 1–46, Part II, §§ 6–7,
  pp. 25–33 (unitary Weyl operators and the Weyl form of the canonical commutation relations),
  <https://link.springer.com/content/pdf/10.1007/BF02055756.pdf#page=25>. [ref: weyl_1927]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 1, equation (1.3) (the unitary form of the canonical commutation relations,
  credited there to Weyl). <https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.E3>.
  [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the Weyl relations).
  [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

open Complex

/-!

## A. Weyl systems

-/

/-- A Weyl system for the bilinear form `ω` on the phase space `V`, with values in the
algebra `A`: a map `W : V → A` with `W(0) = 1`, `W(x)* = W(-x)` and
`W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`. For physical applications `ω` is the symplectic form
and `A` is a C*-algebra, for example the bounded operators on a Hilbert space. Weyl proposed
this form of the commutation relations (Weyl 1927, Part II, §§ 6–7; Dereziński, Section 1). -/
structure WeylSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- The Weyl operator `W(x)` of a phase-space vector `x`. -/
  toFun : V → A
  /-- The Weyl operator of the zero vector is the identity. -/
  apply_zero' : toFun 0 = 1
  /-- The adjoint of `W(x)` is `W(-x)`. -/
  star_apply' : ∀ x, star (toFun x) = toFun (-x)
  /-- The Weyl relations `W(x) W(y) = e^{-iω(x, y)/2} W(x + y)`. -/
  apply_mul_apply' : ∀ x y, toFun x * toFun y = exp (-(I * ω x y) / 2) • toFun (x + y)

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

instance : CoeFun (WeylSystem ω A) (fun _ => V → A) := ⟨WeylSystem.toFun⟩

variable (W : WeylSystem ω A)

@[simp]
lemma apply_zero : W 0 = 1 := W.apply_zero'

@[simp]
lemma star_apply (x : V) : star (W x) = W (-x) := W.star_apply' x

lemma apply_mul_apply (x y : V) : W x * W y = exp (-(I * ω x y) / 2) • W (x + y) :=
  W.apply_mul_apply' x y

/-- For the zero form the Weyl operators multiply without a phase, `W(x) W(y) = W(x + y)`. For the
form `ℏω` of a theory with Planck's constant `ℏ`, this is the case `ℏ = 0`. There the Weyl
operators behave like the classical plane waves on phase space. -/
lemma apply_mul_apply_of_eq_zero (hω : ω = 0) (x y : V) : W x * W y = W (x + y) := by
  simp [apply_mul_apply, hω]

/-- For the zero form all Weyl operators commute. For the form `ℏω` of a theory with Planck's
constant `ℏ`, this is the case `ℏ = 0`. There the Weyl operators behave like classical
observables. -/
lemma commute_apply_of_eq_zero (hω : ω = 0) (x y : V) : Commute (W x) (W y) := by
  rw [commute_iff_eq, W.apply_mul_apply_of_eq_zero hω, W.apply_mul_apply_of_eq_zero hω, add_comm]

/-- For an antisymmetric form `ω`, the Weyl operators of two phase-space vectors `x` and `y` with
`ω(x, y) = 0` commute. The observables of `x` and `y` can then be measured together. -/
lemma commute_apply_of_apply_eq_zero (hω : ω.IsAlt) {x y : V} (h : ω x y = 0) :
    Commute (W x) (W y) := by
  rw [commute_iff_eq, apply_mul_apply, apply_mul_apply, ← LinearMap.IsAlt.neg hω x y, h, neg_zero,
    add_comm]

/-- A product `W(x₁) ⋯ W(xₙ)` of Weyl operators is a single Weyl operator `W(x₁ + ⋯ + xₙ)` times
the phase `e^{-i Σ_{i<j} ω(xᵢ, xⱼ)/2}`. Each pair of operators contributes one phase factor, from
the Weyl relations. -/
lemma prod_ofFn_apply {n : ℕ} (x : Fin n → V) :
    (List.ofFn fun i => W (x i)).prod =
      exp (-(I * ∑ i, ∑ j ∈ Finset.Ioi i, ω (x i) (x j)) / 2) • W (∑ i, x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, mul_smul_comm, apply_mul_apply, smul_smul, ← exp_add,
      Fin.sum_univ_succ (f := x)]
    congr 2
    rw [Fin.sum_univ_sum_Ioi_succ, map_sum]
    push_cast
    ring

/-!

## B. Unitarity, one-parameter groups and commutators

-/

/-- For an antisymmetric form `ω`, the Weyl operators of two parallel vectors multiply without a
phase. -/
lemma apply_smul_mul_apply_smul (hω : ω.IsAlt) (x : V) (s t : ℝ) :
    W (s • x) * W (t • x) = W ((s + t) • x) := by
  rw [apply_mul_apply, add_smul]
  simp [hω x]

/-- For an antisymmetric form `ω`, every Weyl operator `W(x)` is unitary, with inverse `W(-x)`. -/
lemma mem_unitary (hω : ω.IsAlt) (x : V) : W x ∈ unitary A := by
  rw [Unitary.mem_iff, star_apply]
  constructor
  · simpa using W.apply_smul_mul_apply_smul hω x (-1) 1
  · simpa using W.apply_smul_mul_apply_smul hω x 1 (-1)

/-- For an antisymmetric form `ω`, every Weyl operator in a C*-algebra has norm at most one, since
it is unitary. -/
lemma norm_apply_le_one {𝒜 : Type*} [CStarAlgebra 𝒜] (W : WeylSystem ω 𝒜) (hω : ω.IsAlt)
    (x : V) : ‖W x‖ ≤ 1 :=
  CStarRing.norm_coe_unitary_le_one ⟨W x, W.mem_unitary hω x⟩

/-- For an antisymmetric form `ω`, a complex number `c` times a Weyl operator in a C*-algebra has
norm at most `‖c‖`, since the Weyl operator has norm at most one. -/
lemma norm_smul_apply_le {𝒜 : Type*} [CStarAlgebra 𝒜] (W : WeylSystem ω 𝒜) (hω : ω.IsAlt)
    (c : ℂ) (x : V) : ‖c • W x‖ ≤ ‖c‖ :=
  (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (W.norm_apply_le_one hω x))

/-- For an antisymmetric form `ω`, conjugating the Weyl operator `W(x)` with `W(y)` multiplies it by
a phase, `W(y) W(x) W(-y) = e^{iω(x, y)} W(x)`. Physically, conjugation with `W(y)` is a shift in
phase space. For a particle it adds constants to the position and momentum operators, and the phase
is the effect of these constants on `W(x)`. -/
lemma apply_mul_apply_mul_apply_neg (hω : ω.IsAlt) (x y : V) :
    W y * W x * W (-y) = exp (I * ω x y) • W x := by
  rw [apply_mul_apply, smul_mul_assoc, apply_mul_apply, smul_smul, ← exp_add]
  congr 2
  · simp only [map_add, map_neg, LinearMap.add_apply, hω y, ← LinearMap.IsAlt.neg hω x y]
    push_cast
    ring
  · abel

/-- For an antisymmetric form `ω`, the commutator of two Weyl operators is again a Weyl operator,
`[W(x), W(y)] = -2i sin(ω(x, y)/2) W(x + y)`. The two orderings differ only in the sign of the
phase `e^{∓iω(x, y)/2}`. -/
lemma apply_mul_apply_sub_apply_mul_apply (hω : ω.IsAlt) (x y : V) :
    W x * W y - W y * W x = (-(2 * I) * sin (ω x y / 2)) • W (x + y) := by
  rw [apply_mul_apply, apply_mul_apply, add_comm y x, ← sub_smul, ← LinearMap.IsAlt.neg hω x y,
    show -(2 * I) * sin ((ω x y : ℂ) / 2) = -I * (2 * sin ((ω x y : ℂ) / 2)) by ring, two_sin]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring_nf

/-- For an antisymmetric form `ω`, the group commutator of two Weyl operators is a pure phase,
`W(x) W(y) W(-x) W(-y) = e^{-iω(x, y)}`. Going around the closed loop `x, y, -x, -y` in phase
space picks up the phase of the enclosed symplectic area. For the form `ℏω` this phase tends to one
as `ℏ → 0` (`WeylSystem.HbarFamily.tendsto_apply_mul_apply_mul_apply_neg_mul_apply_neg`). -/
lemma apply_mul_apply_mul_apply_neg_mul_apply_neg (hω : ω.IsAlt) (x y : V) :
    W x * W y * W (-x) * W (-y) = exp (-(I * ω x y)) • 1 := by
  rw [W.apply_mul_apply_mul_apply_neg hω y x, smul_mul_assoc, ← LinearMap.IsAlt.neg hω x y]
  congr 1
  · push_cast
    ring_nf
  · simpa using W.apply_smul_mul_apply_smul hω y 1 (-1)

/-!

## C. Superpositions of Weyl operators

-/

/-- Every polynomial in the Weyl operators and their adjoints is a finite superposition
`∑_x c_x W(x)` of Weyl operators with complex coefficients `c_x`. Products and adjoints of Weyl
operators are again Weyl operators, up to a phase. -/
lemma exists_linearCombination_eq_of_mem_adjoin [StarModule ℂ A] {a : A}
    (ha : a ∈ StarAlgebra.adjoin ℂ (Set.range W)) :
    ∃ c, Finsupp.linearCombination ℂ W c = a := by
  induction ha using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨.single x 1, by simp⟩
  | algebraMap r => exact ⟨.single 0 r, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro h₁ h₂
    exact ⟨c + d, map_add _ _ _⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro h₁ h₂
    refine ⟨c.sum fun x r => d.sum fun y s => .single (x + y) (r * s * exp (-(I * ω x y) / 2)), ?_⟩
    simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, smul_mul_smul_comm,
      apply_mul_apply, smul_smul]
  | star _ _ h =>
    obtain ⟨c, rfl⟩ := h
    refine ⟨c.sum fun x r => .single (-x) (star r), ?_⟩
    simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, star_sum]

/-!

## D. New Weyl systems from old ones

-/

/-- A unital *-homomorphism `π` turns the Weyl operators `W(x)` into the operators `π(W(x))`, which
satisfy the same relations. In particular, a Hilbert space representation of the algebra gives a
Hilbert space representation of the Weyl relations. -/
def map {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] (π : A →⋆ₐ[ℂ] A') :
    WeylSystem ω A' where
  toFun x := π (W x)
  apply_zero' := by simp
  star_apply' x := by simp [← map_star]
  apply_mul_apply' x y := by rw [← map_mul, apply_mul_apply, map_smul]

@[simp]
lemma map_apply {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] (π : A →⋆ₐ[ℂ] A') (x : V) :
    W.map π x = π (W x) := rfl

/-- A *-homomorphism `π` maps the superposition `∑_x c_x W(x)`, with complex coefficients `c_x`, to
the superposition of the Weyl operators `π(W(x))` with the same coefficients. -/
lemma map_linearCombination {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] (π : A →⋆ₐ[ℂ] A')
    (c : V →₀ ℂ) :
    π (Finsupp.linearCombination ℂ W c) = Finsupp.linearCombination ℂ (W.map π) c := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- Two Weyl systems `W` and `W'` for the same form side by side: the pairs `(W(x), W'(x))` satisfy
the Weyl relations in the product algebra. This is used to compare the two systems. -/
def prod {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] (W' : WeylSystem ω A') :
    WeylSystem ω (A × A') where
  toFun x := (W x, W' x)
  apply_zero' := by simp
  star_apply' x := by simp [Prod.star_def]
  apply_mul_apply' x y := by simp [apply_mul_apply]

@[simp]
lemma prod_apply {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] (W' : WeylSystem ω A')
    (x : V) : W.prod W' x = (W x, W' x) := rfl

/-- A Weyl system `W` in other linear coordinates on phase space. Let `f` be a linear map from a
space `V'` with form `ω'` to the phase space `V` with form `ω`. Suppose that it preserves the forms,
`ω(f(x), f(y)) = ω'(x, y)` for all vectors `x` and `y` of `V'`. Then the operators `W(f(x))` are a
Weyl system on `V'`. For example, `f` can express a general phase space in terms of canonical
positions and momenta. -/
def comp {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
    (f : V' →ₗ[ℝ] V) (hf : ∀ x y, ω (f x) (f y) = ω' x y) : WeylSystem ω' A where
  toFun x := W (f x)
  apply_zero' := by simp
  star_apply' x := by simp
  apply_mul_apply' x y := by rw [apply_mul_apply, hf, map_add]

@[simp]
lemma comp_apply {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
    (f : V' →ₗ[ℝ] V) (hf : ∀ x y, ω (f x) (f y) = ω' x y) (x : V') :
    W.comp f hf x = W (f x) := rfl

/-!

## E. Weyl systems on a Hilbert space

-/

/-- On a Hilbert space, a Weyl operator moves across the inner product as
`⟨W(y) ψ, φ⟩ = ⟨ψ, W(-y) φ⟩`, since its adjoint is `W(-y)`. -/
lemma inner_apply_eq_inner_apply_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeylSystem ω (H →L[ℂ] H)) (y : V) (ψ φ : H) :
    inner ℂ (W y ψ) φ = inner ℂ ψ (W (-y) φ) := by
  rw [← star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- Let `W` be a Weyl system for the form `ω` on a Hilbert space. The overlap of two states `ψ` and
`φ`, moved by the Weyl operators of phase-space vectors `x` and `y`, is up to a phase a matrix
element of a single Weyl operator, `⟨W(x) ψ, W(y) φ⟩ = e^{iω(x, y)/2} ⟨ψ, W(y - x) φ⟩`. -/
lemma inner_apply_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeylSystem ω (H →L[ℂ] H)) (x y : V) (ψ φ : H) :
    inner ℂ (W x ψ) (W y φ) = exp (I * ω x y / 2) * inner ℂ ψ (W (y - x) φ) := by
  rw [inner_apply_eq_inner_apply_neg, ← mul_apply_eq_comp, apply_mul_apply, smul_apply,
    inner_smul_right, neg_add_eq_sub]
  simp

section

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an antisymmetric form `ω`, displacing a state `ψ` with the Weyl operator `W(y)` multiplies
the expectation value of `W(x)` by a phase, `⟨W(y) ψ, W(x) W(y) ψ⟩ = e^{iω(y, x)} ⟨ψ, W(x) ψ⟩`. -/
lemma inner_apply_apply_apply (W : WeylSystem ω (H →L[ℂ] H)) (hω : ω.IsAlt) (x y : V) (ψ : H) :
    inner ℂ (W y ψ) (W x (W y ψ)) = exp (I * ω y x) * inner ℂ ψ (W x ψ) := by
  have h := W.apply_mul_apply_mul_apply_neg hω x (-y)
  rw [neg_neg, map_neg, ← LinearMap.IsAlt.neg hω y x, neg_neg] at h
  rw [inner_apply_eq_inner_apply_neg, ← mul_apply_eq_comp, ← mul_apply_eq_comp, h, smul_apply,
    inner_smul_right]

/-- For an antisymmetric form `ω`, the Weyl operator `W(-y)` undoes the displacement of a state `ψ`
by `W(y)`, for a phase-space vector `y`. -/
lemma apply_neg_apply (W : WeylSystem ω (H →L[ℂ] H)) (hω : ω.IsAlt) (y : V) (ψ : H) :
    W (-y) (W y ψ) = ψ := by
  rw [← mul_apply_eq_comp, apply_mul_apply]
  simp [hω y]

end

/-- Let `W` and `W'` be two Weyl systems for the same form `ω`, on two Hilbert spaces. Let `Ω` be a
state of the first and `Ω'` a state of the second, with the same expectation values,
`⟨Ω, W(x) Ω⟩ = ⟨Ω', W'(x) Ω'⟩` for every phase-space vector `x`. Then the superpositions
`∑_x c_x W(x) Ω` and `∑_x c_x W'(x) Ω'` have the same norm, for all complex coefficients `c_x`. The
reason is that the expectation values fix the overlaps,
`⟨W(x) Ω, W(y) Ω⟩ = e^{iω(x, y)/2} ⟨Ω, W(y - x) Ω⟩` for phase-space vectors `x` and `y`. -/
lemma norm_linearCombination_apply_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {W : WeylSystem ω (H →L[ℂ] H)} {W' : WeylSystem ω (H' →L[ℂ] H')}
    {Ω : H} {Ω' : H'} (h : ∀ x, inner ℂ Ω (W x Ω) = inner ℂ Ω' (W' x Ω')) (c : V →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x => W x Ω) c‖ =
      ‖Finsupp.linearCombination ℂ (fun x => W' x Ω') c‖ := by
  simp only [@norm_eq_sqrt_re_inner ℂ, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.inner_sum, inner_smul_left, inner_smul_right, inner_apply_apply, h]

section

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitaries agreeing on all Weyl translates of a cyclic vector agree everywhere. -/
lemma linearIsometryEquiv_ext_of_denseRange_linearCombination
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {W : WeylSystem ω (H →L[ℂ] H)} {Ω : H}
    (hd : DenseRange (Finsupp.linearCombination ℂ fun x => W x Ω))
    {S T : H ≃ₗᵢ[ℂ] H'} (h : ∀ x, S (W x Ω) = T (W x Ω)) : S = T := by
  ext ψ
  refine hd.induction_on (p := fun φ => S φ = T φ) ψ
    (isClosed_eq S.continuous T.continuous) fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

end

/-- For an antisymmetric form, Weyl operators on a Hilbert space preserve the norm of every state,
since they are unitary. -/
lemma norm_apply_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeylSystem ω (H →L[ℂ] H)) (hω : ω.IsAlt) (x : V) (ψ : H) :
    ‖W x ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (W.mem_unitary hω x) ψ

open scoped InnerProductSpace in
/-- Let `⟨ψ, W(y) ψ⟩` be smooth in `y` on every finite-dimensional subspace of phase space. Let `y`
be the combination of the vectors `z` with the coefficients `r`. Then the matrix element of `W(y)`
between the displaced states `W(s x) ψ` and `W(t x) ψ` is a smooth function of `r`, `s` and `t`. -/
lemma contDiff_inner_apply_smul_apply_apply_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : WeylSystem ω (H →L[ℂ] H)) (x : V) {ψ : H}
    (hψ : ∀ {m : ℕ} (z : Fin m → V),
      ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪ψ, W (∑ i, r i • z i) ψ⟫_ℂ)
    {m : ℕ} (z : Fin m → V) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ((Fin m → ℝ) × ℝ) × ℝ =>
      ⟪W (p.1.2 • x) ψ, W (∑ i, p.1.1 i • z i) (W (p.2 • x) ψ)⟫_ℂ := by
  have hcons : ContDiff ℝ (⊤ : ℕ∞) fun p : ((Fin m → ℝ) × ℝ) × ℝ =>
      (Fin.cons (p.2 - p.1.2) p.1.1 : Fin (m + 1) → ℝ) := contDiff_pi.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hω : ContDiff ℝ (⊤ : ℕ∞) fun p : ((Fin m → ℝ) × ℝ) × ℝ =>
      ω (p.1.2 • x) (∑ i, p.1.1 i • z i + p.2 • x) - ω (∑ i, p.1.1 i • z i) (p.2 • x) := by
    simp only [map_add, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  convert ((contDiff_const (c := I)).mul (ofRealCLM.contDiff.comp hω)).div_const 2 |>.cexp.mul
    ((hψ (Fin.cons x z)).comp hcons) using 1
  ext p
  rw [← mul_apply_eq_comp, apply_mul_apply, smul_apply, inner_smul_right, inner_apply_apply,
    ← mul_assoc, ← exp_add]
  simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ofRealCLM_apply]
  congr 2
  · push_cast
    ring
  · rw [show (p.2 - p.1.2) • x + ∑ i, p.1.1 i • z i =
      ∑ i, p.1.1 i • z i + p.2 • x - p.1.2 • x by module]

end WeylSystem

end QuantumMechanics
