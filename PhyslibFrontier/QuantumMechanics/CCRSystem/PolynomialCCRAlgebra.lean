/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.FreeAlgebra.ConjStar
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Star.StarAlgHom
/-!

# The polynomial CCR algebra

## i. Overview

The polynomial CCR algebra of a real vector space `V` with a symplectic form `ω` is the
algebra of all polynomials in the field operators `A(x)`, `x ∈ V`, with complex coefficients,
where the only rules used to simplify them are the canonical commutation relations:
- `A(r x + s y) = r A(x) + s A(y)` for real `r`, `s`,
- `A(x)* = A(x)`,
- `[A(x), A(y)] = iω(x, y) 1`.

It is the algebra of observables of a bosonic system before any Hilbert space is chosen: a
realisation of the CCR in some *-algebra, a `CCRSystem`, is the same thing as a *-homomorphism
out of the polynomial CCR algebra. This is the universal property
`PolynomialCCRAlgebra.existsUnique_lift`.

We construct it in two steps. First take all noncommutative polynomials in symbols `A(x)`
(Mathlib's `FreeAlgebra ℂ V`), with the adjoint `FreeAlgebra.conjStar` that reverses products and
conjugates coefficients. Then impose the relations above, closed under the adjoint (`RingQuot`).

The form is often written `Π`; in Lean it is called `ω`, because `Π` is reserved syntax. The
construction does not need `ω` to be antisymmetric, as for a symplectic form: the adjoint of the
commutator relation is imposed as a separate relation.

The algebra is purely algebraic: no norm is involved, and the field operators are unbounded in
every Hilbert space realisation with `ω ≠ 0`. The bounded version of the CCR is the Weyl algebra,
see `WeylSystem`.

## ii. Key results

- `PolynomialCCRAlgebra` : the polynomial CCR algebra, a complex unital *-algebra.
- `PolynomialCCRAlgebra.ccrSystem` : its field operators `A(x)`, a `CCRSystem`.
- `PolynomialCCRAlgebra.induction` : every element is built from complex numbers and the `A(x)` by
  sums and products.
- `PolynomialCCRAlgebra.liftLinearMap` : the algebra homomorphism `A(x) ↦ f(x)` for operators
  `f(x)` that satisfy the commutation relations in an algebra without an adjoint.
- `PolynomialCCRAlgebra.lift` : the *-homomorphism `A(x) ↦ A'(x)` to the algebra of any other
  CCR system `A'`.
- `PolynomialCCRAlgebra.existsUnique_lift` : the universal property, `lift` is the only
  *-homomorphism sending each `A(x)` to `A'(x)`.

## iii. Table of contents

- A. The canonical commutation relations
- B. The polynomial CCR algebra
- C. The field operators
- D. The universal property

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3 (the canonical commutation relations),
  https://arxiv.org/pdf/math-ph/0511030#page=9. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace PolynomialCCRAlgebra

open Complex FreeAlgebra MulOpposite

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-!

## A. The canonical commutation relations

-/

/-- The canonical commutation relations, imposed on the polynomials in the symbols `A(x)`:
`A(x)` is real-linear in `x`, and `[A(x), A(y)] = iω(x, y) 1`. The last relation is also imposed
in its adjoint form `[A(y), A(x)] = -iω(x, y) 1`, so that the adjoint passes to the quotient for
every form `ω`; when `ω` is antisymmetric this adds nothing. -/
inductive Rel (ω : LinearMap.BilinForm ℝ V) : FreeAlgebra ℂ V → FreeAlgebra ℂ V → Prop
  | add (x y : V) : Rel ω (ι ℂ (x + y)) (ι ℂ x + ι ℂ y)
  | smul (r : ℝ) (x : V) : Rel ω (ι ℂ (r • x)) ((r : ℂ) • ι ℂ x)
  | commutator (x y : V) :
      Rel ω (ι ℂ x * ι ℂ y - ι ℂ y * ι ℂ x) (algebraMap ℂ _ (I * ω x y))
  | commutator_adjoint (x y : V) :
      Rel ω (ι ℂ y * ι ℂ x - ι ℂ x * ι ℂ y) (algebraMap ℂ _ (-(I * ω x y)))

/-- The adjoint of a commutation relation is again a commutation relation. -/
lemma Rel.conjStar {ω : LinearMap.BilinForm ℝ V} {a b : FreeAlgebra ℂ V} (h : Rel ω a b) :
    Rel ω (conjStar a).unop (conjStar b).unop := by
  cases h with
  | add x y => simpa using Rel.add (ω := ω) x y
  | smul r x =>
    rw [conjStar_smul, conjStar_ι, conjStar_ι, unop_smul, unop_op, conj_ofReal]
    exact Rel.smul r x
  | commutator x y =>
    rw [map_sub, map_mul, map_mul, conjStar_ι, conjStar_ι, conjStar_algebraMap]
    simpa only [unop_sub, unop_mul, unop_op, map_mul, conj_I, conj_ofReal, neg_mul] using
      Rel.commutator_adjoint (ω := ω) x y
  | commutator_adjoint x y =>
    rw [map_sub, map_mul, map_mul, conjStar_ι, conjStar_ι, conjStar_algebraMap]
    simpa only [unop_sub, unop_mul, unop_op, map_neg, map_mul, conj_I, conj_ofReal, neg_mul,
      neg_neg] using Rel.commutator (ω := ω) x y

/-!

## B. The polynomial CCR algebra

-/

/-- The polynomial CCR algebra of the form `ω`: the complex polynomials in the field operators
`A(x)`, simplified using only the canonical commutation relations. -/
def _root_.QuantumMechanics.PolynomialCCRAlgebra (ω : LinearMap.BilinForm ℝ V) : Type _ :=
  RingQuot (Rel ω)

variable (ω : LinearMap.BilinForm ℝ V)

noncomputable instance : Ring (PolynomialCCRAlgebra ω) := inferInstanceAs (Ring (RingQuot _))

noncomputable instance : Algebra ℂ (PolynomialCCRAlgebra ω) :=
  inferInstanceAs (Algebra ℂ (RingQuot _))

/-- The map sending a polynomial in the symbols `A(x)` to its value in the polynomial CCR
algebra. -/
noncomputable def mk : FreeAlgebra ℂ V →ₐ[ℂ] PolynomialCCRAlgebra ω :=
  RingQuot.mkAlgHom ℂ (Rel ω)

variable {ω}

lemma mk_surjective : Function.Surjective (mk ω) := RingQuot.mkAlgHom_surjective ℂ (Rel ω)

lemma mk_rel {a b : FreeAlgebra ℂ V} (h : Rel ω a b) : mk ω a = mk ω b :=
  RingQuot.mkAlgHom_rel ℂ h

variable (ω) in
/-- The adjoint on the polynomial CCR algebra, as a ring homomorphism into the opposite ring. -/
noncomputable def adjointHom : PolynomialCCRAlgebra ω →+* (PolynomialCCRAlgebra ω)ᵐᵒᵖ :=
  RingQuot.lift ⟨(RingHom.op (mk ω : FreeAlgebra ℂ V →+* PolynomialCCRAlgebra ω)).comp conjStar,
    fun _ _ h => by simpa using congrArg op (mk_rel h.conjStar)⟩

lemma adjointHom_mk (a : FreeAlgebra ℂ V) :
    adjointHom ω (mk ω a) = op (mk ω (conjStar a).unop) := by
  have h : mk ω a = RingQuot.mkRingHom (Rel ω) a :=
    congrArg (fun f : FreeAlgebra ℂ V →+* RingQuot (Rel ω) => f a) (RingQuot.mkAlgHom_coe ℂ (Rel ω))
  rw [h]
  exact RingQuot.lift_mkRingHom_apply _ _ a

/-- The adjoint `P ↦ P*` on the polynomial CCR algebra. -/
noncomputable instance : StarRing (PolynomialCCRAlgebra ω) where
  star p := (adjointHom ω p).unop
  star_involutive p := by
    obtain ⟨a, rfl⟩ := mk_surjective p
    simp [adjointHom_mk, unop_conjStar_unop_conjStar]
  star_mul p q := by simp
  star_add p q := by simp

lemma star_mk (a : FreeAlgebra ℂ V) : star (mk ω a) = mk ω (conjStar a).unop := by
  simp [star, adjointHom_mk]

instance : StarModule ℂ (PolynomialCCRAlgebra ω) where
  star_smul c p := by
    obtain ⟨a, rfl⟩ := mk_surjective p
    simp [← map_smul, star_mk, conjStar_smul]

/-!

## C. The field operators

-/

variable (ω) in
/-- The field operators `A(x)` of the polynomial CCR algebra. They satisfy the canonical
commutation relations by construction. -/
noncomputable def ccrSystem : CCRSystem ω (PolynomialCCRAlgebra ω) where
  toLinearMap :=
    { toFun x := mk ω (ι ℂ x)
      map_add' x y := by rw [mk_rel (Rel.add x y), map_add]
      map_smul' r x := by
        rw [mk_rel (Rel.smul r x), map_smul]
        exact Complex.coe_smul r _ }
  star_apply' x := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [star_mk, conjStar_ι, unop_op]
  commutation_relation' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_mul, ← map_mul, ← map_sub, mk_rel (Rel.commutator x y), AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]

lemma ccrSystem_apply (x : V) : ccrSystem ω x = mk ω (ι ℂ x) := rfl

/-- Every element of the polynomial CCR algebra is built from complex numbers and the field
operators `A(x)` by sums and products, so a property that respects these holds for all of them. -/
@[elab_as_elim]
lemma induction {P : PolynomialCCRAlgebra ω → Prop} (algebraMap : ∀ c, P (algebraMap ℂ _ c))
    (ccrSystem : ∀ x, P (ccrSystem ω x)) (mul : ∀ p q, P p → P q → P (p * q))
    (add : ∀ p q, P p → P q → P (p + q)) (p : PolynomialCCRAlgebra ω) : P p := by
  obtain ⟨a, rfl⟩ := mk_surjective p
  induction a using FreeAlgebra.induction with
  | grade0 c => simpa using algebraMap c
  | grade1 x => exact ccrSystem x
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

/-!

## D. The universal property

Every CCR system `A'` for the same form, in any *-algebra `ℬ`, is the image of the field
operators under exactly one *-homomorphism `PolynomialCCRAlgebra ω → ℬ`, which sends a polynomial
in the `A(x)` to the same polynomial in the `A'(x)`.

Unbounded field operators on a common domain of a Hilbert space have no adjoint operation. For them
we first construct the map using only the linearity and the commutation relations.

-/

section Algebra

variable {ℬ : Type*} [Ring ℬ] [Algebra ℂ ℬ]

/-- The algebra homomorphism sending each field operator `A(x)` to the operator `f(x)`, for
operators `f(x)` that are real-linear in `x` and satisfy the commutation relations
`[f(x), f(y)] = iω(x, y) 1`. No adjoint is needed on the algebra containing the `f(x)`. -/
noncomputable def liftLinearMap (f : V →ₗ[ℝ] ℬ)
    (hf : ∀ x y, f x * f y - f y * f x = (I * ω x y) • 1) : PolynomialCCRAlgebra ω →ₐ[ℂ] ℬ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ f, fun _ _ h => by
    cases h with
    | add x y => simp
    | smul r x =>
      rw [map_smul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, LinearMap.map_smul,
        Complex.coe_smul]
    | commutator x y => simp [hf, Algebra.algebraMap_eq_smul_one]
    | commutator_adjoint x y =>
      simp [← neg_sub (f x * _), hf, Algebra.algebraMap_eq_smul_one]⟩

lemma liftLinearMap_mk (f : V →ₗ[ℝ] ℬ)
    (hf : ∀ x y, f x * f y - f y * f x = (I * ω x y) • 1) (a : FreeAlgebra ℂ V) :
    liftLinearMap f hf (mk ω a) = FreeAlgebra.lift ℂ f a :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

@[simp]
lemma liftLinearMap_ccrSystem (f : V →ₗ[ℝ] ℬ)
    (hf : ∀ x y, f x * f y - f y * f x = (I * ω x y) • 1) (x : V) :
    liftLinearMap f hf (ccrSystem ω x) = f x := by
  simp [ccrSystem_apply, liftLinearMap_mk]

/-- An algebra homomorphism out of the polynomial CCR algebra is fixed by its values on the field
operators. -/
lemma algHom_ext {π₁ π₂ : PolynomialCCRAlgebra ω →ₐ[ℂ] ℬ}
    (h : ∀ x, π₁ (ccrSystem ω x) = π₂ (ccrSystem ω x)) : π₁ = π₂ :=
  RingQuot.ringQuot_ext' ℂ _ _ (FreeAlgebra.hom_ext (funext h))

end Algebra

variable {ℬ : Type*} [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The algebra homomorphism sending each field operator `A(x)` to the operator `A'(x)` of
another CCR system. It is well defined because the `A'(x)` satisfy the same relations. -/
noncomputable def liftAlgHom (A' : CCRSystem ω ℬ) : PolynomialCCRAlgebra ω →ₐ[ℂ] ℬ :=
  liftLinearMap A'.toLinearMap A'.commutation_relation

lemma liftAlgHom_mk (A' : CCRSystem ω ℬ) (a : FreeAlgebra ℂ V) :
    liftAlgHom A' (mk ω a) = FreeAlgebra.lift ℂ (fun x => A' x) a :=
  liftLinearMap_mk _ _ a

/-- A *-homomorphism out of the polynomial CCR algebra is fixed by its values on the field
operators. -/
lemma hom_ext {π₁ π₂ : PolynomialCCRAlgebra ω →⋆ₐ[ℂ] ℬ}
    (h : ∀ x, π₁ (ccrSystem ω x) = π₂ (ccrSystem ω x)) : π₁ = π₂ :=
  StarAlgHom.ext fun p =>
    congrArg (fun π : PolynomialCCRAlgebra ω →ₐ[ℂ] ℬ => π p)
      (algHom_ext (π₁ := π₁.toAlgHom) (π₂ := π₂.toAlgHom) h)

variable [StarModule ℂ ℬ]

/-- `liftAlgHom` respects adjoints, because the `A'(x)` are self-adjoint. -/
lemma liftAlgHom_star (A' : CCRSystem ω ℬ) (p : PolynomialCCRAlgebra ω) :
    liftAlgHom A' (star p) = star (liftAlgHom A' p) := by
  obtain ⟨a, rfl⟩ := mk_surjective p
  rw [star_mk, liftAlgHom_mk, liftAlgHom_mk]
  induction a using FreeAlgebra.induction with
  | grade0 c => simpa [conjStar_algebraMap] using algebraMap_star_comm (A := ℬ) c
  | grade1 x => simp [conjStar_ι]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The *-homomorphism sending each field operator `A(x)` to the operator `A'(x)` of another
CCR system, so that a polynomial in the `A(x)` goes to the same polynomial in the `A'(x)`. -/
noncomputable def lift (A' : CCRSystem ω ℬ) : PolynomialCCRAlgebra ω →⋆ₐ[ℂ] ℬ where
  toAlgHom := liftAlgHom A'
  map_star' := liftAlgHom_star A'

@[simp]
lemma lift_ccrSystem (A' : CCRSystem ω ℬ) (x : V) : lift A' (ccrSystem ω x) = A' x := by
  simp [lift, ccrSystem_apply, liftAlgHom_mk]

/-- The universal property of the polynomial CCR algebra: every CCR system `A'` for the same
form, in any *-algebra, is the image of the field operators `A(x)` under exactly one
*-homomorphism. -/
lemma existsUnique_lift (A' : CCRSystem ω ℬ) :
    ∃! π : PolynomialCCRAlgebra ω →⋆ₐ[ℂ] ℬ, ∀ x, π (ccrSystem ω x) = A' x :=
  ⟨lift A', lift_ccrSystem A', fun _ h => hom_ext fun x => by rw [h, lift_ccrSystem]⟩

end PolynomialCCRAlgebra

end QuantumMechanics
