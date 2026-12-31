/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.LinearObservable
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# Finite sums of quadratic observables

## i. Overview

A homogeneous quadratic observable is presented as a sum of products of two linear
observables with real coefficients. We keep the labels of the two factors separate so
that the same expression can be evaluated with symmetric ordering in a quantum system.
Different presentations may describe the same classical function.

The bracket pairs one factor from each term using the symplectic form. The two unused
factors give a new quadratic term. This applies both to particle coordinates and to
separately smeared fields.

## ii. Key results

- `ClassicalMechanics.QuadraticObservable.bracket` : the quadratic expression for the bracket.
- `ClassicalMechanics.QuadraticObservable.poissonBracket_evaluate` : evaluation gives the
  canonical Poisson bracket.
- `ClassicalMechanics.QuadraticObservable.poissonBracket_linear_evaluate` : the bracket of a
  linear observable with a quadratic one is linear.

## iii. Table of contents

- A. Quadratic expressions
- B. Classical evaluation
- C. Poisson brackets

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Section 40
  (Poisson brackets). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

/-!

## A. Quadratic expressions

-/

/-- A presentation of a quadratic observable with terms indexed by `ι` and labels in `V`. -/
structure QuadraticObservable (V ι : Type*) [Fintype ι] where
  /-- Real weight of each term. -/
  coefficient : ι → ℝ
  /-- Labels of the two linear observables in each product. -/
  label : ι → Bool → V

namespace QuadraticObservable

variable {V ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : QuadraticObservable V ι) (B : QuadraticObservable V κ)

/-- The quadratic expression obtained by pairing one factor from each product with
symplectic form `ω` and retaining the other two factors. -/
noncomputable def bracket [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V) :
    QuadraticObservable V (ι × κ × Bool × Bool) where
  coefficient := fun (i, j, b, c) =>
    A.coefficient i * B.coefficient j * ω (A.label i b) (B.label j c)
  label := fun (i, j, b, c) t => if t then A.label i (!b) else B.label j (!c)

lemma sum_bracket_pair [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)
    {M : Type*} [AddCommMonoid M] (F : ℝ → V → V → M) (i : ι) (j : κ) :
    (∑ k : Bool × Bool, F ((A.bracket B ω).coefficient (i, j, k))
      ((A.bracket B ω).label (i, j, k) true) ((A.bracket B ω).label (i, j, k) false)) =
      (F (A.coefficient i * B.coefficient j * ω (A.label i true) (B.label j true))
        (A.label i false) (B.label j false) +
      F (A.coefficient i * B.coefficient j * ω (A.label i true) (B.label j false))
        (A.label i false) (B.label j true)) +
      (F (A.coefficient i * B.coefficient j * ω (A.label i false) (B.label j true))
        (A.label i true) (B.label j false) +
      F (A.coefficient i * B.coefficient j * ω (A.label i false) (B.label j false))
        (A.label i true) (B.label j true)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bracket, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true]

/-!

## B. Classical evaluation

-/

variable? {X : Type*} [HilbertConfigurationSpace X] =>
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

variable (L : V → X → X → ℝ)

/-- Classical value at momentum `p` and position `q` when `L` assigns a linear observable
 to each label. -/
noncomputable def evaluate (p q : X) : ℝ :=
  ∑ i, A.coefficient i * (L (A.label i true) p q * L (A.label i false) p q)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
lemma evaluate_eq (p q : X) : A.evaluate L p q =
    ∑ i, A.coefficient i * (L (A.label i true) p q * L (A.label i false) p q) := rfl

/-!

## C. Poisson brackets

-/

lemma poissonBracket_evaluate_left (g : X → X → ℝ) (p q : X)
    (hp : ∀ x, DifferentiableAt ℝ (fun r => L x r q) p)
    (hq : ∀ x, DifferentiableAt ℝ (L x p) q) :
    poissonBracket (A.evaluate L) g p q = ∑ i, A.coefficient i * poissonBracket
      (fun r s => L (A.label i true) r s * L (A.label i false) r s) g p q := by
  classical
  let f := fun i r s => L (A.label i true) r s * L (A.label i false) r s
  have fp (i) : DifferentiableAt ℝ (fun r => f i r q) p := (hp _).mul (hp _)
  have fq (i) : DifferentiableAt ℝ (f i p) q := (hq _).mul (hq _)
  suffices ∀ t : Finset ι, poissonBracket (fun r s => ∑ i ∈ t, A.coefficient i * f i r s) g p q =
      ∑ i ∈ t, A.coefficient i * poissonBracket (f i) g p q from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp [poissonBracket]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [poissonBracket_add_left (fun r s => A.coefficient i * f i r s)
      (fun r s => ∑ j ∈ t, A.coefficient j * f j r s) g p q ((fp i).const_mul _)
      (DifferentiableAt.fun_sum fun j _ => (fp j).const_mul _) ((fq i).const_mul _)
      (DifferentiableAt.fun_sum fun j _ => (fq j).const_mul _), ih,
      poissonBracket_const_mul_left _ (f i) g p q (fp i) (fq i)]

lemma poissonBracket_evaluate_right (g : X → X → ℝ) (p q : X)
    (hp : ∀ x, DifferentiableAt ℝ (fun r => L x r q) p)
    (hq : ∀ x, DifferentiableAt ℝ (L x p) q) :
    poissonBracket g (A.evaluate L) p q = ∑ i, A.coefficient i * poissonBracket g
      (fun r s => L (A.label i true) r s * L (A.label i false) r s) p q := by
  rw [poissonBracket_antisymm, A.poissonBracket_evaluate_left L g p q hp hq]
  simp only [poissonBracket_antisymm g, mul_neg, Finset.sum_neg_distrib]

variable [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-- The Poisson bracket of two quadratic observables evaluates their bracket expression
when the linear observables have canonical brackets. -/
lemma poissonBracket_evaluate (p q : X)
    (hp : ∀ x, DifferentiableAt ℝ (fun r => L x r q) p)
    (hq : ∀ x, DifferentiableAt ℝ (L x p) q)
    (hω : ∀ x y, poissonBracket (L x) (L y) p q = ω x y) :
    poissonBracket (A.evaluate L) (B.evaluate L) p q = (A.bracket B ω).evaluate L p q := by
  rw [A.poissonBracket_evaluate_left L _ p q hp hq, evaluate_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.poissonBracket_evaluate_right L _ p q hp hq, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poissonBracket_mul_right _ (L _) (L _) p q (hp _) (hp _) (hq _) (hq _)]
  simp only [poissonBracket_mul_left (L _) (L _) _ p q (hp _) (hp _) (hq _) (hq _), hω]
  rw [A.sum_bracket_pair B ω (fun a x y => a * (L x p q * L y p q)) i j]
  ring

/-- The Poisson bracket of a linear observable with a quadratic observable is linear, with
coefficients given by the symplectic pairing of the labels. -/
lemma poissonBracket_linear_evaluate (z : V) (p q : X)
    (hp : ∀ x, DifferentiableAt ℝ (fun r => L x r q) p)
    (hq : ∀ x, DifferentiableAt ℝ (L x p) q)
    (hω : ∀ x y, poissonBracket (L x) (L y) p q = ω x y) :
    poissonBracket (L z) (A.evaluate L) p q =
      ∑ i, A.coefficient i * (ω z (A.label i true) * L (A.label i false) p q +
        ω z (A.label i false) * L (A.label i true) p q) := by
  rw [A.poissonBracket_evaluate_right L _ p q hp hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poissonBracket_mul_right _ (L _) (L _) p q (hp _) (hp _) (hq _) (hq _), hω, hω]
  ring

/-- The Poisson bracket of a linear particle observable with a quadratic particle observable
pairs the coefficients with the canonical symplectic form. -/
lemma poissonBracket_linearObservable_evaluate {n : ℕ}
    (P : QuadraticObservable (Space n × Space n) ι) (z : Space n × Space n) (p q : Space n) :
    poissonBracket (linearObservable z) (P.evaluate linearObservable) p q =
      ∑ i, P.coefficient i *
        (Space.symplecticForm n z (P.label i true) * linearObservable (P.label i false) p q +
        Space.symplecticForm n z (P.label i false) * linearObservable (P.label i true) p q) := by
  apply poissonBracket_linear_evaluate
  · exact fun x => (hasGradientAt_linearObservable_momentum x p q).differentiableAt
  · exact fun x => (hasGradientAt_linearObservable_position x p q).differentiableAt
  · intros; simp

/-- The bracket of quadratic particle observables pairs their position and momentum
coefficients with the canonical symplectic form. -/
lemma poissonBracket_evaluate_linearObservable {n : ℕ}
    (P : QuadraticObservable (Space n × Space n) ι)
    (Q : QuadraticObservable (Space n × Space n) κ) (p q : Space n) :
    poissonBracket (P.evaluate linearObservable) (Q.evaluate linearObservable) p q =
      (P.bracket Q (Space.symplecticForm n)).evaluate linearObservable p q := by
  apply poissonBracket_evaluate
  · exact fun x => (hasGradientAt_linearObservable_momentum x p q).differentiableAt
  · exact fun x => (hasGradientAt_linearObservable_position x p q).differentiableAt
  · intros; simp

end QuadraticObservable

end ClassicalMechanics
