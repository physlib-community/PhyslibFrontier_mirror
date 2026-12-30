/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.ComplexPoissonBracket
/-!

# Linear observables on phase space

## i. Overview

A linear observable on phase space is a linear combination of positions and momenta,
`A_cl(a, b)(p, q) = ⟪a, q⟫ + ⟪b, p⟫`, with a position coefficient `a` and a momentum coefficient
`b`. Its quantum counterpart is the field operator `A(a, b) = a·Q + b·P`, and its exponential
`e^{iA_cl(a, b)}` is the classical counterpart of the Weyl operator `W(a, b)`.

The Poisson bracket of two linear observables is a constant,
`{A_cl(a, b), A_cl(a', b')} = ⟪a, b'⟫ - ⟪b, a'⟫`. This is the standard symplectic form `ω(x, y)` of
the two coefficient vectors `x = (a, b)` and `y = (a', b')`. It is the classical counterpart of the
canonical commutation relations `[A(x), A(y)] = iℏω(x, y)`. Through it, classical mechanics
appears as the limit `ℏ → 0` of quantum mechanics, in
`PhyslibFrontier/QuantumMechanics/WeylSystem/HbarFamily/Basic.lean`.

As in `ClassicalMechanics.poissonBracket`, phase-space functions are read as `f p q`, with the
momentum `p` first and the position `q` second.

## ii. Key results

- `ClassicalMechanics.linearObservable` : the linear observable `⟪a, q⟫ + ⟪b, p⟫`.
- `ClassicalMechanics.poissonBracket_linearObservable` : the Poisson bracket of two linear
  observables is `⟪a, b'⟫ - ⟪b, a'⟫`.

## iii. Table of contents

- A. Linear observables
- B. Poisson brackets of linear observables
- C. Products of linear observables

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 13.1 (the Poisson brackets of positions
  and momenta, and their quantum counterparts). [ref: hall2013quantum]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace

variable? {X : Type*} [HilbertConfigurationSpace X] =>
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-!

## A. Linear observables

-/

/-- The linear observable `⟪a, q⟫ + ⟪b, p⟫` on phase space. Its coefficient vector is `x = (a, b)`,
with the position coefficient `a` first and the momentum coefficient `b` second. As a phase-space
function it is read with the momentum `p` first and the position `q` second. -/
noncomputable def linearObservable (x : X × X) (p q : X) : ℝ :=
  ⟪x.1, q⟫_ℝ + ⟪x.2, p⟫_ℝ

omit [CompleteSpace X] in
lemma linearObservable_apply (x : X × X) (p q : X) :
    linearObservable x p q = ⟪x.1, q⟫_ℝ + ⟪x.2, p⟫_ℝ := rfl

/-- The gradient of a linear observable in the momentum is its momentum coefficient. -/
lemma hasGradientAt_linearObservable_momentum (x : X × X) (p q : X) :
    HasGradientAt (fun p' => linearObservable x p' q) x.2 p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [linearObservable_apply, add_comm] using ((toDual ℝ X x.2).hasFDerivAt (x := p)).add_const
    ⟪x.1, q⟫_ℝ

/-- The gradient of a linear observable in the position is its position coefficient. -/
lemma hasGradientAt_linearObservable_position (x : X × X) (p q : X) :
    HasGradientAt (fun q' => linearObservable x p q') x.1 q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [linearObservable_apply] using ((toDual ℝ X x.1).hasFDerivAt (x := q)).add_const
    ⟪x.2, p⟫_ℝ

/-!

## B. Poisson brackets of linear observables

-/

/-- The Poisson bracket of two linear observables, with coefficient vectors `x = (a, b)` and
`y = (a', b')`, is the constant `⟪a, b'⟫ - ⟪b, a'⟫` at every point of phase space. For positions
and momenta in Euclidean space these are the canonical relations `{qᵢ, pⱼ} = δᵢⱼ`. -/
@[simp]
lemma poissonBracket_linearObservable (x y : X × X) (p q : X) :
    poissonBracket (linearObservable x) (linearObservable y) p q =
      ⟪x.1, y.2⟫_ℝ - ⟪x.2, y.1⟫_ℝ :=
  poissonBracket_eq_of_hasGradientAt (hasGradientAt_linearObservable_momentum x p q)
    (hasGradientAt_linearObservable_position x p q)
    (hasGradientAt_linearObservable_momentum y p q)
    (hasGradientAt_linearObservable_position y p q)

/-- The Poisson bracket of two phase-space plane waves is minus the symplectic pairing
of their coefficients times their product. -/
lemma complexPoissonBracket_exp_linearObservable (x y : X × X) (p q : X) :
    complexPoissonBracket (fun r s => Complex.exp (Complex.I * linearObservable x r s))
      (fun r s => Complex.exp (Complex.I * linearObservable y r s)) p q =
      -((⟪x.1, y.2⟫_ℝ - ⟪x.2, y.1⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * linearObservable x p q) *
        Complex.exp (Complex.I * linearObservable y p q) := by
  rw [complexPoissonBracket_exp (hasGradientAt_linearObservable_momentum x p q)
    (hasGradientAt_linearObservable_position x p q) (hasGradientAt_linearObservable_momentum y p q)
    (hasGradientAt_linearObservable_position y p q), poissonBracket_linearObservable]

/-!

## C. Products of linear observables

-/

/-- The Poisson bracket of a quadratic monomial with a linear observable is linear. -/
lemma poissonBracket_mul_linearObservable (x y z : X × X) (p q : X) :
    poissonBracket (fun p q => linearObservable x p q * linearObservable y p q)
      (linearObservable z) p q =
      poissonBracket (linearObservable x) (linearObservable z) p q * linearObservable y p q +
      poissonBracket (linearObservable y) (linearObservable z) p q * linearObservable x p q := by
  rw [poissonBracket_mul_left (linearObservable x) (linearObservable y) _ p q
    (hasGradientAt_linearObservable_momentum x p q).differentiableAt
    (hasGradientAt_linearObservable_momentum y p q).differentiableAt
    (hasGradientAt_linearObservable_position x p q).differentiableAt
    (hasGradientAt_linearObservable_position y p q).differentiableAt,
    mul_comm (linearObservable x p q)]

/-- The Poisson bracket of two quadratic monomials pairs each factor of the first with
one factor of the second and multiplies their bracket by the two remaining factors. -/
lemma poissonBracket_mul_linearObservable_mul_linearObservable (x y z w : X × X) (p q : X) :
    poissonBracket (fun p q => linearObservable x p q * linearObservable y p q)
      (fun p q => linearObservable z p q * linearObservable w p q) p q =
      poissonBracket (linearObservable x) (linearObservable z) p q *
        (linearObservable y p q * linearObservable w p q) +
      poissonBracket (linearObservable y) (linearObservable z) p q *
        (linearObservable x p q * linearObservable w p q) +
      poissonBracket (linearObservable x) (linearObservable w) p q *
        (linearObservable y p q * linearObservable z p q) +
      poissonBracket (linearObservable y) (linearObservable w) p q *
        (linearObservable x p q * linearObservable z p q) := by
  rw [poissonBracket_mul_right _ (linearObservable z) (linearObservable w) p q
    (hasGradientAt_linearObservable_momentum z p q).differentiableAt
    (hasGradientAt_linearObservable_momentum w p q).differentiableAt
    (hasGradientAt_linearObservable_position z p q).differentiableAt
    (hasGradientAt_linearObservable_position w p q).differentiableAt,
    poissonBracket_mul_linearObservable, poissonBracket_mul_linearObservable]
  ring

end ClassicalMechanics
