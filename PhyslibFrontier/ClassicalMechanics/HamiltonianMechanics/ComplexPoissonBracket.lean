/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# Complex Poisson brackets and classical plane waves

## i. Overview

The classical counterpart of a Weyl operator is a plane wave on phase space. Its phase is a
real linear observable, such as a combination of position and momentum or a smeared scalar
field. To compare the commutator directly with a classical bracket, we extend the real
Poisson bracket to complex functions. The extension is bilinear, not sesquilinear.

The chain rule works even for nonlinear phases. Differentiating each exponential gives a
factor of `i`, so the bracket is minus the bracket of the phases times the two plane waves.

## ii. Key results

- `ClassicalMechanics.complexPoissonBracket` : the bracket in terms of real and imaginary parts.
- `ClassicalMechanics.complexPoissonBracket_exp` : the bracket of two phase factors.

## iii. Table of contents

- A. Complex observables
- B. Exponentials of real observables

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Section 13.1 (Poisson brackets and
  quantization). <https://doi.org/10.1007/978-1-4614-7116-5_13>. [ref: hall2013quantum]

-/

@[expose] public section

namespace ClassicalMechanics

open Complex InnerProductSpace

variable? {X : Type*} [HilbertConfigurationSpace X] =>
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-!

## A. Complex observables

-/

/-- The Poisson bracket of complex observables on real phase space, extended by complex
bilinearity from observables with differentiable real and imaginary parts. -/
noncomputable def complexPoissonBracket (f g : X → X → ℂ) (p q : X) : ℂ :=
  (poissonBracket (fun p q => (f p q).re) (fun p q => (g p q).re) p q -
    poissonBracket (fun p q => (f p q).im) (fun p q => (g p q).im) p q : ℝ) +
  (poissonBracket (fun p q => (f p q).re) (fun p q => (g p q).im) p q +
    poissonBracket (fun p q => (f p q).im) (fun p q => (g p q).re) p q : ℝ) * I

/-- For real observables the complex Poisson bracket agrees with the real bracket. -/
@[simp]
lemma complexPoissonBracket_ofReal (f g : X → X → ℝ) (p q : X) :
    complexPoissonBracket (fun p q => f p q) (fun p q => g p q) p q =
      (poissonBracket f g p q : ℂ) := by
  simp [complexPoissonBracket, poissonBracket, gradient_fun_const]

/-!

## B. Exponentials of real observables

-/

variable {f g : X → X → ℝ} {p q fp fq gp gq : X}

/-- The Poisson bracket of two phase factors is minus their product times the Poisson
bracket of their real phases. -/
lemma complexPoissonBracket_exp
    (hfp : HasGradientAt (fun r => f r q) fp p) (hfq : HasGradientAt (f p) fq q)
    (hgp : HasGradientAt (fun r => g r q) gp p) (hgq : HasGradientAt (g p) gq q) :
    complexPoissonBracket (fun r s => cexp (I * f r s)) (fun r s => cexp (I * g r s)) p q =
      -(poissonBracket f g p q : ℂ) * cexp (I * f p q) * cexp (I * g p q) := by
  simp only [complexPoissonBracket, mul_comm I, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [poissonBracket_comp_of_hasGradientAt hfp hfq hgp hgq (Real.hasDerivAt_cos _)
      (Real.hasDerivAt_cos _),
    poissonBracket_comp_of_hasGradientAt hfp hfq hgp hgq (Real.hasDerivAt_sin _)
      (Real.hasDerivAt_sin _),
    poissonBracket_comp_of_hasGradientAt hfp hfq hgp hgq (Real.hasDerivAt_cos _)
      (Real.hasDerivAt_sin _),
    poissonBracket_comp_of_hasGradientAt hfp hfq hgp hgq (Real.hasDerivAt_sin _)
      (Real.hasDerivAt_cos _)]
  simp only [exp_ofReal_mul_I]
  push_cast
  ring_nf
  simp [I_sq]

end ClassicalMechanics
