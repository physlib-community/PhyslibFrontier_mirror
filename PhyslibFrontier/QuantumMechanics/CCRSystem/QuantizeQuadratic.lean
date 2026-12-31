/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.SymmetricProduct
import Mathlib.Tactic.Module
/-!

# Symmetric quantization of finite quadratic sums

## i. Overview

A quadratic Hamiltonian can involve many products of noncommuting observables.
We symmetrize each product before taking the sum. The commutator of two such sums
is exactly `I * ℏ` times the symmetric quantization of their bracket expression.
This is an identity at every Planck parameter, without a remainder in the classical limit.

For particles, `ClassicalMechanics.QuadraticObservable.poissonBracket_evaluate_linearObservable`
identifies the classical value of that expression with the canonical Poisson bracket.
For equal-time fields see `ScalarField.poissonBracket_evaluate_smearedField`.
The latter concerns finite sums of products of separately smeared fields, not local
products of distributions.

## ii. Key results

- `CCRSystem.quantizeQuadratic` : symmetric ordering of a finite quadratic sum.
- `CCRSystem.dirac_correspondence_quantizeQuadratic` : exact correspondence for quadratic sums.

## iii. Table of contents

- A. Symmetric quantization
- B. Dirac correspondence

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21,
  pp. 86–87 (commutators and Poisson brackets). [ref: dirac_principles_1958]

-/

@[expose] public section

namespace QuantumMechanics.CCRSystem

open ClassicalMechanics Complex

variable {V ι κ : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℝ V]
  {ω : LinearMap.BilinForm ℝ V} {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-!

## A. Symmetric quantization

-/

section

variable (S : CCRSystem ω 𝒜) (A : QuadraticObservable V ι)

/-- The quantum observable obtained by symmetrically ordering each term of a quadratic sum. -/
noncomputable def quantizeQuadratic : 𝒜 :=
  ∑ i, (A.coefficient i : ℂ) • S.symmetricProduct (A.label i true) (A.label i false)

lemma quantizeQuadratic_eq : S.quantizeQuadratic A =
    ∑ i, (A.coefficient i : ℂ) • S.symmetricProduct (A.label i true) (A.label i false) := rfl

/-- The symmetric quantization of a real quadratic sum is self-adjoint. -/
@[simp]
lemma star_quantizeQuadratic [StarModule ℂ 𝒜] :
    star (S.quantizeQuadratic A) = S.quantizeQuadratic A := by
  simp [quantizeQuadratic_eq, star_sum, star_smul]

end

/-!

## B. Dirac correspondence

-/

variable {ℏ : ℝ} (S : CCRSystem (ℏ • ω) 𝒜)
  (A : QuadraticObservable V ι) (B : QuadraticObservable V κ)

/-- The commutator of a quadratic sum with a field operator is a linear combination
of field operators. -/
lemma quantizeQuadratic_commutator_apply (z : V) :
    S.quantizeQuadratic A * S z - S z * S.quantizeQuadratic A =
      (I * ℏ) • ∑ i, (A.coefficient i : ℂ) •
        ((ω (A.label i true) z : ℂ) • S (A.label i false) +
          (ω (A.label i false) z : ℂ) • S (A.label i true)) := by
  rw [quantizeQuadratic_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, S.symmetricProduct_commutator_apply,
    smul_comm]

/-- The commutator of two symmetrically ordered quadratic sums is exactly the quantized
Poisson bracket times the imaginary unit and Planck parameter. -/
lemma dirac_correspondence_quantizeQuadratic :
    S.quantizeQuadratic A * S.quantizeQuadratic B -
      S.quantizeQuadratic B * S.quantizeQuadratic A =
      (I * ℏ) • S.quantizeQuadratic (A.bracket B ω) := by
  rw [quantizeQuadratic_eq, quantizeQuadratic_eq, quantizeQuadratic_eq,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_prod_type,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, ← smul_sub,
    S.symmetricProduct_commutator_symmetricProduct]
  rw [A.sum_bracket_pair B ω (fun a x y => (a : ℂ) • S.symmetricProduct x y) i j]
  simp only [ofReal_mul]
  module

end QuantumMechanics.CCRSystem
