/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.StateObservables.Variance
/-!

# Variance of an observable on a smaller domain

## i. Overview

An unbounded observable `T` is defined only on some states of the Hilbert space, its domain. It is
often studied first on a smaller domain, for example on the Schwartz functions. This gives a
restriction `S` of `T`, written `S ≤ T`.

In a state of the smaller domain, the expectation values, variances and standard deviations of `S`
and `T` agree. In these states, an uncertainty relation proved for the restriction therefore also
holds for the observable itself.

## ii. Key results

- `LinearPMap.expectedValue_eq_of_le` : the expectation values agree.
- `LinearPMap.variance_eq_of_le` : the variances agree.
- `LinearPMap.standardDeviation_eq_of_le` : the standard deviations agree.

## iii. Table of contents

- A. Observables on a smaller domain

## iv. References

* Wikipedia contributors, Uncertainty principle, section Mathematical formalism (the expectation
  value and the standard deviation of an observable).
  <https://en.wikipedia.org/wiki/Uncertainty_principle#Mathematical_formalism>.
  [ref: wikipedia_uncertainty_principle]

-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S T : H →ₗ.[ℂ] H}

/-!

## A. Observables on a smaller domain

-/

/-- Restricting an observable to a smaller domain does not change its expectation value in a state
`ψ` of that domain. -/
lemma expectedValue_eq_of_le (h : S ≤ T) (ψ : S.domain) :
    expectedValue S ψ = expectedValue T ⟨ψ, h.1 ψ.2⟩ := by
  rw [expectedValue_eq_re_inner, expectedValue_eq_re_inner, h.2 (y := ⟨ψ, h.1 ψ.2⟩) rfl]

/-- Restricting an observable to a smaller domain does not change its variance in a state `ψ` of
that domain. -/
lemma variance_eq_of_le (h : S ≤ T) (ψ : S.domain) :
    variance S ψ = variance T ⟨ψ, h.1 ψ.2⟩ := by
  rw [variance_eq_norm_sub_sq, variance_eq_norm_sub_sq, expectedValue_eq_of_le h,
    h.2 (y := ⟨ψ, h.1 ψ.2⟩) rfl]

/-- Restricting an observable to a smaller domain does not change its standard deviation in a state
`ψ` of that domain. -/
lemma standardDeviation_eq_of_le (h : S ≤ T) (ψ : S.domain) :
    standardDeviation S ψ = standardDeviation T ⟨ψ, h.1 ψ.2⟩ := by
  rw [standardDeviation_eq_sqrt_variance, standardDeviation_eq_sqrt_variance, variance_eq_of_le h]

end LinearPMap
