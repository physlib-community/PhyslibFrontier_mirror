/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Commutation in the weak operator topology

## i. Overview

The set of operators commuting with a fixed operator is closed in the weak operator topology.
So an operator in the weak operator closure of a set commutes with every operator that commutes
with the whole set.

## ii. Key results

- `ContinuousLinearMapWOT.commute_of_mem_closure` : commutation passes to weak operator limits.

## iii. Table of contents

- A. Limits of commuting operators

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.4.2, Theorem 2.4.11](https://doi.org/10.1007/978-3-662-02520-8_2) (the bicommutant
  theorem, where the commutant is closed in the weak topology). [ref: bratteli_robinson_1]
-/

@[expose] public section

namespace ContinuousLinearMapWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Limits of commuting operators -/

/-- An operator in the weak operator closure of a set commutes with every operator that commutes
with the whole set. -/
lemma commute_of_mem_closure {s : Set (H →L[ℂ] H)} {R S : H →L[ℂ] H}
    (hs : ∀ T ∈ s, Commute T R) (hS : ofCLM S ∈ closure (ofCLM '' s)) : Commute S R := by
  have h := closure_minimal (t := Set.centralizer {ofCLM R}) (by
    rintro _ ⟨T, hT, rfl⟩ _ rfl
    exact congrArg ofCLM (hs T hT).symm.eq) (Set.isClosed_centralizer _) hS (ofCLM R) rfl
  exact (congrArg toCLM h).symm

end ContinuousLinearMapWOT
