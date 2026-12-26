/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.SchrodingerRepresentation
public import PhyslibFrontier.QuantumMechanics.Operators.StateObservables.Variance
/-!

# The uncertainty relation of position and momentum

## i. Overview

A particle in `n` dimensions has the Hilbert space `L²(ℝⁿ)`. Its position operator along the `j`-th
axis is `𝓧 volume j`, multiplication by the `j`-th coordinate. Its momentum operator along the same
axis is `𝓟 j`, which acts as `-iℏ∂_j` on the Schwartz functions.

Position and momentum along the same axis cannot both be sharp in one state. Their standard
deviations satisfy Heisenberg's uncertainty relation `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`.

The relation follows from the canonical commutation relations. The momentum operator, and the
position operator on the Schwartz functions, are field operators of the Schrödinger representation
`CCRRepresentation.schrodingerRepresentation`. The uncertainty relation of field operators is
`CCRRepresentation.heisenberg_uncertainty`.

## ii. Key results

- `heisenberg_uncertainty_position_momentum` : Heisenberg's uncertainty relation
  `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`.

## iii. Table of contents

- A. Heisenberg's uncertainty relation

## iv. References

* Wikipedia contributors, Uncertainty principle, section Examples (the relation
  `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`, obtained from the commutator of position and momentum).
  <https://en.wikipedia.org/wiki/Uncertainty_principle#Examples>.
  [ref: wikipedia_uncertainty_principle]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 12 (the uncertainty principle).
  [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

open Constants LinearPMap MeasureTheory SpaceDHilbertSpace

/-!

## A. Heisenberg's uncertainty relation

-/

/-- In every normalised state `ψ` given by a Schwartz function, the standard deviations of the
position `𝓧 volume j` and the momentum `𝓟 j` along the `j`-th axis satisfy Heisenberg's uncertainty
relation `σ(𝓧 volume j) σ(𝓟 j) ≥ ℏ/2`. -/
lemma heisenberg_uncertainty_position_momentum {n : ℕ} (j : Fin n) (ψ : SchwartzSubmodule n)
    (hψ : ‖(ψ : SpaceDHilbertSpace n)‖ = 1) :
    ℏ / 2 ≤ standardDeviation (𝓧 volume j)
        ⟨ψ, mulOperator_domain_ge_of_hasTemperateGrowth (by fun_prop) volume ψ.2⟩ *
      standardDeviation (𝓟 j) ψ := by
  have h := (CCRRepresentation.schrodingerRepresentation n).heisenberg_uncertainty
    (Space.basis j, 0) (0, (ℏ : ℝ) • Space.basis j) ψ hψ
  have hQ := CCRRepresentation.polynomialOperator_schrodingerRepresentation_position_le j
  have hP := schrodingerRepresentationFieldOperator_zero_hbar_basis j
  rw [CCRSystem.position_eq, CCRRepresentation.polynomialOperator_ccrSystem] at hQ
  refine le_trans ?_ (h.trans_eq (congrArg₂ (· * ·)
    (standardDeviation_eq_of_le hQ ψ) (standardDeviation_eq_of_le hP.le ψ)))
  simp [abs_of_pos ℏ_pos]

end QuantumMechanics
