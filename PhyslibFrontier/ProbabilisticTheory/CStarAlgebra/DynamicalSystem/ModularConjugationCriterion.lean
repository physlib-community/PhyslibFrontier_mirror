/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.RightAction

/-!
# Equilibrium criterion for modular conjugation

## i. Overview

A self-adjoint operator in the GNS commutant of a KMS state can represent a
weighted component of that state. Its commutation with modular conjugation tests
whether the component is in equilibrium at the same inverse temperature.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState.isKMSState_iff_commute_modularConjugation`
  characterizes equilibrium by commutation with modular conjugation.

## iii. Table of contents

- A. Equilibrium at the reference inverse temperature

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.2, Theorem 2.5.14](https://doi.org/10.1007/978-3-662-02520-8_2) (the Tomita–Takesaki
  theorem, on modular conjugation and the commutant). [ref: bratteli_robinson_1]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3, Theorem 5.3.30](https://doi.org/10.1007/978-3-662-03444-6_3) (the structure of the set of equilibrium
  states). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Constants Complex
open scoped CStarAlgebra ComplexOrder InnerProductSpace

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {τ : CStarDynamicalSystem 𝒜} {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}
  (h : τ.IsKMSState β ω)

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom

/-! ## A. Equilibrium at the reference inverse temperature -/

variable {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}
  {ρ : (ofCStarAlgebra 𝒜).State} {p : ℂ}

/-- For a state represented up to nonzero scale by a self-adjoint operator in the
GNS commutant of a KMS state, equilibrium at the same inverse temperature is equivalent
to commutation of that operator with modular conjugation. -/
lemma IsKMSState.isKMSState_iff_commute_modularConjugation (hp : p ≠ 0)
    (hs : IsSelfAdjoint T) (hc : ∀ A, Commute T (π₀ A))
    (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A) :
    τ.IsKMSState β ρ ↔ Function.Commute T h.modularConjugation :=
  ⟨h.commute_modularConjugation_of_isKMSState hs hc he, fun hj =>
    h.isKMSState_of_commute_rightAction hp hc he
      (h.commute_rightAction_of_commute_modularConjugation hc hj)⟩

end CStarDynamicalSystem
