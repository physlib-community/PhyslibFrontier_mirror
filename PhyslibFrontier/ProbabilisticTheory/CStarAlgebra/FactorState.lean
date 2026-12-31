/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.State

/-!
# Factor states

## i. Overview

In a factor state no nontrivial central observable survives in the weak operator
closure of the GNS representation. To test centrality it suffices to commute with
each represented operator since multiplication by a fixed operator is weakly continuous.

## ii. Key results

* `ProbabilisticTheory.State.IsFactor` defines a factor state.

## iii. Table of contents

- A. Central observables

## iv. References

* None.
-/

@[expose] public section

namespace ProbabilisticTheory.State

open ContinuousLinearMapWOT

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Central observables -/

/-- A factor state has only scalar central observables in the weak operator closure
of its GNS representation. -/
def IsFactor (ω : (ofCStarAlgebra 𝒜).State) : Prop :=
  ∀ T : ω.extend.GNS →L[ℂ] ω.extend.GNS, IsSelfAdjoint T → ofCLM T ∈ ω.gnsWeakClosure →
    (∀ A, Commute T (ω.extend.gnsStarAlgHom A)) → ∃ c : ℂ, T = c • 1

/-- A central observable acts by a scalar in the GNS representation of a factor state. -/
lemma IsFactor.exists_gnsStarAlgHom_eq_smul {ω : (ofCStarAlgebra 𝒜).State} (hf : ω.IsFactor)
    (X : selfAdjoint 𝒜) (hc : ∀ A, Commute (X : 𝒜) A) :
    ∃ c : ℂ, ω.extend.gnsStarAlgHom X = c • 1 :=
  hf _ (X.property.map ω.extend.gnsStarAlgHom)
    ((ω.mem_gnsWeakClosure_iff _).mpr (subset_closure ⟨X, rfl⟩))
    (fun A => (hc A).map ω.extend.gnsStarAlgHom)

end ProbabilisticTheory.State
