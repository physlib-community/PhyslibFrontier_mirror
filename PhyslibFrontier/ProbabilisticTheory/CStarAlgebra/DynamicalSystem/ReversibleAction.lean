/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Reversible
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.State.Symmetry
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.Basic

/-!
# Time evolution as a group of reversible transformations

## i. Overview

The time evolution of a C⋆-dynamical system can always be undone, by evolving back in time. So
evolution over each time is a reversible transformation of the observables. Evolution over the
time `s + t` is the composite of the evolutions over `t` and `s`. This makes the evolution an
action of the group of real times on the observables.

A state is stationary if this action leaves it invariant. In the Heisenberg picture this means
that no expectation value changes in time. The correlations of two operators in a stationary state
only depend on the difference of their times.

## ii. Key results

* `CStarDynamicalSystem.reversibleAction` is the time evolution as a group of reversible
  transformations.
* `CStarDynamicalSystem.isInvariant_reversibleAction_iff` says that a state is stationary exactly
  when the expectation value of every operator is constant in time.
* `CStarDynamicalSystem.extend_evolution_mul_evolution` says that correlations in a stationary
  state only depend on time differences.

## iii. Table of contents

- A. The action of time
- B. Stationary states

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., invariance of a state under the time evolution,
  [§2.2, equation (2.9)](https://arxiv.org/html/math-ph/0204023v1#S2.E9).
  [ref: birke_frohlich_kms]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  (τ : CStarDynamicalSystem 𝒜)

/-! ## A. The action of time -/

/-- The time evolution of the observables as an action of the group of real times by reversible
transformations. -/
noncomputable def reversibleAction :
    Multiplicative ℝ →* Reversible (ofCStarAlgebra 𝒜) (ofCStarAlgebra 𝒜) where
  toFun t := Channel.reversibleOfStarAlgEquiv (τ t.toAdd)
  map_one' := Reversible.ext fun A => Subtype.ext (τ.apply_zero A)
  map_mul' s t := Reversible.ext fun A => Subtype.ext (τ.apply_add s.toAdd t.toAdd A)

/-- The action of the time `t` on an observable is its evolution over the time `t`. -/
@[simp] lemma coe_reversibleAction_apply (t : Multiplicative ℝ) (A : selfAdjoint 𝒜) :
    ((τ.reversibleAction t A : selfAdjoint 𝒜) : 𝒜) = τ t.toAdd A := rfl

/-! ## B. Stationary states -/

/-- A state is stationary exactly when the expectation value of every operator is constant in
time. -/
lemma isInvariant_reversibleAction_iff {ω : (ofCStarAlgebra 𝒜).State} :
    ω.IsInvariant τ.reversibleAction ↔ ∀ (t : ℝ) (A : 𝒜), ω.extend (τ t A) = ω.extend A := by
  refine ⟨fun h t A => ?_, fun h t => ?_⟩
  · have hω : ω.comap (Channel.ofStarAlgHom (τ t).toStarAlgHom) = ω := by
      ext B
      exact (DFunLike.congr_fun (h (.ofAdd t)) (τ.reversibleAction (.ofAdd t) B)).symm.trans
        (congrArg ω (Reversible.symm_apply_apply _ B))
    simpa [State.extend_comap] using DFunLike.congr_fun (congrArg State.extend hω) A
  · ext B
    rw [State.reversible_smul_apply, ← Complex.ofReal_inj, ← State.extend_apply,
      ← State.extend_apply, ← h t.toAdd, ← coe_reversibleAction_apply, Reversible.apply_symm_apply]

/-- In a stationary state the correlation of two operators at the times `s` and `t` only depends
on the time difference `t - s`. -/
lemma extend_evolution_mul_evolution {ω : (ofCStarAlgebra 𝒜).State}
    (h : ω.IsInvariant τ.reversibleAction) (s t : ℝ) (A B : 𝒜) :
    ω.extend (τ s A * τ t B) = ω.extend (A * τ (t - s) B) := by
  rw [← τ.isInvariant_reversibleAction_iff.mp h s (A * τ (t - s) B), map_mul (τ s), ← apply_add,
    add_sub_cancel]

end CStarDynamicalSystem
