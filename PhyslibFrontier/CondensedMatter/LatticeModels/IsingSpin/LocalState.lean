/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.CylinderObservable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!

# Local expectations of a spin distribution

## i. Overview

A distribution on configurations determines a linear functional on local observables.
Conversely, these expectations determine every finite marginal and hence the distribution
on the product sigma algebra, even if the set of sites is uncountable.

## ii. Key results

- `IsingSpin.localState` : integration of local observables.
- `IsingSpin.localState_injective` : local expectations determine the distribution.

## iii. Table of contents

- A. Integrating local observables
- B. Finite marginals

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingSpin

open MeasureTheory

variable {V : Type} {μ ν : Measure (V → IsingSpin)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-! ## A. Integrating local observables -/

/-- The local expectations of a spin distribution, extended to finite measures. -/
noncomputable def localState (μ : Measure (V → IsingSpin)) [IsFiniteMeasure μ] :
    localObservables V →ₗ[ℝ] ℝ where
  toFun f := ∫ σ, f.1 σ ∂μ
  map_add' f g := integral_add (integrable_of_mem_localObservables f.2)
    (integrable_of_mem_localObservables g.2)
  map_smul' c f := integral_smul c f.1

lemma localState_apply (f : localObservables V) :
    localState μ f = ∫ σ, f.1 σ ∂μ := rfl

@[simp] lemma localState_one (μ : Measure (V → IsingSpin)) [IsProbabilityMeasure μ] :
    localState μ 1 = 1 := by
  simp [localState_apply]

lemma localState_mono {f g : localObservables V} (h : f.1 ≤ g.1) :
    localState μ f ≤ localState μ g :=
  integral_mono (integrable_of_mem_localObservables f.2)
    (integrable_of_mem_localObservables g.2) h

/-! ## B. Finite marginals -/

/-- The expectation of a pattern indicator gives its weight in the finite marginal. -/
lemma localState_cylinderObservable (S : Finset V) (A : Set (S → IsingSpin)) :
    localState μ (cylinderObservable S A) = (μ.map S.restrict).real A := by
  classical
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [localState_apply, Measure.real, Measure.map_apply (Finset.measurable_restrict _) hA]
  exact integral_indicator_one (hA.preimage (Finset.measurable_restrict _))

/-- Two spin distributions with identical local expectations have identical finite marginals. -/
lemma map_restrict_eq_of_localState_eq (h : localState μ = localState ν) (S : Finset V) :
    μ.map S.restrict = ν.map S.restrict := by
  ext A
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  rw [← Measure.real, ← Measure.real, ← localState_cylinderObservable,
    ← localState_cylinderObservable, h]

/-- Local expectations determine the spin distribution on the product sigma algebra. -/
lemma localState_injective (h : localState μ = localState ν) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun S => μ.map S.restrict)
  · exact fun _ => rfl
  · exact fun S => map_restrict_eq_of_localState_eq h.symm S

end Physlib.CondensedMatter.IsingSpin
