/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.PatternMeasure
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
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
- `IsingSpin.existsUnique_localState` : reconstruction by Kolmogorov extension.

## iii. Table of contents

- A. Integrating local observables
- B. Finite marginals
- C. Reconstructing a distribution from local expectations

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

/-! ## C. Reconstructing a distribution from local expectations -/

variable (ω : localObservables V →ₗ[ℝ] ℝ)
  (hmono : ∀ {f g : localObservables V}, f.1 ≤ g.1 → ω f ≤ ω g) (hone : ω 1 = 1)

include hone hmono in
/-- Every normalised local spin state preserving pointwise inequalities is represented by
one probability distribution on the full lattice. -/
lemma existsUnique_localState :
    ∃! μ : Measure (V → IsingSpin), ∃ _ : IsProbabilityMeasure μ, localState μ = ω := by
  let : TopologicalSpace IsingSpin := ⊥
  let : DiscreteTopology IsingSpin := ⟨rfl⟩
  let : BorelSpace IsingSpin := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
  let := isProbabilityMeasure_patternMeasure ω hmono hone
  have hp := isProjectiveMeasureFamily_patternMeasure ω hmono
  let P := projectiveLimit _ hp
  have he : localState P = ω := by
    apply linearMap_eq_of_eq_on_cylinderObservable
    intro S ρ
    have h : P.map S.restrict = patternMeasure ω S := isProjectiveLimit_projectiveLimit hp S
    rw [localState_cylinderObservable, h, Measure.real, patternMeasure_apply ω hmono,
      ENNReal.toReal_ofReal]
    exact map_cylinderObservable_nonneg ω hmono S {ρ}
  refine ⟨P, ⟨inferInstance, he⟩, ?_⟩
  rintro ν ⟨hν, h⟩
  exact localState_injective (h.trans he.symm)

end Physlib.CondensedMatter.IsingSpin
