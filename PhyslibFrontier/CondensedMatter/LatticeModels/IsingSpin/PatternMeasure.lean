/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.CylinderObservable
public import Mathlib.MeasureTheory.Constructions.Projective
/-!

# Finite spin distributions from local expectations

## i. Overview

The expectations of pattern indicators give the weights of spin configurations on a finite
region. For a normalised state preserving pointwise inequalities these weights give probability
measures that agree on overlapping regions.

## ii. Key results

- `IsingSpin.patternMeasure` : the distribution of spins in a finite region.
- `IsingSpin.isProjectiveMeasureFamily_patternMeasure` : consistency under restriction.

## iii. Table of contents

- A. Pattern weights and consistency

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingSpin

open MeasureTheory

variable {V : Type}

/-! ## A. Pattern weights and consistency -/

variable (ω : localObservables V →ₗ[ℝ] ℝ)

/-- The finite spin distribution obtained by assigning each pattern the expectation of
its indicator in a local state, with negative weights clipped to zero for general functionals. -/
noncomputable def patternMeasure (S : Finset V) : Measure (S → IsingSpin) :=
  Measure.sum fun ρ => ENNReal.ofReal (ω (cylinderObservable S {ρ})) • Measure.dirac ρ

variable (hmono : ∀ {f g : localObservables V}, f.1 ≤ g.1 → ω f ≤ ω g)

include hmono in
lemma patternMeasure_apply (S : Finset V) (A : Set (S → IsingSpin)) :
    patternMeasure ω S A = ENNReal.ofReal (ω (cylinderObservable S A)) := by
  classical
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hS : DependsOn (cylinderObservable S A).1 S := by
    intro σ τ h
    exact congrArg (A.indicator (fun _ => (1 : ℝ))) (funext fun x : S => h x x.2)
  rw [patternMeasure, Measure.sum_apply _ hA, tsum_fintype,
    eq_sum_cylinderObservable _ hS, map_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro ρ _
    have hr : S.restrict (withBoundaryCondition ρ fun _ => up) = ρ := by
      funext x
      exact withBoundaryCondition_apply_coe _ _ _
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, map_smul,
      smul_eq_mul, cylinderObservable_apply, hr]
    by_cases h : ρ ∈ A <;> simp [h]
  · intro ρ _
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (map_cylinderObservable_nonneg ω hmono S {ρ})

include hmono in
lemma isProjectiveMeasureFamily_patternMeasure :
    IsProjectiveMeasureFamily (α := fun _ : V => IsingSpin) (patternMeasure ω) := by
  intro S R h
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA,
    patternMeasure_apply ω hmono, patternMeasure_apply ω hmono]
  rfl

variable (hone : ω 1 = 1)

include hone hmono in
lemma isProbabilityMeasure_patternMeasure (S : Finset V) :
    IsProbabilityMeasure (patternMeasure ω S) := by
  constructor
  have h : cylinderObservable S Set.univ = 1 := by
    ext σ
    simp [cylinderObservable_apply]
  rw [patternMeasure_apply ω hmono, h, hone, ENNReal.ofReal_one]

end Physlib.CondensedMatter.IsingSpin
