/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.LocalObservables
/-!

# Indicators of finite spin patterns

## i. Overview

A cylinder event specifies a set of allowed patterns on finitely many sites. Its indicator
is a local observable. Indicators of individual patterns suffice to test equality of states.

## ii. Key results

- `IsingSpin.cylinderObservable` : the indicator of a cylinder event.
- `IsingSpin.eq_sum_cylinderObservable` : expansion of a local observable in pattern indicators.

## iii. Table of contents

- A. Cylinder events
- B. Expansion in spin patterns

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingSpin

variable {V : Type}

/-! ## A. Cylinder events -/

/-- The indicator that the spins in a finite region belong to a specified set of patterns. -/
noncomputable def cylinderObservable (S : Finset V) (A : Set (S → IsingSpin)) :
    localObservables V :=
  ⟨fun σ => A.indicator (fun _ => (1 : ℝ)) (S.restrict σ), S, by
    intro σ τ h
    exact congrArg (A.indicator (fun _ => (1 : ℝ))) (funext fun x : S => h x x.2)⟩

lemma cylinderObservable_apply (S : Finset V) (A : Set (S → IsingSpin)) (σ : V → IsingSpin) :
    (cylinderObservable S A).1 σ = A.indicator (fun _ => (1 : ℝ)) (S.restrict σ) := rfl

/-! ## B. Expansion in spin patterns -/

/-- A local observable is a weighted sum of indicators of individual spin patterns. -/
lemma eq_sum_cylinderObservable (f : localObservables V) {S : Finset V}
    (hS : DependsOn f.1 S) [DecidableEq V] :
    f = ∑ ρ : S → IsingSpin, f.1 (withBoundaryCondition ρ fun _ => up) •
      cylinderObservable S {ρ} := by
  ext σ
  let ev : localObservables V →ₗ[ℝ] ℝ :=
    (LinearMap.proj σ).comp (localObservables V).val.toLinearMap
  have hev (g : localObservables V) : g.1 σ = ev g := rfl
  rw [hev, hev, map_sum]
  simp only [map_smul]
  simp only [← hev, cylinderObservable_apply]
  rw [Finset.sum_eq_single (S.restrict σ)]
  · simp only [Set.indicator_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]
    exact hS fun x hx =>
      (withBoundaryCondition_apply_of_mem (fun y : S => σ y) (fun _ => up) hx).symm
  · intro ρ _ hρ
    rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (Ne.symm hρ)), smul_zero]
  · simp

lemma map_cylinderObservable_nonneg (ω : localObservables V →ₗ[ℝ] ℝ)
    (hmono : ∀ {f g : localObservables V}, f.1 ≤ g.1 → ω f ≤ ω g)
    (S : Finset V) (A : Set (S → IsingSpin)) :
    0 ≤ ω (cylinderObservable S A) := by
  rw [← map_zero ω]
  apply hmono
  intro σ
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Agreement on individual spin patterns implies agreement on all local observables. -/
lemma linearMap_eq_of_eq_on_cylinderObservable {ω η : localObservables V →ₗ[ℝ] ℝ}
    (h : ∀ (S : Finset V) (ρ : S → IsingSpin),
      ω (cylinderObservable S {ρ}) = η (cylinderObservable S {ρ})) : ω = η := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨S, hS⟩ := f.2
  rw [eq_sum_cylinderObservable f hS]
  simp only [map_sum, map_smul, h]

end Physlib.CondensedMatter.IsingSpin
