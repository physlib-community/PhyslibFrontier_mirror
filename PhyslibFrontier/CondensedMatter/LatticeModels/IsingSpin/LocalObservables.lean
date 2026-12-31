/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.WithBoundaryCondition
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.Cylinders
/-!

# Local observables of a spin system

## i. Overview

An observable of a lattice of spins assigns a real number to every spin configuration. It is local
when it depends on the spins of finitely many sites only. The value of the spin at a site and the
product of the values of two spins are examples. Sums and products of local observables are local,
so they form an algebra.

A local observable takes finitely many values, so it is bounded. It is also a difference of two
increasing local observables, those which do not decrease when spins are flipped from down to up.
Statements about increasing observables therefore often extend to all local observables.

## ii. Key results

- `IsingSpin.localObservables` : the algebra of local observables.
- `IsingSpin.spinObservable` : the value of the spin at a site, as a local observable.
- `IsingSpin.exists_abs_le_of_mem_localObservables` : a local observable is bounded.
- `IsingSpin.exists_monotone_add_smul_sum_spinObservable` : adding a multiple of a sum of spins
  makes a local observable increasing.
- `IsingSpin.exists_monotone_sub_monotone` : a local observable is a difference of two increasing
  local observables.

## iii. Table of contents

- A. The algebra of local observables
- B. Spin flip and relabelled sites
- C. Bounds and increasing observables

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Proposition 4.14](https://arxiv.org/html/math/9905031#S4.Thmthm14) (the proof passes from
  increasing events to all local observables). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingSpin

variable {V W : Type*} {f : (V → IsingSpin) → ℝ}

/-! ## A. The algebra of local observables -/

variable (V) in
/-- The local observables of a lattice of spins, those which depend on the spins of finitely many
sites only. -/
def localObservables : Subalgebra ℝ ((V → IsingSpin) → ℝ) where
  carrier := {f | ∃ S : Finset V, DependsOn f S}
  mul_mem' := by
    classical
    rintro f g ⟨S, hf⟩ ⟨S', hg⟩
    refine ⟨S ∪ S', fun σ η h => ?_⟩
    simp only [Pi.mul_apply, hf fun x hx => h x (Finset.mem_union_left S' hx),
      hg fun x hx => h x (Finset.mem_union_right S hx)]
  add_mem' := by
    classical
    rintro f g ⟨S, hf⟩ ⟨S', hg⟩
    refine ⟨S ∪ S', fun σ η h => ?_⟩
    simp only [Pi.add_apply, hf fun x hx => h x (Finset.mem_union_left S' hx),
      hg fun x hx => h x (Finset.mem_union_right S hx)]
  algebraMap_mem' _ := ⟨∅, fun _ _ _ => rfl⟩

/-- The value of the spin at the site `x`, as a local observable. -/
noncomputable def spinObservable (x : V) : localObservables V :=
  ⟨fun σ => (σ x).toReal, {x}, fun _ _ h => congrArg toReal (h x (by simp))⟩

/-- The spin observable at the site `x` takes the value of the spin at `x`. -/
@[simp] lemma spinObservable_apply (x : V) (σ : V → IsingSpin) :
    (spinObservable x).1 σ = (σ x).toReal := rfl

/-- The product of the spins at a list of sites, counting repeated sites with multiplicity. -/
noncomputable def spinProduct (A : List V) : localObservables V :=
  (A.map spinObservable).prod

@[simp] lemma spinProduct_nil : spinProduct ([] : List V) = 1 := by
  simp [spinProduct]

@[simp] lemma spinProduct_singleton (x : V) : spinProduct [x] = spinObservable x := by
  simp [spinProduct]

lemma spinProduct_append (A B : List V) (σ : V → IsingSpin) :
    (spinProduct (A ++ B)).1 σ = (spinProduct A).1 σ * (spinProduct B).1 σ := by
  simp [spinProduct]

lemma spinProduct_cons (x : V) (A : List V) (σ : V → IsingSpin) :
    (spinProduct (x :: A)).1 σ = (σ x).toReal * (spinProduct A).1 σ := by
  simp [spinProduct]

lemma abs_spinProduct (A : List V) (σ : V → IsingSpin) :
    |(spinProduct A).1 σ| = 1 := by
  induction A with
  | nil => simp
  | cons x A ih => rw [spinProduct_cons, abs_mul, abs_toReal, ih, one_mul]

/-! ## B. Spin flip and relabelled sites -/

/-- A local observable evaluated on flipped spins is a local observable. -/
lemma comp_neg_mem_localObservables (hf : f ∈ localObservables V) :
    (fun σ => f (-σ)) ∈ localObservables V := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, fun σ η h => hS fun x hx => congrArg Neg.neg (h x hx)⟩

/-- A local observable evaluated on spins relabelled by a map `φ` of the sites is a local
observable. -/
lemma comp_comp_mem_localObservables (φ : V → W) (hf : f ∈ localObservables V) :
    (fun σ : W → IsingSpin => f (σ ∘ φ)) ∈ localObservables W := by
  classical
  obtain ⟨S, hS⟩ := hf
  exact ⟨S.image φ, fun σ η h => hS fun x hx => h (φ x) (Finset.mem_image_of_mem φ hx)⟩

/-! ## C. Bounds and increasing observables -/

/-- A local observable is bounded. -/
lemma exists_abs_le_of_mem_localObservables (hf : f ∈ localObservables V) :
    ∃ C : ℝ, ∀ σ, |f σ| ≤ C := by
  obtain ⟨S, hS⟩ := hf
  obtain ⟨C, hC⟩ := (Set.finite_range fun ρ : S → IsingSpin =>
    |f (withBoundaryCondition ρ fun _ => up)|).bddAbove
  refine ⟨C, fun σ => ?_⟩
  rw [hS fun x hx => (withBoundaryCondition_apply_of_mem (fun y : S => σ y) (fun _ => up) hx).symm]
  exact hC ⟨_, rfl⟩

open MeasureTheory in
lemma measurable_of_mem_localObservables {f : (V → IsingSpin) → ℝ}
    (hf : f ∈ localObservables V) : Measurable f := by
  classical
  obtain ⟨S, hS⟩ := hf
  let g := fun ρ : S → IsingSpin => f (withBoundaryCondition ρ fun _ => up)
  have he : f = g ∘ S.restrict := by
    funext σ
    exact hS fun x hx =>
      (withBoundaryCondition_apply_of_mem (fun y : S => σ y) (fun _ => up) hx).symm
  rw [he]
  exact (measurable_of_finite g).comp (Finset.measurable_restrict _)

open MeasureTheory in
lemma integrable_of_mem_localObservables {μ : Measure (V → IsingSpin)} [IsFiniteMeasure μ]
    {f : (V → IsingSpin) → ℝ}
    (hf : f ∈ localObservables V) : Integrable f μ := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_mem_localObservables hf
  exact Integrable.of_bound (measurable_of_mem_localObservables hf).aestronglyMeasurable C
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ)

/-- Adding a large enough multiple of the sum of the spins on finitely many sites makes a local
observable increasing. -/
lemma exists_monotone_add_smul_sum_spinObservable (f : localObservables V) :
    ∃ (S : Finset V) (C : ℝ), 0 ≤ C ∧ Monotone (f + C • ∑ x ∈ S, spinObservable x).1 := by
  obtain ⟨S, hS⟩ := f.2
  obtain ⟨C, hC⟩ := exists_abs_le_of_mem_localObservables f.2
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => up)
  set m : localObservables V := ∑ x ∈ S, spinObservable x
  have hm (σ : V → IsingSpin) : m.1 σ = ∑ x ∈ S, (σ x).toReal := by simp [m, Finset.sum_apply]
  refine ⟨S, C, hC₀, fun σ η h => ?_⟩
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases heq : ∀ x ∈ S, σ x = η x
  · rw [hS heq, hm, hm, Finset.sum_congr rfl fun x hx => congrArg toReal (heq x hx)]
  · push Not at heq
    obtain ⟨x, hx, hne⟩ := heq
    have hx₂ := toReal_sub_toReal_of_lt (lt_of_le_of_ne (h x) hne)
    have hsum : 2 ≤ m.1 η - m.1 σ := by
      rw [hm, hm, ← Finset.sum_sub_distrib, ← hx₂]
      exact Finset.single_le_sum (f := fun y => (η y).toReal - (σ y).toReal)
        (fun y _ => sub_nonneg.2 (toReal_monotone (h y))) hx
    linarith [(abs_le.1 (hC σ)).2, (abs_le.1 (hC η)).1, mul_le_mul_of_nonneg_left hsum hC₀]

/-- A local observable is the difference of two increasing local observables. -/
lemma exists_monotone_sub_monotone (f : localObservables V) :
    ∃ g h : localObservables V, Monotone g.1 ∧ Monotone h.1 ∧ f = g - h := by
  obtain ⟨S, C, hC, hf⟩ := exists_monotone_add_smul_sum_spinObservable f
  refine ⟨_, C • ∑ x ∈ S, spinObservable x, hf, fun σ η h => ?_, (add_sub_cancel_right _ _).symm⟩
  simp only [Subalgebra.coe_smul, AddSubmonoidClass.coe_finsetSum, Pi.smul_apply, Finset.sum_apply,
    spinObservable_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => toReal_monotone (h x)) hC

/-- Linear expectations on local observables agree if they agree on increasing ones. -/
lemma linearMap_eq_of_eq_on_monotone {ω η : localObservables V →ₗ[ℝ] ℝ}
    (h : ∀ f : localObservables V, Monotone f.1 → ω f = η f) : ω = η := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, k, hg, hk, rfl⟩ := exists_monotone_sub_monotone f
  rw [map_sub, map_sub, h g hg, h k hk]

end IsingSpin

end Physlib.CondensedMatter
