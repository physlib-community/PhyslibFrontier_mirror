/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.LightConeSwap
import PhyslibFrontier.Mathematics.ForMathlib.Order.Hom.Interpolation
/-!

# Finite configurations in one spatial dimension

## i. Overview

In one spatial dimension the two light cone coordinates each order a finite collection of
labelled events, allowing ties. A causal automorphism relates two configurations exactly
when these orders agree, possibly after interchanging the two light directions throughout
one configuration. This criterion requires only comparisons between the given events.
In particular, it does not require finding functions on the whole real line.

Every formula of the causal language therefore depends only on these comparisons up to
interchange. For example, no formula distinguishes two finite sequences of events along
future-directed timelike trajectories with the same ordered labels. Even the relative
spacing of the events along an inertial trajectory is invisible to the causal language.

## ii. Key results

- `SpaceTime.exists_map_eq_iff_lightConeCoordinates_le_iff_le` : in one spatial dimension
  the two orders of light cone coordinates up to interchange classify finite configurations
  under causal automorphisms.
- `SpaceTime.realize_iff_of_lightConeCoordinates_le_iff_le` : in one spatial dimension the
  two coordinate orders up to interchange determine every causal formula on finitely many events.
- `SpaceTime.exists_map_eq_of_forall_lt_mem_interiorFutureLightCone` : in one spatial dimension
  a causal automorphism relates any two finite timelike sequences with the same ordered labels.
- `SpaceTime.realize_iff_of_forall_lt_mem_interiorFutureLightCone` : in one spatial dimension
  no causal formula distinguishes finite timelike sequences with the same ordered labels.

## iii. Table of contents

- A. Classification by comparisons
- B. Timelike sequences

## iv. References

-/

@[expose] public section

open FirstOrder Language Lorentz.Vector

namespace SpaceTime

variable {ι : Type*} [Finite ι] {p q : ι → SpaceTime 1}

/-!

## A. Classification by comparisons

-/

/-- In one spatial dimension a causal automorphism relates two finite configurations exactly
when the orders of their light cone coordinates agree up to interchange. -/
lemma exists_map_eq_iff_lightConeCoordinates_le_iff_le :
    (∃ e : SpaceTime 1 ≃[Language.causal] SpaceTime 1, ∀ i, e (p i) = q i) ↔
      let u := lightConeCoordinates ∘ p
      let v := lightConeCoordinates ∘ q
      ((∀ i j, (u i).1 ≤ (u j).1 ↔ (v i).1 ≤ (v j).1) ∧
       (∀ i j, (u i).2 ≤ (u j).2 ↔ (v i).2 ≤ (v j).2)) ∨
      ((∀ i j, (u i).2 ≤ (u j).2 ↔ (v i).1 ≤ (v j).1) ∧
       (∀ i j, (u i).1 ≤ (u j).1 ↔ (v i).2 ≤ (v j).2)) := by
  rw [exists_map_eq_iff_lightConeCoordinates]
  simp only [exists_or]
  exact or_congr
    (OrderIso.exists_forall_eq_prodCongr_apply_iff (x := lightConeCoordinates ∘ p)
      (y := lightConeCoordinates ∘ q))
    (OrderIso.exists_forall_eq_prodCongr_apply_iff (x := fun i => (lightConeCoordinates (p i)).swap)
      (y := lightConeCoordinates ∘ q))

/-- In one spatial dimension finite configurations with matching light cone coordinate orders
up to interchange satisfy the same causal formulas. -/
lemma realize_iff_of_lightConeCoordinates_le_iff_le (φ : Language.causal.Formula ι)
    (h : let u := lightConeCoordinates ∘ p
         let v := lightConeCoordinates ∘ q
         ((∀ i j, (u i).1 ≤ (u j).1 ↔ (v i).1 ≤ (v j).1) ∧
          (∀ i j, (u i).2 ≤ (u j).2 ↔ (v i).2 ≤ (v j).2)) ∨
         ((∀ i j, (u i).2 ≤ (u j).2 ↔ (v i).1 ≤ (v j).1) ∧
          (∀ i j, (u i).1 ≤ (u j).1 ↔ (v i).2 ≤ (v j).2))) :
    φ.Realize p ↔ φ.Realize q := by
  obtain ⟨e, he⟩ := (exists_map_eq_iff_lightConeCoordinates_le_iff_le (p := p) (q := q)).mpr h
  rw [← StrongHomClass.realize_formula e φ, show e ∘ p = q from funext he]

/-!

## B. Timelike sequences

-/

variable [LinearOrder ι]

/-- In one spatial dimension any two finite future-directed timelike sequences with the same
ordered labels are related by a causal automorphism. -/
lemma exists_map_eq_of_forall_lt_mem_interiorFutureLightCone
    (hp : ∀ i j, i < j → p j ∈ interiorFutureLightCone (p i))
    (hq : ∀ i j, i < j → q j ∈ interiorFutureLightCone (q i)) :
    ∃ e : SpaceTime 1 ≃[Language.causal] SpaceTime 1, ∀ i, e (p i) = q i := by
  have mono (r : ι → SpaceTime 1)
      (hr : ∀ i j, i < j → r j ∈ interiorFutureLightCone (r i)) :
      StrictMono (fun i => (lightConeCoordinates (r i)).1) ∧
      StrictMono (fun i => (lightConeCoordinates (r i)).2) := by
    simp only [mem_interiorFutureLightCone_iff_lightConeCoordinates_lt] at hr
    exact ⟨fun i j h => (hr i j h).1, fun i j h => (hr i j h).2⟩
  obtain ⟨hp₁, hp₂⟩ := mono p hp
  obtain ⟨hq₁, hq₂⟩ := mono q hq
  apply exists_map_eq_iff_lightConeCoordinates_le_iff_le.mpr
  exact Or.inl ⟨fun _ _ => hp₁.le_iff_le.trans hq₁.le_iff_le.symm,
    fun _ _ => hp₂.le_iff_le.trans hq₂.le_iff_le.symm⟩

/-- In one spatial dimension every causal formula has the same truth value on all finite
future-directed timelike sequences with the same ordered labels. -/
lemma realize_iff_of_forall_lt_mem_interiorFutureLightCone (φ : Language.causal.Formula ι)
    (hp : ∀ i j, i < j → p j ∈ interiorFutureLightCone (p i))
    (hq : ∀ i j, i < j → q j ∈ interiorFutureLightCone (q i)) :
    φ.Realize p ↔ φ.Realize q := by
  obtain ⟨e, he⟩ := exists_map_eq_of_forall_lt_mem_interiorFutureLightCone hp hq
  rw [← StrongHomClass.realize_formula e φ, show e ∘ p = q from funext he]

end SpaceTime
