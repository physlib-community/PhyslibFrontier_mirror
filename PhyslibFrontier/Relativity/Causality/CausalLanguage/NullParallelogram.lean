/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ParallelLightSignals
/-!

# Null parallelograms in the causal language

## i. Overview

An inertial observer sends light along two paths and receives both signals at a later event
on the same worldline. Each path has one reflection. We require each outgoing signal to be
parallel to the returning signal on the other path. The causal order alone expresses these
conditions, without a clock or a choice of inertial frame.

In Minkowski spacetime with positive spatial dimension the four events form a parallelogram.
Given the emission and reception events, any one reflection determines the other uniquely.
Conversely, two spacelike separated reflections of the same flash determine the reception.
The reflection events are simultaneous in the observer's rest frame. Their spatial separation
in that frame equals the elapsed inertial proper time in units with light speed one.

## ii. Key results

- `realize_nullParallelogramFormula` : the causal formula describes two reflected light paths
  with parallel opposite sides.
- `map_nullParallelogram_iff` : causal isomorphisms preserve null parallelograms.
- `nullParallelogram_iff_sub_eq_sub` : for a reflected light path with timelike separation
  between emission and reception, the opposite side has the same displacement.
- `existsUnique_nullParallelogram` : a reflected light path with timelike separated endpoints
  extends uniquely to a null parallelogram.
- `mem_interiorFutureLightCone_iff_exists_nullParallelogram` : in positive spatial dimension
  the possible receptions in null parallelograms form the chronological future of the emission.
- `existsUnique_nullParallelogram_of_not_causallyRelated` : two spacelike separated reflections
  of the same flash determine a unique reception completing a null parallelogram.
- `NullParallelogram.minkowskiProduct_sub_sub_eq_zero` : the diagonals are orthogonal.
- `NullParallelogram.minkowskiProduct_sub_sub_self_eq_neg` : the squared intervals of the
  diagonals are negatives of each other.
- `NullParallelogram.not_causallyRelated` : the reflection events are spacelike separated.

## iii. Table of contents

- A. Two reflected light paths
- B. Completion in Minkowski spacetime
- C. Intervals and simultaneity

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_add₂ map_sub₂ map_smul₂)

/-!

## A. Two reflected light paths

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- A null parallelogram with emission at `p`, reflections at `r` and `s`, and reception at `q`.
Timelike separation of emission and reception excludes paths along a single light ray. -/
def NullParallelogram (p r s q : M) : Prop :=
  q ∈ chronologicalFuture p ∧ ParallelLightSignals p r s q ∧ ParallelLightSignals p s r q

lemma nullParallelogram_iff {p r s q : M} : NullParallelogram p r s q ↔
    q ∈ chronologicalFuture p ∧ ParallelLightSignals p r s q ∧ ParallelLightSignals p s r q :=
  Iff.rfl

/-- The first-order test for a null parallelogram using only the causal order. -/
def nullParallelogramFormula {α : Type*} {n : ℕ} (p r s q : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  chronologicalFutureFormula p q ⊓
    (parallelLightSignalsFormula p r s q ⊓ parallelLightSignalsFormula p s r q)

@[simp]
lemma realize_nullParallelogramFormula {α : Type*} {n : ℕ} (p r s q : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (nullParallelogramFormula p r s q).Realize v xs ↔
      NullParallelogram (Sum.elim v xs p) (Sum.elim v xs r) (Sum.elim v xs s)
        (Sum.elim v xs q) := by
  simp [nullParallelogramFormula, nullParallelogram_iff]

/-- Causal isomorphisms preserve null parallelograms. -/
@[simp]
lemma map_nullParallelogram_iff (g : M ≃[Language.causal] N) {p r s q : M} :
    NullParallelogram (g p) (g r) (g s) (g q) ↔ NullParallelogram p r s q := by
  simp only [nullParallelogram_iff, map_mem_chronologicalFuture_iff, map_parallelLightSignals_iff]

/-- Interchanging the two reflections preserves a null parallelogram. -/
lemma NullParallelogram.swap {p r s q : M} (h : NullParallelogram p r s q) :
    NullParallelogram p s r q := by
  rw [nullParallelogram_iff] at h ⊢
  exact ⟨h.1, h.2.2, h.2.1⟩

/-!

## B. Completion in Minkowski spacetime

-/

variable {d : ℕ} {p r s q : SpaceTime (d + 1)}

/-- Opposite sides of a null parallelogram have equal displacements. -/
lemma NullParallelogram.sub_eq_sub (h : NullParallelogram p r s q) : q - s = r - p := by
  rw [nullParallelogram_iff, chronologicalFuture_eq] at h
  obtain ⟨ht, hr, hs⟩ := h
  obtain ⟨a, ha⟩ := hr.exists_sub_eq_smul_sub
  have hz := hs.minkowskiProduct_sub_sub_eq_zero
  rw [parallelLightSignals_iff, futureLightCone_eq] at hr
  have hu := (mem_futureLightConeBoundary_iff.mp hr.1).1
  have hne : ⟪r - p, q - r⟫ₘ ≠ 0 := by
    have hp := minkowskiProduct_pos_of_mem_interiorFutureLightCone ht
      (v := r - p) (by simpa [mem_futureLightConeBoundary_iff] using hr.1)
      (sub_ne_zero.mpr hr.2.1)
    rw [← sub_add_sub_cancel q r p, map_add₂, hu, add_zero, minkowskiProduct_symm] at hp
    exact hp.ne'
  have he : ⟪q - s, q - r⟫ₘ = ⟪r - p, q - r⟫ₘ := by
    rw [← sub_sub_sub_cancel_right q s p, map_sub₂, hz, sub_zero,
      ← sub_add_sub_cancel q r p, map_add₂]
    rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at hs
    rw [(mem_futureLightConeBoundary_iff.mp hs.2.2.1).1, zero_add]
  rw [ha, map_smul₂, smul_eq_mul, mul_eq_right₀ hne] at he
  rw [ha, he, one_smul]

/-- A reflected signal between timelike separated events completes a null parallelogram
exactly when the opposite side repeats the outgoing displacement. -/
lemma nullParallelogram_iff_sub_eq_sub (ht : q ∈ interiorFutureLightCone p)
    (hr : r ∈ futureLightConeBoundary p) (hq : q ∈ futureLightConeBoundary r) :
    NullParallelogram p r s q ↔ q - s = r - p := by
  refine ⟨NullParallelogram.sub_eq_sub, fun he => ?_⟩
  have hn := (mem_interiorFutureLightCone_iff_causallyFollows_and_notMem.mp ht).2
  have hrp : r ≠ p := by rintro rfl; exact hn hq
  have hqr : q ≠ r := by rintro rfl; exact hn hr
  have he' : s - p = q - r := by
    rw [← sub_sub_cancel q s, he]
    abel
  have hs : s ∈ futureLightConeBoundary p := by
    rwa [mem_futureLightConeBoundary_iff, he', ← mem_futureLightConeBoundary_iff]
  have hsp : s ≠ p := sub_ne_zero.mp (he' ▸ sub_ne_zero.mpr hqr)
  rw [nullParallelogram_iff, chronologicalFuture_eq]
  refine ⟨ht, ?_, (parallelLightSignals_iff_exists_sub_eq_smul_sub hs hsp hq hqr).mpr
    ⟨1, by rw [one_smul, he']⟩⟩
  simpa only [← he, add_sub_cancel] using parallelLightSignals_add_sub hr hrp s

/-- Each reflected light path between timelike separated events extends uniquely to a null
parallelogram. -/
lemma existsUnique_nullParallelogram (ht : q ∈ interiorFutureLightCone p)
    (hr : r ∈ futureLightConeBoundary p) (hq : q ∈ futureLightConeBoundary r) :
    ∃! s, NullParallelogram p r s q := by
  simp only [nullParallelogram_iff_sub_eq_sub ht hr hq]
  refine ⟨q - (r - p), sub_sub_cancel _ _, fun s hs => ?_⟩
  rw [← hs, sub_sub_cancel]

/-- In positive spatial dimension the possible receptions of a null parallelogram form the
chronological future of the emission. -/
lemma mem_interiorFutureLightCone_iff_exists_nullParallelogram :
    q ∈ interiorFutureLightCone p ↔ ∃ r s, NullParallelogram p r s q := by
  constructor
  · intro ht
    obtain ⟨r, hr, hq⟩ := exists_mem_futureLightConeBoundary_of_causallyFollows
      (mem_interiorFutureLightCone_iff_causallyFollows_and_notMem.mp ht).1
    exact ⟨r, (existsUnique_nullParallelogram ht hr hq).exists⟩
  · rintro ⟨r, s, h⟩
    rw [nullParallelogram_iff, chronologicalFuture_eq] at h
    exact h.1

/-- Two spacelike separated reflections of the same flash determine a unique reception
completing a null parallelogram. -/
lemma existsUnique_nullParallelogram_of_not_causallyRelated
    (hr : r ∈ futureLightConeBoundary p) (hs : s ∈ futureLightConeBoundary p)
    (hrs : ¬ causallyRelated r s) : ∃! q, NullParallelogram p r s q := by
  let q := s + (r - p)
  have he : q - s = r - p := add_sub_cancel_left _ _
  have he' : q - r = s - p := by
    rw [← sub_add_cancel q s, he]
    abel
  have hqr : q ∈ futureLightConeBoundary r := by
    rwa [mem_futureLightConeBoundary_iff, he', ← mem_futureLightConeBoundary_iff]
  have hqs : q ∈ futureLightConeBoundary s := by
    rwa [mem_futureLightConeBoundary_iff, he, ← mem_futureLightConeBoundary_iff]
  have ht : q ∈ interiorFutureLightCone p := by
    have hpr := causallyFollows_of_mem_futureLightConeBoundary hr
    have hrq := causallyFollows_of_mem_futureLightConeBoundary hqr
    rw [mem_interiorFutureLightCone_iff_causallyFollows_and_notMem]
    exact ⟨causallyFollows_trans hpr hrq, fun h => hrs
      (causallyRelated_of_mem_futureLightConeBoundary h hpr hrq
        (causallyFollows_of_mem_futureLightConeBoundary hs)
        (causallyFollows_of_mem_futureLightConeBoundary hqs))⟩
  refine ⟨q, (nullParallelogram_iff_sub_eq_sub ht hr hqr).mpr he, fun x hx => ?_⟩
  exact sub_left_inj.mp (hx.sub_eq_sub.trans he.symm)

/-!

## C. Intervals and simultaneity

-/

/-- The two reflections in a null parallelogram are simultaneous in the rest frame of the
inertial observer travelling from emission to reception. -/
lemma NullParallelogram.minkowskiProduct_sub_sub_eq_zero (h : NullParallelogram p r s q) :
    ⟪q - p, r - s⟫ₘ = 0 := by
  have he := h.sub_eq_sub
  rw [nullParallelogram_iff] at h
  obtain ⟨_, hr, hs⟩ := h
  rw [parallelLightSignals_iff, futureLightCone_eq] at hr hs
  rw [← sub_add_sub_cancel q s p, he, ← sub_sub_sub_cancel_right r s p,
    map_add₂, map_sub, map_sub _ (r - p) (s - p), (mem_futureLightConeBoundary_iff.mp hr.1).1,
    (mem_futureLightConeBoundary_iff.mp hs.1).1, minkowskiProduct_symm]
  ring

/-- The squared intervals along the two diagonals of a null parallelogram are negatives of
one another. -/
lemma NullParallelogram.minkowskiProduct_sub_sub_self_eq_neg (h : NullParallelogram p r s q) :
    ⟪r - s, r - s⟫ₘ = -⟪q - p, q - p⟫ₘ := by
  have he := h.sub_eq_sub
  rw [nullParallelogram_iff] at h
  obtain ⟨_, hr, hs⟩ := h
  rw [parallelLightSignals_iff, futureLightCone_eq] at hr hs
  rw [← sub_add_sub_cancel q s p, he, ← sub_sub_sub_cancel_right r s p,
    map_sub₂, map_sub, map_sub _ (r - p) (s - p), map_add₂, map_add, map_add,
    (mem_futureLightConeBoundary_iff.mp hr.1).1, (mem_futureLightConeBoundary_iff.mp hs.1).1]
  ring

/-- Neither reflection in a null parallelogram can causally influence the other. -/
lemma NullParallelogram.not_causallyRelated (h : NullParallelogram p r s q) :
    ¬ causallyRelated r s := by
  have he := h.swap.minkowskiProduct_sub_sub_self_eq_neg
  rw [nullParallelogram_iff, chronologicalFuture_eq] at h
  rw [← minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated]
  exact he.trans_lt (neg_neg_of_pos (mem_interiorFutureLightCone_iff.mp h.1).1)

end FirstOrder.Language.causal
