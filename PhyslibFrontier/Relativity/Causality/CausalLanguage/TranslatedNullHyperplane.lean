/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ParallelLightSignals
import PhyslibFrontier.Mathematics.ForMathlib.Data.Sum.Basic
/-!

# Translated null hyperplanes in the causal language

## i. Overview

A plane light wave has a family of parallel wavefronts. Given one light signal and a third
event, we can specify the wavefront through that event by sending a parallel signal from it.
We express this construction by a causal formula.

In Minkowski spacetime with at least one spatial dimension, the choice of parallel signal does
not matter. Membership tests whether an arbitrary displacement is orthogonal to the original
light signal. Hence every causal automorphism preserves this orthogonality even when neither
endpoint of the displacement lies on the original ray. No origin needs to be fixed.

## ii. Key results

- `realize_translatedNullHyperplaneFormula` : a causal formula defines the translated null
  hyperplane in any causal structure.
- `mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero` : in positive spatial
  dimension the translated null hyperplane in Minkowski spacetime tests orthogonality to a
  light signal.
- `translatedNullHyperplane_eq_nullHyperplane` : in Minkowski spacetime of positive spatial
  dimension any parallel signal from the chosen event gives the same null hyperplane.
- `minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff_of_mem_futureLightConeBoundary` :
  causal automorphisms in positive
  spatial dimension preserve orthogonality of any displacement to a light signal in Minkowski
  spacetime.

## iii. Table of contents

- A. A wavefront through a specified event
- B. Orthogonality to a light signal in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime

/-!

## A. A wavefront through a specified event

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- The translate through the event `r` of the null hyperplane of the light ray through
`p` and `q`. We take the union of the null hyperplanes of rays carrying parallel signals
from `r` so the construction makes sense even in structures without unique parallels. -/
def translatedNullHyperplane (p q r : M) : Set M :=
  {x | ∃ s, ParallelLightSignals p q r s ∧ x ∈ nullHyperplane r s}

lemma mem_translatedNullHyperplane_iff {p q r x : M} :
    x ∈ translatedNullHyperplane p q r ↔
      ∃ s, ParallelLightSignals p q r s ∧ x ∈ nullHyperplane r s := Iff.rfl

/-- A causal formula testing membership in the translated null hyperplane by quantifying over
receptions of parallel light signals. -/
def translatedNullHyperplaneFormula {α : Type*} {n : ℕ} (p q r x : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let lift (i : α ⊕ Fin n) := i.map id Fin.castSucc
  let s : α ⊕ Fin (n + 1) := .inr (Fin.last n)
  ∃' (parallelLightSignalsFormula (lift p) (lift q) (lift r) s ⊓
    nullHyperplaneFormula (lift r) s (lift x))

@[simp]
lemma realize_translatedNullHyperplaneFormula {α : Type*} {n : ℕ} (p q r x : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (translatedNullHyperplaneFormula p q r x).Realize v xs ↔
      Sum.elim v xs x ∈ translatedNullHyperplane (Sum.elim v xs p) (Sum.elim v xs q)
        (Sum.elim v xs r) := by
  simp [translatedNullHyperplaneFormula, mem_translatedNullHyperplane_iff,
    Sum.elim_map_apply, Fin.snoc_comp_castSucc]

/-- Causal isomorphisms preserve translated null hyperplanes. -/
@[simp]
lemma map_mem_translatedNullHyperplane_iff (g : M ≃[Language.causal] N) {p q r x : M} :
    g x ∈ translatedNullHyperplane (g p) (g q) (g r) ↔ x ∈ translatedNullHyperplane p q r := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, x])
    (translatedNullHyperplaneFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Orthogonality to a light signal in Minkowski spacetime

-/

variable {d : ℕ} {p q r s x : SpaceTime (d + 1)}

/-- A displacement from the event through which a light signal’s null hyperplane is translated
ends in the translated hyperplane exactly
when the displacement is orthogonal to the original light signal. -/
lemma mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero
    (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p) :
    x ∈ translatedNullHyperplane p q r ↔ ⟪x - r, q - p⟫ₘ = 0 := by
  rw [mem_translatedNullHyperplane_iff]
  constructor
  · rintro ⟨s, h, hx⟩
    obtain ⟨c, hc⟩ := h.exists_sub_eq_smul_sub
    rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at h
    obtain ⟨_, _, hr, hs, _⟩ := h
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hs (sub_eq_zero.mp (by simpa using hc))
    rwa [SpaceTime.mem_nullHyperplane_iff hr hs, hc, map_smul, smul_eq_mul, mul_eq_zero,
      or_iff_right hc0] at hx
  · intro hx
    have h := parallelLightSignals_add_sub hp hq r
    refine ⟨_, h, ?_⟩
    rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at h
    obtain ⟨_, _, hr, hs, _⟩ := h
    rwa [SpaceTime.mem_nullHyperplane_iff hr hs, add_sub_cancel_left]

/-- All signals parallel to a chosen light signal and emitted from the event through which its
null hyperplane is translated determine the same null hyperplane in Minkowski spacetime. -/
lemma translatedNullHyperplane_eq_nullHyperplane (h : ParallelLightSignals p q r s) :
    translatedNullHyperplane p q r = nullHyperplane r s := by
  ext x
  refine ⟨?_, fun hx => mem_translatedNullHyperplane_iff.mpr ⟨s, h, hx⟩⟩
  obtain ⟨c, hc⟩ := h.exists_sub_eq_smul_sub
  rw [parallelLightSignals_iff, futureLightCone_eq, futureLightCone_eq] at h
  obtain ⟨hp, hq, hr, hs, _⟩ := h
  rw [mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero hp hq,
    SpaceTime.mem_nullHyperplane_iff hr hs, hc, map_smul]
  intro hx
  rw [hx, _root_.smul_zero]

/-- Causal automorphisms of Minkowski spacetime preserve orthogonality of arbitrary
displacements to nontrivial light signals. -/
lemma minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff_of_mem_futureLightConeBoundary
    (g : SpaceTime (d + 1) ≃[Language.causal] SpaceTime (d + 1))
    (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p) :
    ⟪g x - g r, g q - g p⟫ₘ = 0 ↔ ⟪x - r, q - p⟫ₘ = 0 := by
  rw [← mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero hp hq,
    ← map_mem_translatedNullHyperplane_iff g,
    mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero
      ((map_mem_futureLightConeBoundary_iff g).mpr hp) (g.injective.ne hq)]

end FirstOrder.Language.causal
