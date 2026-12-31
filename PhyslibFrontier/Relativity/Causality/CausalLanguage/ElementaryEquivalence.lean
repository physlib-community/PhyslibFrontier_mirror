/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.NullHyperplaneDimensionBound
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ThreeLightDirections
/-!

# Elementary equivalence of causal structures

## i. Overview

Two causal structures are elementarily equivalent if they satisfy the same causal sentences.
Minkowski spacetimes with one and with more spatial dimensions disagree on whether every flash can
reach three receivers at pairwise spacelike separated events.
More generally, among Minkowski spacetimes of positive spatial dimension, agreement on all
causal sentences is equivalent to equality of dimension. The minimum number of null hyperplanes
needed to isolate an event distinguishes any two different dimensions.

## ii. Key results

- `FirstOrder.Language.causal.not_elementarilyEquivalent_spaceTime_one_spaceTime` : Minkowski
  spacetime with one spatial dimension differs from those with more dimensions even when
  compared only by sentences about cause and effect.

- `FirstOrder.Language.causal.elementarilyEquivalent_spaceTime_iff` : in positive spatial
  dimension the causal sentences true in Minkowski spacetime determine its dimension.

## iii. Table of contents

- A. Models that disagree on a causal sentence

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-!

## A. Models that disagree on a causal sentence

-/

namespace causal

/-- The causal language distinguishes Minkowski spacetime with one spatial dimension from
Minkowski spacetime with at least two. -/
lemma not_elementarilyEquivalent_spaceTime_one_spaceTime (d : ℕ) :
    ¬ (SpaceTime 1 ≅[Language.causal] SpaceTime (d + 2)) := by
  intro h
  exact not_spaceTime_one_realize_threeLightDirections
    ((elementarilyEquivalent_iff.mp h threeLightDirections).mpr
      (spaceTime_realize_threeLightDirections d))

/-- Two Minkowski spacetimes of positive spatial dimension agree on all causal sentences
exactly when they have the same dimension. -/
lemma elementarilyEquivalent_spaceTime_iff {d e : ℕ} :
    (SpaceTime (d + 1) ≅[Language.causal] SpaceTime (e + 1)) ↔ d = e := by
  constructor
  · intro h
    have hle (n : ℕ) : d + 2 ≤ n ↔ e + 2 ≤ n := by
      simpa only [spaceTime_realize_nullHyperplaneDimensionBound_iff] using
        elementarilyEquivalent_iff.mp h (nullHyperplaneDimensionBound n)
    exact Nat.add_right_cancel (le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl))
  · rintro rfl
    exact elementarilyEquivalent_iff.mpr fun _ => Iff.rfl

end causal

end FirstOrder.Language
