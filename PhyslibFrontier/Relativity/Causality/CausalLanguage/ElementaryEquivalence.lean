/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ThreeLightDirections
/-!

# Elementary equivalence of causal structures

## i. Overview

Two causal structures are elementarily equivalent if they satisfy the same causal sentences.
Minkowski spacetimes with one and with more spatial dimensions disagree on whether every flash can
reach three receivers at pairwise spacelike separated events.

## ii. Key results

- `FirstOrder.Language.causal.not_elementarilyEquivalent_spaceTime_one_spaceTime` : Minkowski
  spacetime with one spatial dimension differs from those with more dimensions even when
  compared only by sentences about cause and effect.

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

end causal

end FirstOrder.Language
