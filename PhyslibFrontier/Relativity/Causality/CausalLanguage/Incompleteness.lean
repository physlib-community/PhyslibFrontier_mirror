/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.ModelTheory.Satisfiability
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ElementaryEquivalence
/-!

# Incompleteness of the causal axioms

## i. Overview

A complete theory decides every sentence in its language. The causal axioms admit Minkowski
spacetimes with different spatial dimensions. These models disagree on whether every flash can
reach three receivers at pairwise spacelike separated events.

## ii. Key results

- `FirstOrder.Language.causalTheory.not_isComplete` : the causal axioms leave some sentences
  undecided.

## iii. Table of contents

- A. Incompleteness of the causal axioms

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-!

## A. Incompleteness of the causal axioms

-/

/-- The causal axioms do not decide every sentence of the causal language. -/
lemma causalTheory.not_isComplete : ¬ causalTheory.IsComplete := by
  intro h
  exact causal.not_elementarilyEquivalent_spaceTime_one_spaceTime 0
    (h.models_elementarily_equivalent (SpaceTime 1) (SpaceTime 2))

end FirstOrder.Language
