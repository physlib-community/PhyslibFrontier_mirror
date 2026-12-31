/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Data.Sum.Basic
/-!

# Evaluating functions on a sum type

## i. Overview

When a function is given separately on the two summands, a map of the summands can be
absorbed into the two branches. This is useful for evaluating assignments after reindexing.

## ii. Key results

- `Sum.elim_map_apply` : evaluation after mapping both summands is evaluation with the
  two composite functions.

## iii. Table of contents

- A. Evaluation after mapping both summands

## iv. References

-/

public section

namespace Sum

/-!

## A. Evaluation after mapping both summands

-/

lemma elim_map_apply {α β γ δ ε : Type*} (f : γ → ε) (g : δ → ε) (u : α → γ) (v : β → δ)
    (x : α ⊕ β) : Sum.elim f g (x.map u v) = Sum.elim (f ∘ u) (g ∘ v) x := by
  cases x <;> rfl

end Sum
