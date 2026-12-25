/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.ForMathlib.LinearPMap
/-!

# The graph of a product of partially defined linear maps

## i. Overview

The product `S * T` of two partially defined linear maps applies `T` first and then `S`. It is
defined on the vectors in the domain of `T` that `T` maps into the domain of `S`. Here this is
stated in terms of graphs.

## ii. Key results

- `LinearPMap.mem_graph_mul_iff` : the graph of a product.

## iii. Table of contents

- A. The graph of a product

## iv. References

* None.

-/

@[expose] public section

namespace LinearPMap

/-!

## A. The graph of a product

-/

/-- The product `S * T` maps `x` to `z` exactly when `T` maps `x` to some `y` that `S` maps to
`z`. -/
lemma mem_graph_mul_iff {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {S T : E →ₗ.[R] E} {x z : E} :
    (x, z) ∈ (S * T).graph ↔ ∃ y, (x, y) ∈ T.graph ∧ (y, z) ∈ S.graph := by
  simp only [mem_graph_iff, mul_def]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨_, ⟨⟨u, u.2.2⟩, rfl, rfl⟩, ⟨_, mem_domain_of_mem_compRestricted_domain u⟩, rfl, rfl⟩
  · rintro ⟨_, ⟨u, rfl, rfl⟩, ⟨v, hv, rfl⟩⟩
    refine ⟨⟨u, mem_compRestricted_domain_iff.2 ⟨u.2, hv ▸ v.2⟩⟩, rfl, ?_⟩
    rw [compRestricted_apply]
    exact congrArg _ (Subtype.ext hv.symm)

end LinearPMap
