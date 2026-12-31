/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.OrthogonalSpace

/-!

# The screen of a null ray

## i. Overview

At one event on a light ray, take the vectors orthogonal to its velocity. Two such
vectors describe the same transverse separation if they differ by a multiple of the
velocity. The quotient by this line is the screen. It has a positive definite scalar
product even though the original orthogonal hyperplane has a null direction.

## ii. Key results

- `IsNull.finrank_nullScreen_add_two` gives the number of transverse directions.

## iii. Table of contents

- A. Transverse separations
- B. Dimension

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.2, equation (3.3),
  <https://arxiv.org/pdf/2206.05939#page=12>. [ref: steinbauer2022singularity]

-/

@[expose] public section

open scoped Manifold ContDiff

namespace GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace LorentzianMetric

open Module

variable {g : LorentzianMetric I n M} {x : M} {v : TangentSpace I x}

/-!

## A. Transverse separations

-/

namespace IsNull

variable (hv : g.IsNull v)

/-- The velocity of a light ray as a vector in its own orthogonal hyperplane. -/
noncomputable def generator : g.orthogonalSpace v :=
  ⟨v, mem_orthogonalSpace_iff.mpr hv.inner_self_eq_zero⟩

@[simp]
lemma coe_generator : (hv.generator : TangentSpace I x) = v := rfl

/-- The space of transverse separations at an event on a light ray. -/
abbrev NullScreen := (g.orthogonalSpace v) ⧸ (ℝ ∙ hv.generator)

/-- Projection of orthogonal displacements onto the screen of a light ray. -/
noncomputable def screenProjection : g.orthogonalSpace v →ₗ[ℝ] hv.NullScreen :=
  (ℝ ∙ hv.generator).mkQ

lemma screenProjection_surjective : Function.Surjective hv.screenProjection :=
  Submodule.mkQ_surjective _

/-- Only displacements along the light ray have zero transverse separation. -/
lemma screenProjection_eq_zero_iff (u : g.orthogonalSpace v) :
    hv.screenProjection u = 0 ↔ ∃ c : ℝ, (u : TangentSpace I x) = c • v := by
  rw [screenProjection, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h.symm,
    fun h => Subtype.ext h.symm⟩

/-- Orthogonal displacements have the same transverse separation precisely when their
difference is along the light ray. -/
lemma screenProjection_eq_iff (u z : g.orthogonalSpace v) :
    hv.screenProjection u = hv.screenProjection z ↔
      ∃ c : ℝ, (u : TangentSpace I x) - z.val = c • v := by
  rw [← sub_eq_zero, ← map_sub, hv.screenProjection_eq_zero_iff]
  rfl

/-!

## B. Dimension

-/

/-- The screen has two fewer dimensions than spacetime. -/
lemma finrank_nullScreen_add_two [FiniteDimensional ℝ (TangentSpace I x)] :
    finrank ℝ hv.NullScreen + 2 = finrank ℝ (TangentSpace I x) := by
  have hn : hv.generator ≠ 0 := fun h => hv.ne_zero (congrArg Subtype.val h)
  have h := (ℝ ∙ hv.generator).finrank_quotient_add_finrank
  rw [finrank_span_singleton hn] at h
  exact (congrArg (· + 1) h).trans hv.finrank_orthogonalSpace_add_one

end IsNull

end LorentzianMetric

end GeneralRelativity
