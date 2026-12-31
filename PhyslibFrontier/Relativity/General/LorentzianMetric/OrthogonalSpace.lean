/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhyslibFrontier.Relativity.General.LorentzianMetric.IsNull

/-!

# Orthogonal spaces in spacetime

## i. Overview

The displacements orthogonal to a light ray include the ray direction itself.
We define the orthogonal space for any tangent vector.

## ii. Key results

- `apply_mem_orthogonalSpace` locates the image of a self-adjoint map.
- `IsNull.finrank_orthogonalSpace_add_one` gives the dimension for a null vector.

## iii. Table of contents

- A. Orthogonal displacements
- B. Dimension for a null vector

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

variable (g : LorentzianMetric I n M) {x : M} (v : TangentSpace I x)

/-!

## A. Orthogonal displacements

-/

/-- The hyperplane orthogonal to a nonzero tangent vector, or the whole tangent space
for the zero vector. -/
noncomputable def orthogonalSpace : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (g.inner x v).toLinearMap

variable {g v} {w : TangentSpace I x}

lemma mem_orthogonalSpace_iff : w ∈ g.orthogonalSpace v ↔ g.inner x v w = 0 := Iff.rfl

variable
  (R : Module.End ℝ (TangentSpace I x)) (hR : R v = 0)
  (hs : ∀ u z, g.inner x (R u) z = g.inner x u (R z))

include hR hs in
lemma apply_mem_orthogonalSpace (u : TangentSpace I x) : R u ∈ g.orthogonalSpace v := by
  rw [mem_orthogonalSpace_iff, ← hs, hR, map_zero]
  rfl

namespace IsNull

variable (hv : g.IsNull v)

/-!

## B. Dimension for a null vector

-/

include hv in
lemma finrank_orthogonalSpace_add_one [FiniteDimensional ℝ (TangentSpace I x)] :
    finrank ℝ (g.orthogonalSpace v) + 1 = finrank ℝ (TangentSpace I x) := by
  obtain ⟨u, hu⟩ := g.exists_isTimelike x
  have hne : g.inner x v u ≠ 0 := by
    rw [g.inner_comm]
    exact hu.inner_ne_zero_of_isNull hv
  have hr : LinearMap.range (g.inner x v).toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨(a / g.inner x v u) • u, ?_⟩
    exact (g.inner_smul_right _ _ _).trans (div_mul_cancel₀ a hne)
  have h := (g.inner x v).toLinearMap.finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, add_comm] at h
  exact h

end IsNull

end LorentzianMetric

end GeneralRelativity
