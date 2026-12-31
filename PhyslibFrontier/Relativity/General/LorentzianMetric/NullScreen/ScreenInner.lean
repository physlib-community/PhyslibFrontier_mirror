/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import PhyslibFrontier.Relativity.General.LorentzianMetric.NullScreen.Basic

/-!

# The metric on the null screen

## i. Overview

Adding a multiple of the null velocity to an orthogonal displacement does not
change its scalar product with another orthogonal displacement. The spacetime
metric therefore gives a scalar product on transverse separations.

## ii. Key results

- `IsNull.screenInner_self_pos` gives positivity on nonzero screen vectors.

## iii. Table of contents

- A. Screen metric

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

variable {g : LorentzianMetric I n M} {x : M} {v : TangentSpace I x}

namespace IsNull

variable (hv : g.IsNull v)

/-!

## A. Screen metric

-/

/-- The scalar product of transverse separations induced by the spacetime metric. -/
noncomputable def screenInner : hv.NullScreen →ₗ[ℝ] hv.NullScreen →ₗ[ℝ] ℝ := by
  let b : g.orthogonalSpace v →ₗ[ℝ] g.orthogonalSpace v →ₗ[ℝ] ℝ :=
    { toFun := fun u => (g.inner x u).toLinearMap.domRestrict _
      map_add' := fun u z => by ext; simp
      map_smul' := fun c u => by ext; simp }
  refine LinearMap.liftQ₂ _ _ b ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun u => mem_orthogonalSpace_iff.mp u.property
  · apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun u => (g.inner_comm u.val v).trans
      (mem_orthogonalSpace_iff.mp u.property)

@[simp]
lemma screenInner_screenProjection (u z : g.orthogonalSpace v) :
    hv.screenInner (hv.screenProjection u) (hv.screenProjection z) = g.inner x u z := rfl

/-- The screen scalar product is symmetric. -/
lemma screenInner_comm (a b : hv.NullScreen) : hv.screenInner a b = hv.screenInner b a := by
  obtain ⟨u, rfl⟩ := hv.screenProjection_surjective a
  obtain ⟨z, rfl⟩ := hv.screenProjection_surjective b
  exact g.inner_comm u.val z.val

/-- Every nonzero transverse separation has positive squared length. -/
lemma screenInner_self_pos {a : hv.NullScreen} (ha : a ≠ 0) : 0 < hv.screenInner a a := by
  obtain ⟨u, rfl⟩ := hv.screenProjection_surjective a
  rw [hv.screenInner_screenProjection]
  exact hv.inner_self_pos_of_inner_eq_zero (mem_orthogonalSpace_iff.mp u.property)
    (not_exists.mp (mt (hv.screenProjection_eq_zero_iff u).mpr ha))

end IsNull

end LorentzianMetric

end GeneralRelativity
