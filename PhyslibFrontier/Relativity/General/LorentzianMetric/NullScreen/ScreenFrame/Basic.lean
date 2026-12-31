/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.NullScreen.ScreenInner

/-!

# Orthonormal frames on null screens

## i. Overview

An orthonormal frame identifies transverse separations with columns of real numbers.
We use the positive scalar product on the quotient by the light ray.

## ii. Key results

- `ScreenFrame.repr_apply` extracts components using the screen metric.
- `ScreenFrame.dimension` counts the transverse axes.

## iii. Table of contents

- A. Orthonormal frames

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.2](https://arxiv.org/pdf/2206.05939#page=12).
  [ref: steinbauer2022singularity]

-/

@[expose] public section

open scoped Manifold ContDiff

namespace GeneralRelativity.LorentzianMetric.IsNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g : LorentzianMetric I n M} {x : M} {v : TangentSpace I x}

/-!

## A. Orthonormal frames

-/

/-- An orthonormal basis for the transverse separations of a light ray. -/
structure ScreenFrame (hv : g.IsNull v) (d : ℕ) where
  /-- The basis vectors in the null screen. -/
  basis : Module.Basis (Fin d) ℝ hv.NullScreen
  /-- The frame vectors have unit length and are mutually orthogonal. -/
  orthonormal : ∀ i j, hv.screenInner (basis i) (basis j) = if i = j then 1 else 0

namespace ScreenFrame

variable {hv : g.IsNull v} {d : ℕ} (e : ScreenFrame hv d)

/-- A transverse separation has components given by its scalar products with the
orthonormal screen frame. -/
lemma repr_apply (u : hv.NullScreen) (i : Fin d) :
    e.basis.repr u i = hv.screenInner (e.basis i) u := by
  have h : (FunLike.evalLinearMap ℝ (Fin d →₀ ℝ) i).comp e.basis.repr.toLinearMap =
      hv.screenInner (e.basis i) := by
    apply e.basis.ext
    intro j
    simp [e.orthonormal, Finsupp.single_apply]
  exact DFunLike.congr_fun h u

/-- The screen transverse to a light ray has two fewer dimensions than spacetime. -/
lemma dimension [FiniteDimensional ℝ (TangentSpace I x)] (e : ScreenFrame hv d) :
    d + 2 = Module.finrank ℝ (TangentSpace I x) := by
  simpa only [Module.finrank_eq_card_basis e.basis, Fintype.card_fin] using
    hv.finrank_nullScreen_add_two

end ScreenFrame

end GeneralRelativity.LorentzianMetric.IsNull
