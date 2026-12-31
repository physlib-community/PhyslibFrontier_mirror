/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.NullScreen.ScreenInner
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Trace

/-!

# Tidal forces on the null screen

## i. Overview

The curvature operator sending a displacement to its curvature contraction with
two copies of the null velocity is self-adjoint and kills that velocity. We take
these two algebraic properties as hypotheses, without assuming a connection.
They suffice to induce a symmetric tidal form on the screen. Its components in
an orthonormal frame give the symmetric matrix used in the screen Jacobi equation.

## ii. Key results

- `IsNull.screenTidalOperator` acts on transverse separation classes.
- `IsNull.isSelfAdjoint_screenTidalOperator` gives symmetry for the screen metric.
- `IsNull.isSymm_screenTidalOperator` gives symmetry of the covariant components.

## iii. Table of contents

- A. Descent to the screen
- B. Symmetry of the tidal form
- C. Trace on the screen

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 3.2, equation (3.4),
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
  (R : Module.End ℝ (TangentSpace I x)) (hR : R v = 0)
  (hs : ∀ u z, g.inner x (R u) z = g.inner x u (R z))

/-!

## A. Descent to the screen

-/

namespace IsNull

variable (hv : g.IsNull v)

/-- The tidal operator on transverse separations induced by a self-adjoint curvature
contraction `R` annihilating the null velocity. -/
noncomputable def screenTidalOperator (hR : R v = 0)
    (hs : ∀ u z, g.inner x (R u) z = g.inner x u (R z)) :
    Module.End ℝ hv.NullScreen := by
  let f := R.codRestrict (g.orthogonalSpace v) (apply_mem_orthogonalSpace R hR hs)
  refine (ℝ ∙ hv.generator).mapQ _ (f.domRestrict _) ?_
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply Submodule.mem_comap.mpr
  have hz : f hv.generator = 0 := Subtype.ext hR
  exact hz.symm ▸ (Submodule.zero_mem (ℝ ∙ hv.generator))

include hR hs in
lemma screenTidalOperator_screenProjection (u : g.orthogonalSpace v) :
    hv.screenTidalOperator R hR hs (hv.screenProjection u) =
      hv.screenProjection ⟨R u, apply_mem_orthogonalSpace R hR hs u⟩ := rfl

/-!

## B. Symmetry of the tidal form

-/

include hR hs

/-- The tidal coupling of two transverse separations can be computed directly from
orthogonal representatives in spacetime. -/
lemma screenInner_screenTidalOperator_screenProjection (u z : g.orthogonalSpace v) :
    hv.screenInner (hv.screenProjection u)
      (hv.screenTidalOperator R hR hs (hv.screenProjection z)) = g.inner x u (R z) := by
  rw [hv.screenTidalOperator_screenProjection, hv.screenInner_screenProjection]

/-- The induced tidal operator is self-adjoint for the screen metric. -/
lemma isSelfAdjoint_screenTidalOperator :
    hv.screenInner.IsSelfAdjoint (hv.screenTidalOperator R hR hs) := by
  intro a b
  obtain ⟨u, rfl⟩ := hv.screenProjection_surjective a
  obtain ⟨z, rfl⟩ := hv.screenProjection_surjective b
  exact hs u z

/-- The covariant components of the tidal operator are symmetric in any screen frame. -/
lemma isSymm_screenTidalOperator {d : ℕ} (e : Fin d → hv.NullScreen) :
    (Matrix.of fun i j => hv.screenInner (e i) (hv.screenTidalOperator R hR hs (e j))).IsSymm := by
  ext i j
  exact (hv.screenInner_comm _ _).trans (hv.isSelfAdjoint_screenTidalOperator R hR hs (e i) (e j))

/-!

## C. Trace on the screen

-/

/-- The screen tidal trace equals the full spacetime trace of the tidal operator. -/
lemma trace_screenTidalOperator [FiniteDimensional ℝ (TangentSpace I x)] :
    LinearMap.trace ℝ _ (hv.screenTidalOperator R hR hs) = LinearMap.trace ℝ _ R := by
  let f := R.codRestrict (g.orthogonalSpace v) (apply_mem_orthogonalSpace R hR hs)
  let i := (g.orthogonalSpace v).subtype
  have hk : ℝ ∙ hv.generator ≤ LinearMap.ker (f.comp i) := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact LinearMap.mem_ker.mpr (Subtype.ext hR)
  let l := (ℝ ∙ hv.generator).liftQ (f.comp i) hk
  have he : hv.screenTidalOperator R hR hs = hv.screenProjection.comp l := by
    apply LinearMap.ext
    intro a
    obtain ⟨u, rfl⟩ := hv.screenProjection_surjective a
    rfl
  rw [he, LinearMap.trace_comp_comm']
  exact LinearMap.trace_comp_comm' i f

end IsNull

end LorentzianMetric

end GeneralRelativity
