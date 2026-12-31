/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.NullScreen.ScreenTidalOperator
public import PhyslibFrontier.Relativity.General.LorentzianMetric.NullScreen.ScreenFrame.Basic
public import PhyslibFrontier.Relativity.General.JacobiMatrixOn

/-!

# Tidal matrices in orthonormal screen frames

## i. Overview

An orthonormal frame identifies transverse separations with columns of real numbers.
In this frame the tidal matrix is symmetric and its trace is the full spacetime
trace. For the curvature contraction along a null geodesic this is precisely the
Ricci curvature in the null direction. Thus the null convergence condition supplies
the sign needed for focusing without a separate hypothesis on the matrix trace.

We assume the component equations of geodesic deviation, as appropriate in a
parallel frame. We do not construct a parallel frame or assume a connection here.

## ii. Key results

- `ScreenFrame.trace_tidalMatrix` identifies the trace in an orthonormal frame.
- `ScreenFrame.exists_det_eq_zero` gives focusing from spacetime trace data.

## iii. Table of contents

- A. Tidal components
- B. Geodesic deviation and focusing

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.2](https://arxiv.org/pdf/2206.05939#page=12).
  [ref: steinbauer2022singularity]

-/

@[expose] public section

open scoped Manifold ContDiff Matrix.Norms.Operator
open Set

namespace GeneralRelativity.LorentzianMetric.IsNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

variable? {M : Type*} [SpacetimeManifold I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g : LorentzianMetric I n M} {x : M} {v : TangentSpace I x}

namespace ScreenFrame

variable {hv : g.IsNull v} {d : ℕ} (e : ScreenFrame hv d)

/-!

## A. Tidal components

-/

variable (R : Module.End ℝ (TangentSpace I x)) (hR : R v = 0)
  (hs : ∀ u z, g.inner x (R u) z = g.inner x u (R z))

/-- The matrix of a self-adjoint tidal operator annihilating the light ray's velocity,
expressed in an orthonormal screen frame. -/
noncomputable def tidalMatrix (hR : R v = 0)
    (hs : ∀ u z, g.inner x (R u) z = g.inner x u (R z)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix e.basis e.basis (hv.screenTidalOperator R hR hs)

include hR hs

lemma tidalMatrix_apply (i j : Fin d) :
    e.tidalMatrix R hR hs i j =
      hv.screenInner (e.basis i) (hv.screenTidalOperator R hR hs (e.basis j)) := by
  rw [tidalMatrix, LinearMap.toMatrix_apply, repr_apply]

/-- The tidal matrix maps the components of a transverse displacement to those
of its tidal image. -/
lemma tidalMatrix_mulVec_repr (u : hv.NullScreen) :
    (e.tidalMatrix R hR hs).mulVec (e.basis.repr u) =
      e.basis.repr (hv.screenTidalOperator R hR hs u) := by
  rw [tidalMatrix, LinearMap.toMatrix_mulVec_repr]

/-- The tidal matrix acts separately on each column of a matrix of transverse separations. -/
lemma tidalMatrix_mul (u : Fin d → hv.NullScreen) :
    e.tidalMatrix R hR hs * Matrix.of (fun i j => e.basis.repr (u j) i) =
      Matrix.of (fun i j => e.basis.repr (hv.screenTidalOperator R hR hs (u j)) i) := by
  ext i j
  exact congrFun (e.tidalMatrix_mulVec_repr R hR hs (u j)) i

/-- Applying the tidal matrix before or after changing orthonormal screen axes gives
the same tidal image of a transverse displacement in the new frame. -/
lemma tidalMatrix_mul_toMatrix (f : ScreenFrame hv d) :
    e.tidalMatrix R hR hs * LinearMap.toMatrix f.basis e.basis LinearMap.id =
      LinearMap.toMatrix f.basis e.basis LinearMap.id * f.tidalMatrix R hR hs := by
  rw [tidalMatrix, tidalMatrix, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
    LinearMap.comp_id, LinearMap.id_comp]

/-- The tidal matrix in an orthonormal screen frame is symmetric. -/
lemma isSymm_tidalMatrix : (e.tidalMatrix R hR hs).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, tidalMatrix_apply, tidalMatrix_apply]
  exact congrFun (congrFun (hv.isSymm_screenTidalOperator R hR hs e.basis).eq i) j

/-- The tidal matrix on the screen has the same trace as the spacetime tidal operator. -/
lemma trace_tidalMatrix [FiniteDimensional ℝ (TangentSpace I x)] :
    (e.tidalMatrix R hR hs).trace = LinearMap.trace ℝ _ R := by
  rw [← hv.trace_screenTidalOperator R hR hs, LinearMap.trace_eq_matrix_trace ℝ e.basis]
  rfl

/-- The tidal trace does not depend on the choice of orthonormal screen axes. -/
lemma trace_tidalMatrix_eq [FiniteDimensional ℝ (TangentSpace I x)] (f : ScreenFrame hv d) :
    (e.tidalMatrix R hR hs).trace = (f.tidalMatrix R hR hs).trace := by
  rw [trace_tidalMatrix, trace_tidalMatrix]

omit hR hs

/-!

## B. Geodesic deviation and focusing

-/

section AlongCurve

variable {γ : ℝ → M} {k : ∀ t, TangentSpace I (γ t)} {hk : ∀ t, g.IsNull (k t)}
  (frame : ∀ t, ScreenFrame (hk t) d)
  (curvature : ∀ t, Module.End ℝ (TangentSpace I (γ t)))
  (hray : ∀ t, curvature t (k t) = 0)
  (hadj : ∀ t u z, g.inner (γ t) (curvature t u) z = g.inner (γ t) u (curvature t z))
  {A V : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ} {a b : ℝ}

/-- The component equations for separation and relative velocity in orthonormal
screen frames give a Jacobi system for self-adjoint tidal curvature. -/
lemma jacobiMatrixOn_tidalMatrix (hd : 0 < d)
    (hvel : ∀ t ∈ s, HasDerivWithinAt A (V t) s t)
    (hacc : ∀ t ∈ s, HasDerivWithinAt V
      (-((frame t).tidalMatrix (curvature t) (hray t) (hadj t) * A t)) s t) :
    JacobiMatrixOn A V (fun t => (frame t).tidalMatrix (curvature t) (hray t) (hadj t)) s :=
  ⟨hd, fun t _ => (frame t).isSymm_tidalMatrix _ _ _, hvel, hacc⟩

variable [∀ t, FiniteDimensional ℝ (TangentSpace I (γ t))]

/-- With nonnegative spacetime tidal trace, an initially converging twist-free Jacobi beam
focuses within the number of transverse dimensions divided by the magnitude of its initial
expansion, provided the beam exists that long. -/
lemma exists_det_eq_zero (hd : 0 < d)
    (hvel : ∀ t ∈ Icc a b, HasDerivWithinAt A (V t) (Icc a b) t)
    (hacc : ∀ t ∈ Icc a b, HasDerivWithinAt V
      (-((frame t).tidalMatrix (curvature t) (hray t) (hadj t) * A t)) (Icc a b) t)
    (htrace : ∀ t ∈ Ioo a b, 0 ≤ LinearMap.trace ℝ _ (curvature t))
    (hw : (V a).transpose * A a = (A a).transpose * V a)
    (hA : (A a).det ≠ 0) (ha : (V a * (A a)⁻¹).trace < 0)
    (hb : a - d / (V a * (A a)⁻¹).trace ≤ b) :
    ∃ t ∈ Ioc a (a - d / (V a * (A a)⁻¹).trace), (A t).det = 0 := by
  have h := jacobiMatrixOn_tidalMatrix frame curvature hray hadj hd hvel hacc
  refine h.exists_det_eq_zero hw (fun t ht => ?_) hA ha hb
  rw [trace_tidalMatrix]
  exact htrace t ht

end AlongCurve

end ScreenFrame

end GeneralRelativity.LorentzianMetric.IsNull
