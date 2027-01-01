/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
/-!

# The velocity of a curve in a manifold

## i. Overview

The velocity of a curve `γ : 𝕜 → M` in a manifold at the parameter `t` is the tangent vector
`dγ/dt` at the point `γ t`. For `𝕜 = ℝ` it is the usual velocity of a moving point.

The curve is studied on a set `s` of parameters, often an interval. The velocity
`velocityWithin I γ s t` uses only the points `γ r` with `r` in `s`. At an end of an interval it is
the one-sided derivative.

The velocity depends on the parameter of the curve. If the parameter `t` is replaced by `f t`, the
velocity is multiplied by the derivative of `f`.

A differentiable map `f` sends the curve to the curve `f ∘ γ`. The velocity of this image is the
derivative of `f` applied to the velocity of `γ`. In a coordinate chart around `γ t`, the velocity
at `t` is the ordinary derivative of the coordinates of the curve.

## ii. Key results

- `Manifold.velocityWithin` : the velocity of a curve in a manifold.
- `Manifold.velocityWithin_add_smul` : the velocity of uniform motion along a straight line.
- `Manifold.velocityWithin_comp` : a change of parameter multiplies the velocity by the derivative
  of the new parameter.
- `Manifold.velocityWithin_comp_neg` : a curve run backwards has the opposite velocity.
- `Manifold.velocityWithin_mono` : a part of a curve has the same velocity as the whole curve.
- `Manifold.velocityWithin_map` : the velocity of the image of a curve under a map is the derivative
  of the map applied to the velocity of the curve.
- `Manifold.hasDerivWithinAt_extChartAt_comp` : in the chart at one of its points, the derivative of
  the coordinates of a curve there is its velocity.

## iii. Table of contents

- A. The velocity of a curve
- B. Changes of parameter and parts of a curve
- C. Images of a curve

## iv. References

* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 1, the section on
  curves (the velocity of a curve and of its reparametrizations). [ref: oneill1983semi]

-/

@[expose] public section

open Set

open scoped Manifold

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!

## A. The velocity of a curve

-/

variable (I) in
/-- The velocity `dγ/dt` of the curve `γ` in a manifold at the parameter `t`, where the curve is
studied on the set `s` of parameters. At an end of an interval `s` it is the one-sided
derivative. -/
noncomputable def velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(𝕜) I γ s t (1 : 𝕜)

/-- For a curve in a vector space the velocity is the usual derivative. -/
lemma velocityWithin_eq_derivWithin (γ : 𝕜 → E) (s : Set 𝕜) (t : 𝕜) :
    velocityWithin 𝓘(𝕜, E) γ s t = derivWithin γ s t := by
  rw [velocityWithin, mfderivWithin_eq_fderivWithin]
  exact fderivWithin_derivWithin (𝕜 := 𝕜)

/-- The velocity of the uniform motion `r ↦ p + r • v` along a straight line is `v`. -/
lemma velocityWithin_add_smul (p v : E) {s : Set 𝕜} {t : 𝕜} (hs : UniqueDiffWithinAt 𝕜 s t) :
    velocityWithin 𝓘(𝕜, E) (fun r ↦ p + r • v) s t = (v : E) := by
  rw [velocityWithin_eq_derivWithin, derivWithin_const_add,
    derivWithin_smul_const differentiableWithinAt_fun_id, derivWithin_id' _ _ hs, one_smul]

/-!

## B. Changes of parameter and parts of a curve

-/

variable {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜}

/-- If the parameter `t` of a curve is replaced by `f t`, then the velocity is multiplied by the
derivative `c` of `f`. -/
lemma velocityWithin_comp {f : 𝕜 → 𝕜} {c : 𝕜} (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s (f t))
    (hf : HasDerivWithinAt f c u t) (hus : MapsTo f u s) (hu : UniqueDiffWithinAt 𝕜 u t) :
    velocityWithin I (γ ∘ f) u t = c • velocityWithin I γ s (f t) := by
  have h := (hγ.hasMFDerivWithinAt.comp t hf.hasFDerivWithinAt.hasMFDerivWithinAt
    hus).mfderivWithin hu.uniqueMDiffWithinAt
  have hc : ContinuousLinearMap.toSpanSingleton 𝕜 c (1 : 𝕜) = c • (1 : 𝕜) := by simp
  rw [velocityWithin, h, velocityWithin]
  exact (congrArg (mfderivWithin 𝓘(𝕜) I γ s (f t)) hc).trans (map_smul _ c (1 : 𝕜))

/-- The velocity of a curve run backwards is the opposite of the original velocity. -/
lemma velocityWithin_comp_neg (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s (-t))
    (hus : MapsTo Neg.neg u s) (hu : UniqueDiffWithinAt 𝕜 u t) :
    velocityWithin I (γ ∘ Neg.neg) u t = -velocityWithin I γ s (-t) := by
  rw [velocityWithin_comp hγ (hasDerivAt_neg t).hasDerivWithinAt hus hu, neg_one_smul]

/-- A part of a curve has the same velocity as the whole curve. -/
lemma velocityWithin_mono (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t) (hus : u ⊆ s)
    (hu : UniqueDiffWithinAt 𝕜 u t) : velocityWithin I γ u t = velocityWithin I γ s t := by
  rw [velocityWithin, mfderivWithin_subset hus hu.uniqueMDiffWithinAt hγ, velocityWithin]

/-!

## C. Images of a curve

-/

/-- The velocity of the image `f ∘ γ` of a curve under a map `f` between manifolds is the derivative
of `f` applied to the velocity of the curve. -/
lemma velocityWithin_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {v : Set M} (hf : MDifferentiableWithinAt I I' f v (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t) (hsv : s ⊆ γ ⁻¹' v)
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    velocityWithin I' (f ∘ γ) s t = mfderivWithin I I' f v (γ t) (velocityWithin I γ s t) := by
  rw [velocityWithin, mfderivWithin_comp t hf hγ hsv hs.uniqueMDiffWithinAt]
  rfl

/-- In the chart at the point `γ t`, the derivative of the coordinates of a curve at `t` is its
velocity. -/
lemma hasDerivWithinAt_extChartAt_comp [IsManifold I 1 M]
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t) (hs : UniqueDiffWithinAt 𝕜 s t) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) (velocityWithin I γ s t : E) s t := by
  have hφ : MDifferentiableAt I 𝓘(𝕜, E) (extChartAt I (γ t)) (γ t) :=
    mdifferentiableAt_extChartAt (mem_chart_source H (γ t))
  refine (hφ.comp_mdifferentiableWithinAt t hγ).differentiableWithinAt.hasDerivWithinAt.congr_deriv
    ?_
  rw [← velocityWithin_eq_derivWithin, velocityWithin_map (v := univ) hφ.mdifferentiableWithinAt
    hγ (subset_univ _) hs, mfderivWithin_univ, mfderiv_extChartAt_self]
  rfl

end Manifold
