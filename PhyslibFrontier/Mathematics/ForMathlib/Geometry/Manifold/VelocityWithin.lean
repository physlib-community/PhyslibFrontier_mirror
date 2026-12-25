/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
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

## ii. Key results

- `Manifold.velocityWithin` : the velocity of a curve in a manifold.
- `Manifold.velocityWithin_comp` : a change of parameter multiplies the velocity by the derivative
  of the new parameter.
- `Manifold.velocityWithin_comp_neg` : a curve run backwards has the opposite velocity.
- `Manifold.velocityWithin_mono` : a part of a curve has the same velocity as the whole curve.

## iii. Table of contents

- A. The velocity of a curve
- B. Changes of parameter and parts of a curve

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

end Manifold
