/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedScalarCurvature
/-!

# The linearized Einstein tensor

## i. Overview

The Einstein tensor is the side of Einstein's equation that describes the curvature of spacetime.
To first order in the metric perturbation it is `G_μν = R_μν - ½ η_μν R`, with `R_μν` the linearized
Ricci tensor and `R` the linearized scalar curvature.

Like the curvature it is built from, it is linear in the perturbation and does not change under
gauge transformations. So the linearized Einstein equation obeys the superposition principle, and
holds in every gauge if it holds in one.

## ii. Key results

- `MetricPerturbation.linearizedEinsteinTensor` : the linearized Einstein tensor.
- `MetricPerturbation.linearizedEinsteinTensor_gaugeTransform` : the linearized Einstein tensor is
  gauge invariant.
- `MetricPerturbation.linearizedEinsteinTensor_symm` : the linearized Einstein tensor is symmetric.

## iii. Table of contents

- A. The linearized Einstein tensor
- B. Gauge invariance

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.8).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]
* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, New J. Phys. 7 (2005)
  204, Section 2, equation (2.6) (the linearized Einstein tensor).
  <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2>. [ref: flanagan_hughes_2005]
* Wikipedia, Linearized gravity, section Gauge invariance (the gauge symmetry of the linearized
  field equations). <https://en.wikipedia.org/wiki/Linearized_gravity#Gauge_invariance>.
  [ref: wikipedia_linearized_gravity]
* A. Einstein, Über Gravitationswellen, Sitzungsber. Preuss. Akad. Wiss. (1918), pp. 154–167, cited
  as a whole (the energy carried by gravitational waves, found from a linearized version of the
  field equations, according to Kennefick below).
  <https://archive.org/details/mobot31753002089727/page/154>. [ref: einstein_1918]
* D. Kennefick, Controversies in the History of the Radiation Reaction problem in General
  Relativity, Section 3 (Einstein's papers of 1916 and 1918, and his use of a linearized version of
  his field equations). <https://ar5iv.labs.arxiv.org/html/gr-qc/9704002#S3>.
  [ref: kennefick_1997]

-/

@[expose] public section

open SpaceTime

open scoped minkowskiMatrix

namespace GeneralRelativity

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized Einstein tensor

-/

/-- The linearized Einstein tensor `G_μν = R_μν - ½ η_μν R` of a metric perturbation at an event.
This is equation (6.8) of Carroll. -/
noncomputable def linearizedEinsteinTensor (h : MetricPerturbation d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  h.linearizedRicciTensor x μ ν - 1 / 2 * η μ ν * h.linearizedScalarCurvature x

/-- The Einstein tensor of Minkowski space vanishes. -/
@[simp]
lemma linearizedEinsteinTensor_zero (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (0 : MetricPerturbation d).linearizedEinsteinTensor x μ ν = 0 := by
  simp [linearizedEinsteinTensor]

/-- The linearized Einstein tensor of the superposition of two weak gravitational fields is the sum
of their linearized Einstein tensors. -/
lemma linearizedEinsteinTensor_add {h k : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (hk : ContDiff ℝ 2 k.val) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (h + k).linearizedEinsteinTensor x μ ν =
      h.linearizedEinsteinTensor x μ ν + k.linearizedEinsteinTensor x μ ν := by
  simp only [linearizedEinsteinTensor, linearizedRicciTensor_add hh hk,
    linearizedScalarCurvature_add hh hk]
  ring

/-- The linearized Einstein tensor of a twice continuously differentiable metric perturbation is
symmetric. -/
lemma linearizedEinsteinTensor_symm {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.linearizedEinsteinTensor x μ ν = h.linearizedEinsteinTensor x ν μ := by
  rw [linearizedEinsteinTensor, linearizedEinsteinTensor, linearizedRicciTensor_symm hh,
    ← Matrix.transpose_apply η ν μ, minkowskiMatrix.eq_transpose]

/-!

## B. Gauge invariance

-/

/-- The linearized Einstein tensor is invariant under gauge transformations of the metric
perturbation. -/
lemma linearizedEinsteinTensor_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ h).linearizedEinsteinTensor x μ ν = h.linearizedEinsteinTensor x μ ν := by
  simp only [linearizedEinsteinTensor, linearizedRicciTensor_gaugeTransform hξ hh,
    linearizedScalarCurvature_gaugeTransform hξ hh]

end MetricPerturbation

end GeneralRelativity
