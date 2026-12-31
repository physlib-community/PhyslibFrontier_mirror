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
- `MetricPerturbation.linearizedEinsteinTensor_eq_zero_iff_linearizedRicciTensor_eq_zero` :
  the vacuum equation in terms of the linearized Ricci tensor outside two spacetime dimensions.

## iii. Table of contents

- A. The linearized Einstein tensor
- B. Gauge invariance
- C. Trace and vacuum equations
- D. Spacetime derivatives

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

lemma linearizedEinsteinTensor_apply (h : MetricPerturbation d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) :
    h.linearizedEinsteinTensor x μ ν =
      h.linearizedRicciTensor x μ ν - 1 / 2 * η μ ν * h.linearizedScalarCurvature x := rfl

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

/-!

## C. Trace and vacuum equations

In two spacetime dimensions the trace of the Einstein tensor vanishes identically.
In all other dimensions it determines the scalar curvature, so we can recover the Ricci
tensor from the Einstein tensor even in the presence of matter.

-/

/-- The trace of the linearized Einstein tensor in `d` spatial dimensions is `(1 - d) / 2`
times the linearized scalar curvature. -/
lemma sum_minkowskiMatrix_mul_linearizedEinsteinTensor
    (h : MetricPerturbation d) (x : SpaceTime d) :
    ∑ μ, η μ μ * h.linearizedEinsteinTensor x μ μ =
      (1 - (d : ℝ)) / 2 * h.linearizedScalarCurvature x := by
  have diag (μ : Fin 1 ⊕ Fin d) : η μ μ * (1 / 2 * η μ μ * h.linearizedScalarCurvature x) =
      1 / 2 * h.linearizedScalarCurvature x := by
    rw [show η μ μ * (1 / 2 * η μ μ * h.linearizedScalarCurvature x) =
      η μ μ ^ 2 * (1 / 2 * h.linearizedScalarCurvature x) by ring,
      minkowskiMatrix.η_apply_sq_eq_one, one_mul]
  simp only [linearizedEinsteinTensor, mul_sub, diag, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  rw [← linearizedScalarCurvature]
  ring

/-- In `d ≠ 1` spatial dimensions, the linearized Ricci tensor equals the linearized Einstein
tensor minus the Minkowski metric times the trace of the linearized Einstein tensor divided
by `d - 1`. -/
lemma linearizedRicciTensor_eq_linearizedEinsteinTensor_sub (h : MetricPerturbation d)
    (hd : d ≠ 1) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.linearizedRicciTensor x μ ν = h.linearizedEinsteinTensor x μ ν -
      η μ ν / ((d : ℝ) - 1) * ∑ ρ, η ρ ρ * h.linearizedEinsteinTensor x ρ ρ := by
  have hd' : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  rw [sum_minkowskiMatrix_mul_linearizedEinsteinTensor, linearizedEinsteinTensor]
  field_simp
  ring

/-- Outside two spacetime dimensions the linearized vacuum Einstein equation at an event
is equivalent to the vanishing of the linearized Ricci tensor there. -/
lemma linearizedEinsteinTensor_eq_zero_iff_linearizedRicciTensor_eq_zero
    (h : MetricPerturbation d) (hd : d ≠ 1)
    (x : SpaceTime d) :
    (∀ μ ν, h.linearizedEinsteinTensor x μ ν = 0) ↔
      ∀ μ ν, h.linearizedRicciTensor x μ ν = 0 := by
  constructor
  · intro hG μ ν
    rw [h.linearizedRicciTensor_eq_linearizedEinsteinTensor_sub hd]
    simp [hG]
  · intro hR μ ν
    simp [linearizedEinsteinTensor, linearizedScalarCurvature, hR]

/-!

## D. Spacetime derivatives

-/

variable {h : MetricPerturbation d}

lemma differentiable_linearizedEinsteinTensor (hh : ContDiff ℝ 3 h.val)
    (μ ν : Fin 1 ⊕ Fin d) : Differentiable ℝ (fun y => h.linearizedEinsteinTensor y μ ν) :=
  (differentiable_linearizedRicciTensor hh μ ν).fun_sub
    ((differentiable_linearizedScalarCurvature hh).const_mul _)

lemma deriv_linearizedEinsteinTensor (hh : ContDiff ℝ 3 h.val)
    (κ μ ν : Fin 1 ⊕ Fin d) :
    ∂_ κ (fun y => h.linearizedEinsteinTensor y μ ν) = fun y =>
      ∂_ κ (fun z => h.linearizedRicciTensor z μ ν) y -
        1 / 2 * η μ ν * ∂_ κ h.linearizedScalarCurvature y :=
  deriv_sub_const_mul κ _ (differentiable_linearizedRicciTensor hh μ ν)
    (differentiable_linearizedScalarCurvature hh)

end MetricPerturbation

end GeneralRelativity
