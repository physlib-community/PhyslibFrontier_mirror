/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedRicciTensor
/-!

# The linearized scalar curvature

## i. Overview

The scalar curvature, or Ricci scalar, is the trace of the Ricci tensor. To first order in the
metric perturbation it is `R = η^μν R_μν`, with `R_μν` the linearized Ricci tensor. In terms of the
perturbation it is `R = ∂^μ ∂^ν h_μν - □h.trace`.

## ii. Key results

- `MetricPerturbation.linearizedScalarCurvature` : the linearized scalar curvature.
- `MetricPerturbation.linearizedScalarCurvature_eq` : the linearized scalar curvature in terms of
  the metric perturbation.
- `MetricPerturbation.linearizedScalarCurvature_gaugeTransform` : the linearized scalar curvature is
  gauge invariant.

## iii. Table of contents

- A. The linearized scalar curvature
- B. The linearized scalar curvature in terms of the perturbation
- C. Gauge invariance
- D. Spacetime derivatives

## iv. References

* A. Einstein, Näherungsweise Integration der Feldgleichungen der Gravitation, Sitzungsber. Preuss.
  Akad. Wiss. (1916), pp. 688–696, cited as a whole (the linearized gravitational field equations
  and gravitational radiation in general relativity).
  <https://archive.org/details/sitzungsberichte1916deutsch/page/688>. [ref: einstein_1916]
* A. Einstein, Über Gravitationswellen, Sitzungsber. Preuss. Akad. Wiss. (1918), pp. 154–167, cited
  as a whole (linearized gravitational field equations and the energy carried by gravitational
  waves). <https://archive.org/details/mobot31753002089727/page/154>. [ref: einstein_1918]
* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.7).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]
* Wikipedia, Linearized gravity, section Weak-field approximation.
  <https://en.wikipedia.org/wiki/Linearized_gravity#Weak-field_approximation>.
  [ref: wikipedia_linearized_gravity]

-/

@[expose] public section

open SpaceTime

open scoped minkowskiMatrix

namespace GeneralRelativity

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized scalar curvature

-/

/-- The linearized scalar curvature `R = η^μν R_μν` of a metric perturbation at an event. It is the
trace of the linearized Ricci tensor. -/
noncomputable def linearizedScalarCurvature (h : MetricPerturbation d) (x : SpaceTime d) : ℝ :=
  ∑ μ, η μ μ * h.linearizedRicciTensor x μ μ

lemma linearizedScalarCurvature_eq_sum (h : MetricPerturbation d) (x : SpaceTime d) :
    h.linearizedScalarCurvature x = ∑ μ, η μ μ * h.linearizedRicciTensor x μ μ := rfl

/-- The scalar curvature of Minkowski space vanishes. -/
@[simp]
lemma linearizedScalarCurvature_zero (x : SpaceTime d) :
    (0 : MetricPerturbation d).linearizedScalarCurvature x = 0 := by
  simp [linearizedScalarCurvature]

/-- The linearized scalar curvature of the superposition of two weak gravitational fields is the sum
of their linearized scalar curvatures. -/
lemma linearizedScalarCurvature_add {h k : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (hk : ContDiff ℝ 2 k.val) (x : SpaceTime d) :
    (h + k).linearizedScalarCurvature x =
      h.linearizedScalarCurvature x + k.linearizedScalarCurvature x := by
  simp only [linearizedScalarCurvature, linearizedRicciTensor_add hh hk, mul_add,
    Finset.sum_add_distrib]

/-!

## B. The linearized scalar curvature in terms of the perturbation

-/

/-- The linearized scalar curvature is `∂^μ ∂^ν h_μν - □h.trace` for a twice continuously
differentiable metric perturbation `h`. This is equation (6.7) of Carroll. -/
lemma linearizedScalarCurvature_eq {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) :
    h.linearizedScalarCurvature x =
      ∑ μ, ∑ ν, η μ μ * η ν ν * ∂_ μ (∂_ ν (fun y => h y μ ν)) x - dAlembertian h.trace x := by
  have h1 : dAlembertian h.trace x = ∑ μ, η μ μ * ∂_ μ (∂_ μ h.trace) x := by
    simp only [dAlembertian_apply, smul_eq_mul]
  have h2 (μ : Fin 1 ⊕ Fin d) : η μ μ * h.linearizedRicciTensor x μ μ =
      ∑ ν, η μ μ * η ν ν * ∂_ μ (∂_ ν (fun y => h y μ ν)) x
        - 1 / 2 * (η μ μ * ∂_ μ (∂_ μ h.trace) x)
        - 1 / 2 * (η μ μ * dAlembertian (fun y => h y μ μ) x) := by
    simp only [linearizedRicciTensor_eq hh, h.symm _ _ μ, mul_assoc, ← Finset.mul_sum]
    ring
  simp only [linearizedScalarCurvature, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1,
    ← dAlembertian_trace hh]
  ring

/-!

## C. Gauge invariance

-/

/-- The linearized scalar curvature is invariant under gauge transformations of the metric
perturbation. -/
lemma linearizedScalarCurvature_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) :
    (gaugeTransform ξ h).linearizedScalarCurvature x = h.linearizedScalarCurvature x := by
  simp only [linearizedScalarCurvature, linearizedRicciTensor_gaugeTransform hξ hh]

/-!

## D. Spacetime derivatives

-/

variable {h : MetricPerturbation d}

lemma differentiable_linearizedScalarCurvature (hh : ContDiff ℝ 3 h.val) :
    Differentiable ℝ h.linearizedScalarCurvature :=
  Differentiable.fun_sum fun μ _ => (differentiable_linearizedRicciTensor hh μ μ).const_mul _

lemma deriv_linearizedScalarCurvature (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (κ : Fin 1 ⊕ Fin d) :
    ∂_ κ h.linearizedScalarCurvature x =
      ∑ ν, η ν ν * ∂_ κ (fun y => h.linearizedRicciTensor y ν ν) x :=
  congrFun (deriv_sum_const_mul κ Finset.univ (fun ν => η ν ν) fun ν _ =>
    differentiable_linearizedRicciTensor hh ν ν) x

end MetricPerturbation

end GeneralRelativity
