/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedEinsteinEquation
public import PhyslibFrontier.Relativity.General.MetricPerturbation.TraceReverse
/-!

# Harmonic gauge in linearized gravity

## i. Overview

In harmonic gauge the trace-reversed metric perturbation has zero divergence.

Differentiating the gauge condition cancels the mixed derivatives in the linearized Ricci
tensor. The linearized Einstein tensor then reduces to a wave operator on the trace-reversed
perturbation.

## ii. Key results

- `MetricPerturbation.HarmonicGauge` : zero divergence of the trace reversal.
- `MetricPerturbation.HarmonicGauge.linearizedEinsteinTensor_eq` : the wave form of the
  linearized Einstein tensor.
- `MetricPerturbation.HarmonicGauge.linearizedEinsteinEquation_iff_dAlembertian_traceReverse_eq` :
  the sourced wave equation in units where the speed of light is one.

## iii. Table of contents

- A. The gauge condition
- B. Curvature in harmonic gauge

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  gauge condition (2.10) and sourced wave equation (2.15).
  <https://arxiv.org/pdf/gr-qc/0501041#page=6>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

variable {d : ℕ}

/-!

## A. The gauge condition

-/

/-- A metric perturbation is in harmonic gauge when its trace reversal has zero divergence. -/
def HarmonicGauge (h : MetricPerturbation d) : Prop :=
  ∀ (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d),
    h.traceReverse.divergence x ν = 0

variable {h : MetricPerturbation d}

lemma harmonicGauge_iff_divergence_traceReverse_eq_zero :
    h.HarmonicGauge ↔ ∀ x ν, h.traceReverse.divergence x ν = 0 := Iff.rfl

/-- In harmonic gauge the divergence of the perturbation is half the gradient of its trace. -/
lemma harmonicGauge_iff_divergence_eq_half_mul_deriv_trace
    (hh : ContDiff ℝ 1 h.val) :
    h.HarmonicGauge ↔ ∀ (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d),
      h.divergence x ν = 1 / 2 * ∂_ ν h.trace x := by
  simp only [harmonicGauge_iff_divergence_traceReverse_eq_zero,
    divergence_traceReverse hh, sub_eq_zero]

/-!

## B. Curvature in harmonic gauge

-/

/-- In harmonic gauge the linearized Ricci tensor is minus half the wave operator applied
componentwise to the metric perturbation. -/
lemma HarmonicGauge.linearizedRicciTensor_eq (hg : h.HarmonicGauge) (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.linearizedRicciTensor x μ ν = -(1 / 2) * dAlembertian (fun y => h y μ ν) x := by
  have mixed (ρ ν : Fin 1 ⊕ Fin d) :
      ∑ μ, η μ μ * ∂_ ρ (∂_ μ (fun y => h y μ ν)) x = 1 / 2 * ∂_ ρ (∂_ ν h.trace) x := by
    have he := funext fun y =>
      (harmonicGauge_iff_divergence_eq_half_mul_deriv_trace (hh.of_le (by simp))).mp hg y ν
    simp only [divergence_apply] at he
    rw [← congrFun (deriv_sum_const_mul ρ Finset.univ (fun μ => η μ μ)
      (fun μ _ => differentiable_deriv μ _ (contDiff_component hh μ ν))) x, he,
      SpaceTime.deriv_const_mul ρ _ (differentiable_deriv ν _ (contDiff_trace hh))]
  rw [MetricPerturbation.linearizedRicciTensor_eq hh, mixed, mixed,
    deriv_commute μ ν _ (contDiff_trace hh)]
  ring

/-- In harmonic gauge the linearized scalar curvature is minus half the wave operator applied
to the trace of the metric perturbation. -/
lemma HarmonicGauge.linearizedScalarCurvature_eq (hg : h.HarmonicGauge)
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) :
    h.linearizedScalarCurvature x = -(1 / 2) * dAlembertian h.trace x := by
  simp only [linearizedScalarCurvature_eq_sum, hg.linearizedRicciTensor_eq hh,
    dAlembertian_trace hh,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

/-- In harmonic gauge the linearized Einstein tensor is minus half the wave operator applied
componentwise to the trace reversal of the metric perturbation. -/
lemma HarmonicGauge.linearizedEinsteinTensor_eq (hg : h.HarmonicGauge)
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    h.linearizedEinsteinTensor x μ ν =
      -(1 / 2) * dAlembertian (fun y => h.traceReverse y μ ν) x := by
  rw [linearizedEinsteinTensor_apply, hg.linearizedRicciTensor_eq hh,
    hg.linearizedScalarCurvature_eq hh, dAlembertian_traceReverse hh]
  ring

/-- In harmonic gauge the linearized Einstein equation in units where the speed of light is one
is equivalent to the sourced wave equation for the trace-reversed metric perturbation. -/
lemma HarmonicGauge.linearizedEinsteinEquation_iff_dAlembertian_traceReverse_eq
    (hg : h.HarmonicGauge) (hh : ContDiff ℝ 2 h.val) (G : ℝ) (T : StressEnergyTensorField d) :
    h.LinearizedEinsteinEquation G T ↔ ∀ x μ ν,
      dAlembertian (fun y => h.traceReverse y μ ν) x = -16 * Real.pi * G * T.val x μ ν := by
  rw [linearizedEinsteinEquation_iff]
  refine forall_congr' fun x => forall_congr' fun μ => forall_congr' fun ν => ?_
  rw [hg.linearizedEinsteinTensor_eq hh]
  constructor <;> intro he
  · linear_combination -2 * he
  · linear_combination -1 / 2 * he

end GeneralRelativity.MetricPerturbation
