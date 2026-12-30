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
- `MetricPerturbation.harmonicGauge_gaugeTransform_iff` : wave equation for gauge fixing.
- `MetricPerturbation.HarmonicGauge.gaugeTransform_iff` : residual gauge freedom.
- `MetricPerturbation.HarmonicGauge.linearizedEinsteinTensor_eq` : the wave form of the
  linearized Einstein tensor.
- `MetricPerturbation.HarmonicGauge.linearizedEinsteinEquation_iff_dAlembertian_traceReverse_eq` :
  the sourced wave equation in units where the speed of light is one.

## iii. Table of contents

- A. The gauge condition
- B. Curvature in harmonic gauge
- C. Gauge fixing and residual gauge freedom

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

/-!

## C. Gauge fixing and residual gauge freedom

-/

variable {ξ : SpaceTime d → Lorentz.CoVector d}

/-- A transformation puts the metric perturbation in harmonic gauge exactly when the gauge
parameter solves the wave equation sourced by minus the divergence of the trace reversal. -/
lemma harmonicGauge_gaugeTransform_iff (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ))
    (hh : ContDiff ℝ 1 h.val) :
    (gaugeTransform ξ h).HarmonicGauge ↔ ∀ x ν,
      dAlembertian (fun y => ξ y ν) x = -h.traceReverse.divergence x ν := by
  rw [harmonicGauge_iff_divergence_traceReverse_eq_zero]
  refine forall_congr' fun x => forall_congr' fun ν => ?_
  rw [divergence_traceReverse_gaugeTransform hξ hh, add_comm, add_eq_zero_iff_eq_neg]

/-- A transformation preserves harmonic gauge exactly when its parameter satisfies the
homogeneous wave equation. -/
lemma HarmonicGauge.gaugeTransform_iff (hg : h.HarmonicGauge)
    (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ)) (hh : ContDiff ℝ 1 h.val) :
    (gaugeTransform ξ h).HarmonicGauge ↔ ∀ x ν, dAlembertian (fun y => ξ y ν) x = 0 := by
  simp only [harmonicGauge_gaugeTransform_iff hξ hh, hg _ _, neg_zero]

/-- A residual transformation removes the trace in harmonic gauge exactly when its parameter's
 divergence cancels half the trace of the metric perturbation. -/
lemma HarmonicGauge.gaugeTransform_trace_eq_zero_iff (hg : h.HarmonicGauge)
    (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ)) (hh : ContDiff ℝ 1 h.val) :
    (gaugeTransform ξ h).HarmonicGauge ∧ (gaugeTransform ξ h).trace = 0 ↔
      (∀ x ν, dAlembertian (fun y => ξ y ν) x = 0) ∧
      ∀ x, ∑ μ, η μ μ * ∂_ μ (fun y => ξ y μ) x = -(1 / 2) * h.trace x := by
  rw [hg.gaugeTransform_iff hξ hh, funext_iff]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [trace_gaugeTransform, Pi.zero_apply]
  constructor <;> intro he
  · linear_combination he / 2
  · linear_combination 2 * he

/-- In harmonic gauge a traceless perturbation has vanishing spacetime divergence. -/
lemma HarmonicGauge.divergence_eq_zero_of_trace_eq_zero (hg : h.HarmonicGauge)
    (ht : h.trace = 0) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) : h.divergence x ν = 0 := by
  rw [harmonicGauge_iff_divergence_traceReverse_eq_zero, traceReverse_of_trace_eq_zero ht] at hg
  exact hg x ν

/-- After fixing harmonic gauge the linearized Einstein equation for the original perturbation
is equivalent to the sourced wave equation for the transformed trace reversal. -/
lemma linearizedEinsteinEquation_iff_dAlembertian_traceReverse_gaugeTransform_eq
    (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ)) (hh : ContDiff ℝ 2 h.val)
    (hw : ∀ x ν, dAlembertian (fun y => ξ y ν) x = -h.traceReverse.divergence x ν)
    (G : ℝ) (T : StressEnergyTensorField d) :
    h.LinearizedEinsteinEquation G T ↔ ∀ x μ ν,
      dAlembertian (fun y => (gaugeTransform ξ h).traceReverse y μ ν) x =
        -16 * Real.pi * G * T.val x μ ν := by
  have hg := (harmonicGauge_gaugeTransform_iff (ξ := ξ)
    (fun μ => (hξ μ).of_le (by norm_num)) (hh.of_le (by simp))).mpr hw
  rw [← linearizedEinsteinEquation_gaugeTransform_iff hξ hh]
  exact hg.linearizedEinsteinEquation_iff_dAlembertian_traceReverse_eq
    (contDiff_gaugeTransform hξ hh) G T

/-- Residual transformations in harmonic gauge leave the d’Alembertian of the trace-reversed
metric perturbation unchanged. -/
lemma HarmonicGauge.dAlembertian_traceReverse_gaugeTransform (hg : h.HarmonicGauge)
    (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ)) (hh : ContDiff ℝ 2 h.val)
    (hw : ∀ x ν, dAlembertian (fun y => ξ y ν) x = 0)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    dAlembertian (fun y => (gaugeTransform ξ h).traceReverse y μ ν) x =
      dAlembertian (fun y => h.traceReverse y μ ν) x := by
  have hg' := (hg.gaugeTransform_iff (ξ := ξ)
    (fun α => (hξ α).of_le (by norm_num)) (hh.of_le (by simp))).mpr hw
  have he := linearizedEinsteinTensor_gaugeTransform hξ hh x μ ν
  rw [hg'.linearizedEinsteinTensor_eq (contDiff_gaugeTransform hξ hh),
    hg.linearizedEinsteinTensor_eq hh] at he
  linear_combination -2 * he

/-- Applying the wave operator componentwise gives the same result for any two gauge parameters
that put the same metric perturbation in harmonic gauge. -/
lemma dAlembertian_eq_of_harmonicGauge_gaugeTransform {ζ : SpaceTime d → Lorentz.CoVector d}
    (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ)) (hζ : ∀ μ, ContDiff ℝ 2 (fun x => ζ x μ))
    (hh : ContDiff ℝ 1 h.val) (hgξ : (gaugeTransform ξ h).HarmonicGauge)
    (hgζ : (gaugeTransform ζ h).HarmonicGauge) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    dAlembertian (fun y => ξ y ν) x = dAlembertian (fun y => ζ y ν) x := by
  rw [(harmonicGauge_gaugeTransform_iff hξ hh).mp hgξ,
    (harmonicGauge_gaugeTransform_iff hζ hh).mp hgζ]

/-- A residual transformation that removes the trace turns a solution of the linearized Einstein
equation in harmonic gauge into a divergence-free perturbation satisfying the sourced wave
equation without trace reversal. -/
lemma HarmonicGauge.divergence_eq_zero_and_dAlembertian_gaugeTransform_eq
    (hg : h.HarmonicGauge) (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (hw : ∀ x ν, dAlembertian (fun y => ξ y ν) x = 0)
    (ht : ∀ x, ∑ μ, η μ μ * ∂_ μ (fun y => ξ y μ) x = -(1 / 2) * h.trace x)
    {G : ℝ} {T : StressEnergyTensorField d} (he : h.LinearizedEinsteinEquation G T) :
    (∀ x ν, (gaugeTransform ξ h).divergence x ν = 0) ∧
    ∀ x μ ν, dAlembertian (fun y => gaugeTransform ξ h y μ ν) x =
      -16 * Real.pi * G * T.val x μ ν := by
  obtain ⟨hg', ht'⟩ := (hg.gaugeTransform_trace_eq_zero_iff (ξ := ξ)
    (fun μ => (hξ μ).of_le (by norm_num)) (hh.of_le (by simp))).mpr ⟨hw, ht⟩
  refine ⟨hg'.divergence_eq_zero_of_trace_eq_zero ht', ?_⟩
  have he' := (hg'.linearizedEinsteinEquation_iff_dAlembertian_traceReverse_eq
    (contDiff_gaugeTransform hξ hh) G T).mp
    ((linearizedEinsteinEquation_gaugeTransform_iff hξ hh G T).mpr he)
  rwa [traceReverse_of_trace_eq_zero ht'] at he'

end GeneralRelativity.MetricPerturbation
