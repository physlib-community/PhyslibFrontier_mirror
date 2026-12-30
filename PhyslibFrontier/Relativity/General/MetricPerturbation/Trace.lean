/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.GaugeTransformation
public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# The trace of a metric perturbation

## i. Overview

The trace `h.trace = η^μν h_μν` of a metric perturbation `h` is a scalar field on Minkowski space.
Indices are raised with the Minkowski metric, since the difference to the perturbed metric is of
second order. The Minkowski metric is diagonal, so the trace is the sum over `μ` of `η_μμ h_μμ`.

The trace appears in the linearized Ricci tensor. A gauge transformation changes it by twice the
divergence of the gauge parameter.

## ii. Key results

- `MetricPerturbation.trace` : the trace `h.trace = η^μν h_μν`.
- `MetricPerturbation.trace_gaugeTransform` : a gauge transformation adds `2 ∂^μ ξ_μ` to the trace.
- `MetricPerturbation.dAlembertian_trace` : the d'Alembertian of the trace.

## iii. Table of contents

- A. The trace
- B. Derivatives of the trace

## iv. References

* A. Einstein, Näherungsweise Integration der Feldgleichungen der Gravitation, Sitzungsber. Preuss.
  Akad. Wiss. (1916), pp. 688–696, cited as a whole (the linearized gravitational field equations
  and gravitational radiation in general relativity).
  <https://archive.org/details/sitzungsberichte1916deutsch/page/688>. [ref: einstein_1916]
* A. Einstein, Über Gravitationswellen, Sitzungsber. Preuss. Akad. Wiss. (1918), pp. 154–167, cited
  as a whole (linearized gravitational field equations and the energy carried by gravitational
  waves). <https://archive.org/details/mobot31753002089727/page/154>. [ref: einstein_1918]
* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, the definition of the trace below equation (6.6).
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

## A. The trace

-/

/-- The trace `h.trace = η^μν h_μν` of a metric perturbation `h`, as a scalar field on
spacetime. -/
noncomputable def trace (h : MetricPerturbation d) (x : SpaceTime d) : ℝ :=
  ∑ μ, η μ μ * h x μ μ

/-- The trace of a metric perturbation is the sum over `μ` of `η_μμ h_μμ`. -/
lemma trace_eq_sum (h : MetricPerturbation d) : h.trace = fun x => ∑ μ, η μ μ * h x μ μ := rfl

/-- The trace of the zero perturbation vanishes. -/
@[simp]
lemma trace_zero : (0 : MetricPerturbation d).trace = 0 := by
  funext x
  simp [trace_eq_sum]

/-- The trace of the superposition of two metric perturbations is the sum of their traces. -/
@[simp]
lemma trace_add (h k : MetricPerturbation d) : (h + k).trace = h.trace + k.trace := by
  funext x
  simp [trace_eq_sum, mul_add, Finset.sum_add_distrib]

/-- A gauge transformation changes the trace of a metric perturbation by twice the divergence
`∂^μ ξ_μ` of the gauge parameter. -/
lemma trace_gaugeTransform (ξ : SpaceTime d → Lorentz.CoVector d) (h : MetricPerturbation d)
    (x : SpaceTime d) :
    (gaugeTransform ξ h).trace x = h.trace x + 2 * ∑ μ, η μ μ * ∂_ μ (fun y => ξ y μ) x := by
  simp only [trace_eq_sum, gaugeTransform_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

/-!

## B. Derivatives of the trace

-/

/-- The trace of a `C^n` metric perturbation is a `C^n` function on spacetime. -/
lemma contDiff_trace {h : MetricPerturbation d} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h.val) :
    ContDiff ℝ n h.trace :=
  trace_eq_sum h ▸ ContDiff.sum fun μ _ => contDiff_const.mul (contDiff_component hh μ μ)

lemma deriv_trace {h : MetricPerturbation d} (hh : ContDiff ℝ 1 h.val) (x : SpaceTime d)
    (ν : Fin 1 ⊕ Fin d) :
    ∂_ ν h.trace x = ∑ μ, η μ μ * ∂_ ν (fun y => h y μ μ) x := by
  rw [trace_eq_sum, deriv_sum_const_mul ν _ _ fun μ _ =>
    (contDiff_component hh μ μ).differentiable one_ne_zero]

/-- The gradient of the metric perturbation's trace shifts by twice the gradient of the
  gauge parameter's divergence. -/
lemma deriv_trace_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ))
    (hh : ContDiff ℝ 1 h.val) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    ∂_ ν (gaugeTransform ξ h).trace x = ∂_ ν h.trace x +
      2 * ∑ μ, η μ μ * ∂_ ν (∂_ μ (fun y => ξ y μ)) x := by
  rw [deriv_trace (contDiff_gaugeTransform hξ hh), deriv_trace hh, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_gaugeTransform hξ hh]
  ring

/-- The second derivatives of the trace of a twice continuously differentiable metric perturbation
are the traces of its second derivatives. -/
lemma deriv_deriv_trace {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) :
    ∂_ μ (∂_ ν h.trace) x = ∑ ρ, η ρ ρ * ∂_ μ (∂_ ν (fun y => h y ρ ρ)) x := by
  have hd (ρ : Fin 1 ⊕ Fin d) := contDiff_component hh ρ ρ
  rw [trace_eq_sum, deriv_sum_const_mul ν _ _ fun ρ _ => (hd ρ).differentiable two_ne_zero,
    deriv_sum_const_mul μ _ _ fun ρ _ => differentiable_deriv ν _ (hd ρ)]

/-- The d'Alembertian of the trace of a twice continuously differentiable metric perturbation is
the trace of the d'Alembertians of its components. -/
lemma dAlembertian_trace {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) :
    dAlembertian h.trace x = ∑ ρ, η ρ ρ * dAlembertian (fun y => h y ρ ρ) x := by
  simp only [dAlembertian_apply, deriv_deriv_trace hh, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => by ring

end MetricPerturbation

end GeneralRelativity
