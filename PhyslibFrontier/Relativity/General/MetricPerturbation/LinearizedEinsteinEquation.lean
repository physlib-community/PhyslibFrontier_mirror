/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedEinsteinTensor
public import PhyslibFrontier.Relativity.General.StressEnergyTensorField
/-!

# The linearized Einstein equation

## i. Overview

The linearized Einstein tensor couples to the stress-energy field independently of the
choice of gauge. We use units in which the speed of light is one.

## ii. Key results

- `MetricPerturbation.LinearizedEinsteinEquation` : the linearized Einstein equation.

## iii. Table of contents

- A. The linearized Einstein equation

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  field equation between (2.61) and (2.62).
  <https://arxiv.org/pdf/gr-qc/0501041#page=11>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace GeneralRelativity.MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized Einstein equation

-/

/-- The linearized Einstein equation in units where the speed of light is one,
with Newton's constant `G`
and stress-energy source `T`. -/
def LinearizedEinsteinEquation (h : MetricPerturbation d) (G : ℝ)
    (T : StressEnergyTensorField d) : Prop :=
  ∀ x μ ν, h.linearizedEinsteinTensor x μ ν = 8 * Real.pi * G * T.val x μ ν

lemma linearizedEinsteinEquation_iff (h : MetricPerturbation d) (G : ℝ)
    (T : StressEnergyTensorField d) :
    h.LinearizedEinsteinEquation G T ↔
      ∀ x μ ν, h.linearizedEinsteinTensor x μ ν = 8 * Real.pi * G * T.val x μ ν := Iff.rfl

/-- A gauge transformation preserves the linearized Einstein equation with the same source. -/
lemma linearizedEinsteinEquation_gaugeTransform_iff {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (G : ℝ) (T : StressEnergyTensorField d) :
    (gaugeTransform ξ h).LinearizedEinsteinEquation G T ↔ h.LinearizedEinsteinEquation G T := by
  simp only [linearizedEinsteinEquation_iff, linearizedEinsteinTensor_gaugeTransform hξ hh]

end GeneralRelativity.MetricPerturbation
