/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.Space.OccupationCovariance
public import PhyslibFrontier.StatisticalMechanics.BoseEinsteinOccupation
/-!

# Thermal covariance of free oscillators

## i. Overview

In units with `ħ = 1`, each mode of frequency `ε i` contributes its vacuum covariance multiplied
by `coth (β * ε i / 2)` at inverse temperature `β`. We work in normal coordinates and take the
zero-temperature limit with all frequencies fixed and positive.

## ii. Key results

- `Space.thermalCovariance_apply` : the sum over modes with hyperbolic cotangent weights.
- `Space.tendsto_thermalCovariance_atTop` : the vacuum covariance at zero temperature.

## iii. Table of contents

- A. Thermal covariance and the vacuum limit

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (4) and (12),
  https://arxiv.org/pdf/math-ph/0511030#page=42 and
  https://arxiv.org/pdf/math-ph/0511030#page=43. [ref: derezinski2006]

-/

@[expose] public section

namespace Space

open Filter
open scoped Topology

variable {n : ℕ}

/-!

## A. Thermal covariance and the vacuum limit

-/

/-- The covariance of free oscillators of frequencies `ε` at inverse temperature `β`, assigning
vacuum fluctuations to modes outside the physical range `β * ε i > 0`. -/
noncomputable def thermalCovariance (ε : Fin n → ℝ) (β : ℝ) :
    LinearMap.BilinForm ℝ (Space n × Space n) :=
  occupationCovariance fun i => boseEinsteinOccupation (β * ε i)

lemma thermalCovariance_eq_occupationCovariance (ε : Fin n → ℝ) (β : ℝ) :
    thermalCovariance ε β = occupationCovariance fun i => boseEinsteinOccupation (β * ε i) :=
  rfl

variable {ε : Fin n → ℝ} {β : ℝ}

/-- Each oscillator contributes its vacuum covariance weighted by the hyperbolic cotangent of
half its dimensionless energy. -/
lemma thermalCovariance_apply (hε : ∀ i, 0 < ε i) (hβ : 0 < β) (x y : Space n × Space n) :
    thermalCovariance ε β x y =
      ∑ i, Real.coth (β * ε i / 2) * (x.1 i * y.1 i + x.2 i * y.2 i) := by
  rw [thermalCovariance_eq_occupationCovariance, occupationCovariance_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [one_add_two_mul_boseEinsteinOccupation (mul_pos hβ (hε i))]

/-- The thermal covariance tends to the vacuum covariance as the temperature tends to zero. -/
lemma tendsto_thermalCovariance_atTop (hε : ∀ i, 0 < ε i) (x y : Space n × Space n) :
    Tendsto (fun β => thermalCovariance ε β x y) atTop (𝓝 (vacuumCovariance n x y)) := by
  rw [← occupationCovariance_zero]
  simp only [thermalCovariance_eq_occupationCovariance, occupationCovariance_apply]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (tendsto_const_nhds.add (tendsto_const_nhds.mul
    (NNReal.tendsto_coe.mpr (tendsto_boseEinsteinOccupation_mul_atTop (hε i))))).mul_const _

end Space
