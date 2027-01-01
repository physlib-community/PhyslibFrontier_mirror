/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.EinsteinTensor
/-!

# The vacuum Einstein equation for a coordinate metric

## i. Overview

In the absence of matter the Einstein equation reads `G_ab + Λ g_ab = 0`. Here `G_ab` is the
Einstein tensor of the metric `g_ab` and `Λ` is the cosmological constant.

An Einstein space, whose Ricci tensor is a constant `k` times the metric, solves the vacuum
Einstein equation. Its cosmological constant is `(n/2 - 1) k`, where `n` is the number of
dimensions of spacetime. A metric solves the vacuum Einstein equation for at most one value of the
cosmological constant.

## ii. Key results

- `GeneralRelativity.VacuumEinsteinEquation` : the vacuum Einstein equation with a cosmological
  constant.
- `GeneralRelativity.vacuumEinsteinEquation_of_ricciTensor_eq` : a metric whose Ricci tensor is
  proportional to the metric solves the vacuum Einstein equation.
- `GeneralRelativity.VacuumEinsteinEquation.unique` : the cosmological constant of a solution is
  unique.

## iii. Table of contents

- A. The vacuum Einstein equation
- B. Uniqueness of the cosmological constant

## iv. References

* Wikipedia, Einstein field equations, section Vacuum field equations.
  <https://en.wikipedia.org/wiki/Einstein_field_equations#Vacuum_field_equations>.
  [ref: wikipedia_einstein_field_equations]

-/

@[expose] public section

namespace GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!

## A. The vacuum Einstein equation

-/

/-- The vacuum Einstein equation `G_ab + Λ g_ab = 0` with cosmological constant `Λ`, for the
Einstein tensor `G_ab` of a coordinate metric with components `g_ab`. It is imposed at every point
of the region on which the metric is defined. -/
def VacuumEinsteinEquation (g : CoordinateMetric ι) (Λ : ℝ) : Prop :=
  ∀ p ∈ g.domain, ∀ a b, einsteinTensor g p a b + Λ * g.components p a b = 0

lemma vacuumEinsteinEquation_iff (g : CoordinateMetric ι) (Λ : ℝ) :
    VacuumEinsteinEquation g Λ ↔
      ∀ p ∈ g.domain, ∀ a b, einsteinTensor g p a b + Λ * g.components p a b = 0 := Iff.rfl

/-- A coordinate metric whose Ricci tensor is a constant `k` times the metric solves the vacuum
Einstein equation with cosmological constant `(n/2 - 1) k`, where `n` is the number of dimensions
of spacetime. -/
lemma vacuumEinsteinEquation_of_ricciTensor_eq {g : CoordinateMetric ι} {k : ℝ}
    (h : ∀ p ∈ g.domain, ∀ a b, ricciTensor g p a b = k * g.components p a b) :
    VacuumEinsteinEquation g ((Fintype.card ι / 2 - 1) * k) := by
  intro p hp a b
  rw [einsteinTensor_of_ricciTensor_eq hp (h p hp)]
  ring

/-!

## B. Uniqueness of the cosmological constant

-/

/-- A coordinate metric solves the vacuum Einstein equation for at most one value of the
cosmological constant. -/
lemma VacuumEinsteinEquation.unique [Nonempty ι] {g : CoordinateMetric ι} {Λ Λ' : ℝ}
    (hg : g.domain.Nonempty) (h : VacuumEinsteinEquation g Λ)
    (h' : VacuumEinsteinEquation g Λ') : Λ = Λ' := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hsum : (Λ - Λ') * ∑ b, g.inverse p a b * g.components p b a = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    linear_combination g.inverse p a b * (h p hp b a - h' p hp b a)
  rw [g.sum_inverse_mul_components hp] at hsum
  simpa [sub_eq_zero] using hsum

end GeneralRelativity
