/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.HarmonicGauge
/-!

# The Newtonian limit of linearized gravity

## i. Overview

Newtonian gravity describes the weak gravitational field of slowly moving matter by a potential
`Φ`, which obeys Poisson's equation `ΔΦ = 4π G ρ` for a mass density `ρ`. In general relativity
the same field is the metric perturbation with `h_00 = 2Φ/c²`, `h_ij = 2Φ/c² δ_ij` and
`h_0i = 0`, in the signature `(+, -, -, -)`.

We show that this perturbation is in harmonic gauge, and that it solves the linearized Einstein
equation for pressureless matter at rest exactly when `Φ` solves Poisson's equation.

The time coordinate of spacetime is `c t`, so the coupling in the field equation is `G / c⁴`.

## ii. Key results

- `MetricPerturbation.ofNewtonianPotential` : the metric perturbation of a Newtonian potential.
- `MetricPerturbation.harmonicGauge_ofNewtonianPotential` : it is in harmonic gauge.
- `MetricPerturbation.linearizedEinsteinEquation_ofNewtonianPotential_iff` : the linearized
  Einstein equation reduces to Poisson's equation.

## iii. Table of contents

- A. The metric perturbation of a Newtonian potential
- B. Harmonic gauge
- C. The field equation

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equations (6.24)–(6.29), the weak-field metric of a source dominated by its rest
  energy. <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>.
  [ref: Carroll1997]
* Carroll, Lecture Notes on General Relativity, chapter 4, Gravitation, equation (4.35),
  Poisson's equation for the Newtonian potential.
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll4.html>. [ref: Carroll1997]
* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2.2, after
  equation (2.47), the Newtonian limit of the gauge-invariant potentials.
  <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2.SS2>. [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace GeneralRelativity.MetricPerturbation

open SpaceTime Space Sum
open scoped minkowskiMatrix

variable (c : SpeedOfLight) (Φ : Space → ℝ)

/-!

## A. The metric perturbation of a Newtonian potential

-/

/-- The metric perturbation of a time-independent Newtonian potential `Φ`, for speed of light
`c`. Its diagonal components are all `2Φ/c²` and its other components vanish. -/
noncomputable def ofNewtonianPotential : MetricPerturbation 3 where
  val x μ ν := if μ = ν then 2 / c.val ^ 2 * Φ x.space else 0
  symm' x μ ν := by simp only [eq_comm]

lemma ofNewtonianPotential_apply (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    ofNewtonianPotential c Φ x μ ν = if μ = ν then 2 / c.val ^ 2 * Φ x.space else 0 := rfl

/-- The trace of the metric perturbation of a Newtonian potential `Φ` is `-4Φ/c²`, with `c` the
speed of light. -/
lemma trace_ofNewtonianPotential (x : SpaceTime 3) :
    (ofNewtonianPotential c Φ).trace x = -(4 / c.val ^ 2) * Φ x.space := by
  simp only [trace_eq_sum, ofNewtonianPotential_apply, ite_true, Fintype.sum_sum_type,
    Fin.sum_univ_one, Fin.sum_univ_three, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i]
  ring

/-- The only nonzero component of the trace-reversed metric perturbation of a Newtonian
potential `Φ` is the time-time component `4Φ/c²`, with `c` the speed of light. -/
lemma traceReverse_ofNewtonianPotential_apply (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (ofNewtonianPotential c Φ).traceReverse x μ ν =
      if μ = inl 0 ∧ ν = inl 0 then 4 / c.val ^ 2 * Φ x.space else 0 := by
  rw [traceReverse_apply, trace_ofNewtonianPotential, ofNewtonianPotential_apply]
  by_cases h : μ = ν
  · subst h
    rcases μ with i | i
    · rw [Subsingleton.elim i 0, minkowskiMatrix.inl_0_inl_0]
      simp only [and_self, ite_true]
      ring
    · simp only [minkowskiMatrix.inr_i_inr_i, reduceCtorEq, and_self, ite_true, ite_false]
      ring
  · have h0 : ¬(μ = inl 0 ∧ ν = inl 0) := fun h0 => h (h0.1.trans h0.2.symm)
    simp [h, h0]

variable {Φ}

lemma contDiff_ofNewtonianPotential {n : WithTop ℕ∞} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (ofNewtonianPotential c Φ).val := by
  refine contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν => ?_
  simp only [ofNewtonianPotential_apply]
  split_ifs
  · exact contDiff_const.mul (hΦ.comp space.contDiff)
  · exact contDiff_const

/-!

## B. Harmonic gauge

-/

/-- The metric perturbation of a Newtonian potential is in harmonic gauge. -/
lemma harmonicGauge_ofNewtonianPotential (hΦ : ContDiff ℝ 1 Φ) :
    (ofNewtonianPotential c Φ).HarmonicGauge := by
  intro x ν
  rw [divergence_apply]
  refine Finset.sum_eq_zero fun μ _ => mul_eq_zero_of_right _ ?_
  simp only [traceReverse_ofNewtonianPotential_apply]
  by_cases h : μ = inl 0 ∧ ν = inl 0
  · simp only [h, and_self, ite_true]
    rw [deriv_inl_comp_space (f := fun y => 4 / c.val ^ 2 * Φ y)
      ((hΦ.differentiable one_ne_zero).const_mul _), Pi.zero_apply]
  · simp [h]

/-!

## C. The field equation

-/

/-- The only nonzero component of the linearized Einstein tensor of the metric perturbation of a
Newtonian potential is the time-time component, twice the Laplacian of the potential divided by
the square of the speed of light. -/
lemma linearizedEinsteinTensor_ofNewtonianPotential (hΦ : ContDiff ℝ 2 Φ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (ofNewtonianPotential c Φ).linearizedEinsteinTensor x μ ν =
      if μ = inl 0 ∧ ν = inl 0 then 2 / c.val ^ 2 * Δ Φ x.space else 0 := by
  rw [(harmonicGauge_ofNewtonianPotential c (hΦ.of_le (by simp))).linearizedEinsteinTensor_eq
    (contDiff_ofNewtonianPotential c hΦ)]
  simp only [traceReverse_ofNewtonianPotential_apply]
  split_ifs
  · rw [dAlembertian_const_mul_comp_space _ hΦ]
    ring
  · simp [dAlembertian_apply]

/-- The metric perturbation of a Newtonian potential solves the linearized Einstein equation for
pressureless matter at rest exactly when the potential solves Poisson's equation. -/
lemma linearizedEinsteinEquation_ofNewtonianPotential_iff (hΦ : ContDiff ℝ 2 Φ) (G : ℝ)
    (ρ : Space → ℝ) :
    (ofNewtonianPotential c Φ).LinearizedEinsteinEquation (G / c.val ^ 4)
      (StressEnergyTensorField.staticDust c ρ) ↔ ∀ y, Δ Φ y = 4 * Real.pi * G * ρ y := by
  have hc : c.val ≠ 0 := c.pos.ne'
  have hcoef (a b : ℝ) : 2 / c.val ^ 2 * a =
      8 * Real.pi * (G / c.val ^ 4) * (b * c.val ^ 2) ↔ a = 4 * Real.pi * G * b := by
    field_simp
    constructor <;> intro h
    · linear_combination h / 2
    · linear_combination 2 * h
  simp only [linearizedEinsteinEquation_iff, linearizedEinsteinTensor_ofNewtonianPotential c hΦ,
    StressEnergyTensorField.staticDust_val]
  constructor
  · intro h y
    have hy := h ((toTimeAndSpace 1).symm (0, y)) (inl 0) (inl 0)
    simp only [and_self, ite_true, space_toTimeAndSpace_symm] at hy
    exact (hcoef _ _).mp hy
  · intro h x μ ν
    split_ifs
    · exact (hcoef _ _).mpr (h _)
    · rw [mul_zero]

end GeneralRelativity.MetricPerturbation
