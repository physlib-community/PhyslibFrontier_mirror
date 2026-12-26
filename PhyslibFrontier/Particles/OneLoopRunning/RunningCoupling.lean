/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhyslibFrontier.Particles.OneLoopRunning.InverseSquaredCoupling
/-!

# The one-loop running coupling

## i. Overview

The running coupling is the inverse square root of `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`. It satisfies
`μ dg/dμ = -b₀ g³ / (16π²)` where this expression is positive. Elsewhere there is no coupling, and
the value of `runningCoupling` has no physical meaning.

## ii. Key results

- `OneLoopRunning.runningCoupling` : the running coupling.
- `OneLoopRunning.hasDerivAt_runningCoupling` : the derivative of the running coupling is the
  beta function divided by the scale.
- `OneLoopRunning.tendsto_runningCoupling_atTop_zero` : for `b₀ > 0` the running coupling tends to
  zero at high energies.

## iii. Table of contents

- A. The running coupling

## iv. References

* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, pp. 1343–1344 (the one-loop running coupling and its approach to
  zero at high energies for a negative beta function).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, pp. 1346–1347 (the one-loop running coupling and its vanishing at large
  momentum scales).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 12.3 (the evolution of a coupling with the energy scale) and Section 17.2 (the one-loop
  running of the strong coupling). [ref: peskin_schroeder_qft]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equations (3.15) and (3.17) (the one-loop running coupling, in terms of `α_s = g² / (4π)`).
  <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>. [ref: deur_brodsky_deteramond_2016]

-/

@[expose] public section

noncomputable section

namespace OneLoopRunning

open Filter Real Topology

variable (R : OneLoopRunning) {μ : ℝ}

/-!

## A. The running coupling

-/

/-- The running coupling at the energy scale `μ`, the inverse square root of the inverse squared
  coupling. It is the physical coupling only where the inverse squared coupling is positive. -/
def runningCoupling (μ : ℝ) : ℝ := 1 / √(R.inverseSquaredCoupling μ)

/-- At the reference scale the running coupling is the reference coupling. -/
@[simp]
lemma runningCoupling_referenceScale :
    R.runningCoupling R.referenceScale = R.referenceCoupling := by
  simp [runningCoupling, sqrt_sq R.referenceCoupling_pos.le]

/-- A positive coupling `g` whose inverse square is the inverse squared coupling at the energy scale
  `μ` is the running coupling at that scale. -/
lemma runningCoupling_eq_of_one_div_sq_eq {g : ℝ} (hg : 0 < g)
    (h : 1 / g ^ 2 = R.inverseSquaredCoupling μ) : R.runningCoupling μ = g := by
  rw [runningCoupling, ← h, sqrt_div zero_le_one, sqrt_one, sqrt_sq hg.le, one_div_one_div]

/-- The running coupling changes with the energy scale `μ` at the rate given by the beta function
  divided by `μ`, wherever the inverse squared coupling is positive. -/
lemma hasDerivAt_runningCoupling (hμ : 0 < μ) (h : 0 < R.inverseSquaredCoupling μ) :
    HasDerivAt R.runningCoupling (R.betaFunction (R.runningCoupling μ) / μ) μ := by
  have hs : √(R.inverseSquaredCoupling μ) ≠ 0 := (sqrt_pos.2 h).ne'
  have hr : R.runningCoupling = (fun x => √(R.inverseSquaredCoupling x))⁻¹ := by
    ext x
    simp [runningCoupling]
  rw [hr]
  refine (((R.hasDerivAt_inverseSquaredCoupling hμ).sqrt h.ne').inv hs).congr_deriv ?_
  simp only [betaFunction_apply, Pi.inv_apply]
  field_simp
  ring

/-- For a positive one-loop coefficient the running coupling tends to zero at high energies. -/
lemma tendsto_runningCoupling_atTop_zero (hb : 0 < R.oneLoopCoefficient) :
    Tendsto R.runningCoupling atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp (R.tendsto_inverseSquaredCoupling_atTop hb)).const_div_atTop 1

end OneLoopRunning
