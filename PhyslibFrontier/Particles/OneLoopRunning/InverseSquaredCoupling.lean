/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhyslibFrontier.Particles.OneLoopRunning.Basic
/-!

# The inverse squared coupling at one loop

## i. Overview

At one loop the inverse square of a gauge coupling is linear in the logarithm of the energy
scale `μ`. It is `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`, where `b₀` is the one-loop coefficient and `g₀`
is the coupling at the reference scale `μ₀`. There is a coupling only at the scales where this
expression is positive.

## ii. Key results

- `OneLoopRunning.inverseSquaredCoupling` : the expression `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`.
- `OneLoopRunning.ordConnected_setOf_inverseSquaredCoupling_pos` : the scales at which it is
  positive form an interval.
- `OneLoopRunning.le_inverseSquaredCoupling_of_oneLoopCoefficient_nonneg` : for `b₀ ≥ 0` it is
  at least `1/g₀²` at scales above `μ₀`.
- `OneLoopRunning.inverseSquaredCoupling_le_of_oneLoopCoefficient_nonpos` : for `b₀ ≤ 0` it
  does not grow above `1/g₀²` at scales above `μ₀`.
- `OneLoopRunning.tendsto_inverseSquaredCoupling_atTop` : for `b₀ > 0` it grows without bound at
  high energies.

## iii. Table of contents

- A. The inverse squared coupling

## iv. References

* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, pp. 1343–1344 (logarithmic running of the squared effective
  coupling at one loop in non-Abelian gauge theories).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, pp. 1346–1347 (logarithmic behaviour of the effective coupling at one loop
  in Yang–Mills theories).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 17.2 (the one-loop running of the strong coupling). [ref: peskin_schroeder_qft]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equation (3.15) (the inverse of `α_s = g² / (4π)` is linear in the logarithm of the energy
  scale). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>.
  [ref: deur_brodsky_deteramond_2016]

-/

@[expose] public section

noncomputable section

namespace OneLoopRunning

open Filter Real

variable (R : OneLoopRunning) {μ : ℝ}

/-!

## A. The inverse squared coupling

-/

/-- The inverse squared coupling `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` at the energy scale `μ`. -/
def inverseSquaredCoupling (μ : ℝ) : ℝ :=
  1 / R.referenceCoupling ^ 2 +
    R.oneLoopCoefficient / (8 * π ^ 2) * log (μ / R.referenceScale)

/-- At the reference scale the inverse squared coupling is that of the reference coupling. -/
@[simp]
lemma inverseSquaredCoupling_referenceScale :
    R.inverseSquaredCoupling R.referenceScale = 1 / R.referenceCoupling ^ 2 := by
  simp [inverseSquaredCoupling, R.referenceScale_pos.ne']

/-- The inverse squared coupling changes with the energy scale `μ` at the rate
  `b₀ / (8π²) / μ`. -/
lemma hasDerivAt_inverseSquaredCoupling (hμ : 0 < μ) :
    HasDerivAt R.inverseSquaredCoupling (R.oneLoopCoefficient / (8 * π ^ 2) / μ) μ := by
  have hμ₀ := R.referenceScale_pos
  refine ((((hasDerivAt_id μ).div_const R.referenceScale).log (div_pos hμ hμ₀).ne').const_mul
    (R.oneLoopCoefficient / (8 * π ^ 2)) |>.const_add
      (1 / R.referenceCoupling ^ 2)).congr_deriv ?_
  simp only [id]
  field_simp

/-- The energy scales at which the inverse squared coupling is positive form an interval. -/
lemma ordConnected_setOf_inverseSquaredCoupling_pos :
    {μ | 0 < μ ∧ 0 < R.inverseSquaredCoupling μ}.OrdConnected := by
  have hμ₀ := R.referenceScale_pos
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hz₀ : 0 < z := hx.1.trans_le hz.1
  have hxz : log (x / R.referenceScale) ≤ log (z / R.referenceScale) :=
    log_le_log (div_pos hx.1 hμ₀) (div_le_div_of_nonneg_right hz.1 hμ₀.le)
  have hzy : log (z / R.referenceScale) ≤ log (y / R.referenceScale) :=
    log_le_log (div_pos hz₀ hμ₀) (div_le_div_of_nonneg_right hz.2 hμ₀.le)
  refine ⟨hz₀, ?_⟩
  rcases le_total 0 R.oneLoopCoefficient with hb | hb
  · exact hx.2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hxz (by positivity)) _)
  · exact hy.2.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hzy
      (div_nonpos_of_nonpos_of_nonneg hb (by positivity))) _)

/-- For a one-loop coefficient that is zero or negative the inverse squared coupling at an energy
  scale `μ` above the reference scale is at most that of the reference coupling. -/
lemma inverseSquaredCoupling_le_of_oneLoopCoefficient_nonpos (hb : R.oneLoopCoefficient ≤ 0)
    (hμ : R.referenceScale ≤ μ) : R.inverseSquaredCoupling μ ≤ 1 / R.referenceCoupling ^ 2 := by
  have hlog : 0 ≤ log (μ / R.referenceScale) :=
    log_nonneg ((one_le_div R.referenceScale_pos).2 hμ)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hb (by positivity)) hlog)

/-- For a one-loop coefficient that is zero or positive the inverse squared coupling at an energy
  scale `μ` above the reference scale is at least that of the reference coupling. -/
lemma le_inverseSquaredCoupling_of_oneLoopCoefficient_nonneg (hb : 0 ≤ R.oneLoopCoefficient)
    (hμ : R.referenceScale ≤ μ) : 1 / R.referenceCoupling ^ 2 ≤ R.inverseSquaredCoupling μ := by
  have hlog : 0 ≤ log (μ / R.referenceScale) :=
    log_nonneg ((one_le_div R.referenceScale_pos).2 hμ)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hlog)

/-- For a positive one-loop coefficient the inverse squared coupling grows without bound at high
  energies. -/
lemma tendsto_inverseSquaredCoupling_atTop (hb : 0 < R.oneLoopCoefficient) :
    Tendsto R.inverseSquaredCoupling atTop atTop :=
  tendsto_atTop_add_const_left _ _ <|
    (tendsto_log_atTop.comp (tendsto_id.atTop_div_const R.referenceScale_pos)).const_mul_atTop
      (by positivity)

end OneLoopRunning
