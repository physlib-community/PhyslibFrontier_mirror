/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
/-!

# The one-loop running of a gauge coupling

## i. Overview

The strength of a gauge interaction depends on the energy scale `μ` at which it is measured. The
renormalisation group equation describes this dependence. For the gauge coupling `g` it reads
`μ dg/dμ = β(g)`, where `β` is the beta function. At one loop the beta function is
`β(g) = -b₀ g³ / (16π²)`. The number `b₀` depends on the gauge group and on the matter fields.

A measurement fixes the coupling at one scale. We call this scale the reference scale `μ₀`, and
the coupling measured there the reference coupling `g₀`. The three numbers `b₀`, `μ₀` and `g₀`
determine the coupling at the other scales. They are the data of `OneLoopRunning`.

In Lean `b₀` is `R.oneLoopCoefficient`, `μ₀` is `R.referenceScale` and `g₀` is
`R.referenceCoupling`. The scales are positive real numbers, in any fixed unit of energy.

## ii. Key results

- `OneLoopRunning` : the one-loop coefficient, the reference scale and the reference coupling.
- `OneLoopRunning.betaFunction` : the one-loop beta function `-b₀ g³ / (16π²)`.
- `OneLoopRunning.betaFunction_neg_iff` : the beta function is negative exactly when `b₀ > 0`.

## iii. Table of contents

- A. The data of the running
- B. The beta function

## iv. References

* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, pp. 1343–1344 (the one-loop beta function of a non-Abelian gauge
  theory and the sign of its leading coefficient).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, pp. 1346–1347 (the one-loop beta function of Yang–Mills theories and its
  negative leading coefficient).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 16.5 (the one-loop beta function of a non-Abelian gauge theory).
  [ref: peskin_schroeder_qft]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equations (3.6) and (3.13) (the beta function of the strong coupling and its one-loop form, in
  terms of `α_s = g² / (4π)`). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>.
  [ref: deur_brodsky_deteramond_2016]

-/

@[expose] public section

/-!

## A. The data of the running

-/

/-- The data that determine the one-loop running of a gauge coupling. -/
structure OneLoopRunning where
  /-- The coefficient of the one-loop beta function, written `b₀` in the literature. -/
  oneLoopCoefficient : ℝ
  /-- The energy scale at which the coupling is measured, written `μ₀` in the literature. -/
  referenceScale : ℝ
  /-- The coupling measured at the reference scale, written `g₀` in the literature. -/
  referenceCoupling : ℝ
  /-- The reference scale is positive. -/
  referenceScale_pos : 0 < referenceScale
  /-- The reference coupling is positive. -/
  referenceCoupling_pos : 0 < referenceCoupling

noncomputable section

namespace OneLoopRunning

open Real

/-!

## B. The beta function

-/

/-- The one-loop beta function `-b₀ g³ / (16π²)` of a gauge coupling `g`. -/
def betaFunction (R : OneLoopRunning) (g : ℝ) : ℝ := -R.oneLoopCoefficient * g ^ 3 / (16 * π ^ 2)

/-- The beta function at the coupling `g` is `-b₀ g³ / (16π²)`. -/
lemma betaFunction_apply (R : OneLoopRunning) (g : ℝ) :
    R.betaFunction g = -R.oneLoopCoefficient * g ^ 3 / (16 * π ^ 2) := rfl

/-- At a positive coupling `g` the beta function is negative exactly when the one-loop coefficient
  is positive. -/
lemma betaFunction_neg_iff (R : OneLoopRunning) {g : ℝ} (hg : 0 < g) :
    R.betaFunction g < 0 ↔ 0 < R.oneLoopCoefficient := by
  rw [betaFunction_apply, div_lt_iff₀ (by positivity), zero_mul, neg_mul, neg_lt_zero,
    mul_pos_iff_of_pos_right (pow_pos hg 3)]

end OneLoopRunning
