/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.ODE.Gronwall
public import PhyslibFrontier.Particles.OneLoopRunning.RunningCoupling
/-!

# Solutions of the one-loop renormalisation group equation

## i. Overview

A coupling `g` that depends on the energy scale `μ` obeys the one-loop renormalisation group
equation when `μ dg/dμ = -b₀ g³ / (16π²)`. This file solves the equation with the initial
condition `g(μ₀) = g₀ > 0`, for any sign of `b₀`.

`OneLoopRunning.IsSolutionOn g I` says that `g` solves the equation on an interval `I` of energy
scales. The interval contains the reference scale `μ₀`.

The running coupling is a solution on all scales where `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is
positive. It is also the only solution. Any solution on `I` satisfies
`1/g(μ)² = 1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`, so no solution reaches a scale where the right-hand side
is zero or negative. That `g` stays nonzero is proved, not assumed.

## ii. Key results

- `OneLoopRunning.IsSolutionOn` : a coupling solves the renormalisation group equation on an
  interval of energy scales.
- `OneLoopRunning.isSolutionOn_runningCoupling` : the running coupling is a solution.
- `OneLoopRunning.isSolutionOn_runningCoupling_Ici` : for `b₀ > 0` the running coupling is a
  solution at all scales at and above the reference scale.
- `OneLoopRunning.IsSolutionOn.one_div_sq_eq_inverseSquaredCoupling` : the inverse square of any
  solution is `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`.
- `OneLoopRunning.IsSolutionOn.eq_runningCoupling` : any solution is the running coupling.
- `OneLoopRunning.IsSolutionOn.tendsto_atTop_zero` : for `b₀ > 0` any solution that reaches all
  high energies tends to zero there.
- `OneLoopRunning.IsSolutionOn.not_tendsto_atTop_zero` : for `b₀ ≤ 0` no solution that reaches all
  high energies tends to zero there.

## iii. Table of contents

- A. Solutions of the renormalisation group equation
- B. The running coupling is a solution
- C. Every solution is the running coupling
- D. The high-energy limit of a solution

## iv. References

* D. J. Gross and F. Wilczek, Ultraviolet Behavior of Non-Abelian Gauge Theories, Phys. Rev.
  Lett. 30 (1973), 1343–1346, pp. 1343–1344 (the one-loop renormalisation group equation and the
  high-energy limit of its solution).
  <https://doi.org/10.1103/PhysRevLett.30.1343>. [ref: gross_wilczek_1973]
* H. D. Politzer, Reliable Perturbative Results for Strong Interactions?, Phys. Rev. Lett. 30
  (1973), 1346–1349, pp. 1346–1347 (the one-loop renormalisation group flow of the effective
  coupling at high momentum).
  <https://doi.org/10.1103/PhysRevLett.30.1346>. [ref: politzer_1973]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 12.3 (the evolution of a coupling with the energy scale) and Section 17.2 (the one-loop
  running of the strong coupling). [ref: peskin_schroeder_qft]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equations (3.13) and (3.15) (the one-loop renormalisation group equation and its solution, in
  terms of `α_s = g² / (4π)`). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>.
  [ref: deur_brodsky_deteramond_2016]

-/

@[expose] public section

namespace OneLoopRunning

open Filter Real Set Topology

/-!

## A. Solutions of the renormalisation group equation

-/

/-- The coupling `g`, a function of the energy scale, solves the one-loop renormalisation group
  equation on the interval `I` of energy scales and equals the reference coupling at the reference
  scale. -/
structure IsSolutionOn (R : OneLoopRunning) (g : ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- The energy scales form an interval. -/
  ordConnected : I.OrdConnected
  /-- The energy scales are positive. -/
  scale_pos : ∀ μ ∈ I, 0 < μ
  /-- The reference scale is one of the energy scales. -/
  referenceScale_mem : R.referenceScale ∈ I
  /-- The coupling at the reference scale is the reference coupling. -/
  apply_referenceScale : g R.referenceScale = R.referenceCoupling
  /-- The coupling is a differentiable function of the energy scale. -/
  differentiableAt : ∀ μ ∈ I, DifferentiableAt ℝ g μ
  /-- The renormalisation group equation `μ dg/dμ = β(g)`. -/
  mul_deriv_eq_betaFunction : ∀ μ ∈ I, μ * deriv g μ = R.betaFunction (g μ)

/-- A solution on an interval of energy scales is also a solution on any smaller interval that
  contains the reference scale. -/
lemma IsSolutionOn.mono {R : OneLoopRunning} {g : ℝ → ℝ} {I J : Set ℝ} (h : R.IsSolutionOn g I)
    (hJI : J ⊆ I) (hJ : J.OrdConnected) (hμ₀ : R.referenceScale ∈ J) : R.IsSolutionOn g J where
  ordConnected := hJ
  scale_pos μ hμ := h.scale_pos μ (hJI hμ)
  referenceScale_mem := hμ₀
  apply_referenceScale := h.apply_referenceScale
  differentiableAt μ hμ := h.differentiableAt μ (hJI hμ)
  mul_deriv_eq_betaFunction μ hμ := h.mul_deriv_eq_betaFunction μ (hJI hμ)

/-!

## B. The running coupling is a solution

-/

/-- The running coupling solves the renormalisation group equation on all energy scales at which
  the inverse squared coupling is positive. -/
lemma isSolutionOn_runningCoupling (R : OneLoopRunning) :
    R.IsSolutionOn R.runningCoupling {μ | 0 < μ ∧ 0 < R.inverseSquaredCoupling μ} where
  ordConnected := R.ordConnected_setOf_inverseSquaredCoupling_pos
  scale_pos _ h := h.1
  referenceScale_mem := ⟨R.referenceScale_pos, by
    simpa using pow_pos R.referenceCoupling_pos 2⟩
  apply_referenceScale := R.runningCoupling_referenceScale
  differentiableAt _ h := (R.hasDerivAt_runningCoupling h.1 h.2).differentiableAt
  mul_deriv_eq_betaFunction _ h := by
    rw [(R.hasDerivAt_runningCoupling h.1 h.2).deriv, mul_div_cancel₀ _ h.1.ne']

/-- For a positive one-loop coefficient the running coupling solves the renormalisation group
  equation at every energy scale at and above the reference scale. -/
lemma isSolutionOn_runningCoupling_Ici (R : OneLoopRunning) (hb : 0 < R.oneLoopCoefficient) :
    R.IsSolutionOn R.runningCoupling (Ici R.referenceScale) :=
  R.isSolutionOn_runningCoupling.mono (fun _ hμ => ⟨R.referenceScale_pos.trans_le hμ,
    (one_div_pos.2 (pow_pos R.referenceCoupling_pos 2)).trans_le
      (R.le_inverseSquaredCoupling_of_oneLoopCoefficient_nonneg hb.le hμ)⟩)
    ordConnected_Ici self_mem_Ici

/-!

## C. Every solution is the running coupling

-/

namespace IsSolutionOn

variable {R : OneLoopRunning} {g : ℝ → ℝ} {I : Set ℝ} {μ : ℝ}

/-- The product of the square `g(μ)²` of a solution and `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` changes with
  the energy scale `μ` at a rate proportional to its difference from one. -/
lemma hasDerivAt_sq_mul_inverseSquaredCoupling (h : R.IsSolutionOn g I) (hμ : μ ∈ I) :
    HasDerivAt (fun x => g x ^ 2 * R.inverseSquaredCoupling x)
      (R.oneLoopCoefficient / (8 * π ^ 2) * g μ ^ 2 / μ *
        (1 - g μ ^ 2 * R.inverseSquaredCoupling μ)) μ := by
  have hμ₀ : 0 < μ := h.scale_pos μ hμ
  refine (((h.differentiableAt μ hμ).hasDerivAt.pow 2).mul
    (R.hasDerivAt_inverseSquaredCoupling hμ₀)).congr_deriv ?_
  rw [eq_div_of_mul_eq hμ₀.ne' ((mul_comm _ _).trans (h.mul_deriv_eq_betaFunction μ hμ))]
  simp only [betaFunction_apply, Pi.pow_apply]
  field_simp
  ring

/-- The square `g(μ)²` of a solution times `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` equals one at every
  energy scale `μ` of the interval. -/
lemma sq_mul_inverseSquaredCoupling_eq_one (h : R.IsSolutionOn g I) (hμ : μ ∈ I) :
    g μ ^ 2 * R.inverseSquaredCoupling μ = 1 := by
  have hsub : uIcc R.referenceScale μ ⊆ I := h.ordConnected.uIcc_subset h.referenceScale_mem hμ
  have hinit : g R.referenceScale ^ 2 * R.inverseSquaredCoupling R.referenceScale = 1 := by
    rw [h.apply_referenceScale, inverseSquaredCoupling_referenceScale,
      mul_one_div_cancel (pow_pos R.referenceCoupling_pos 2).ne']
  refine sub_eq_zero.1 (eq_zero_of_hasDerivAt_smul_self
    (f := fun x => g x ^ 2 * R.inverseSquaredCoupling x - 1)
    (w := fun x => -(R.oneLoopCoefficient / (8 * π ^ 2) * g x ^ 2 / x))
    (fun x hx => ?_) (fun x hx => ?_) (sub_eq_zero.2 hinit))
  · exact (((h.differentiableAt x (hsub hx)).continuousAt.pow 2).const_mul _ |>.div continuousAt_id
      (h.scale_pos x (hsub hx)).ne').neg.continuousWithinAt
  · refine ((h.hasDerivAt_sq_mul_inverseSquaredCoupling (hsub hx)).sub_const 1).congr_deriv ?_
    rw [smul_eq_mul]
    ring

/-- The expression `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is positive at every energy scale `μ` that a
  solution reaches. -/
lemma inverseSquaredCoupling_pos (h : R.IsSolutionOn g I) (hμ : μ ∈ I) :
    0 < R.inverseSquaredCoupling μ :=
  pos_of_mul_pos_right (h.sq_mul_inverseSquaredCoupling_eq_one hμ ▸ one_pos) (sq_nonneg _)

/-- The inverse square of any solution `g` at the energy scale `μ` is
  `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`. -/
lemma one_div_sq_eq_inverseSquaredCoupling (h : R.IsSolutionOn g I) (hμ : μ ∈ I) :
    1 / g μ ^ 2 = R.inverseSquaredCoupling μ :=
  (eq_one_div_of_mul_eq_one_right (h.sq_mul_inverseSquaredCoupling_eq_one hμ)).symm

/-- A solution stays positive at every energy scale `μ` of the interval. -/
lemma apply_pos (h : R.IsSolutionOn g I) (hμ : μ ∈ I) : 0 < g μ := by
  by_contra hneg
  obtain ⟨x, hx, hx₀⟩ := h.ordConnected.isPreconnected.intermediate_value hμ h.referenceScale_mem
    (fun x hx => (h.differentiableAt x hx).continuousAt.continuousWithinAt)
    ⟨not_lt.1 hneg, (h.apply_referenceScale ▸ R.referenceCoupling_pos).le⟩
  simpa [hx₀] using h.sq_mul_inverseSquaredCoupling_eq_one hx

/-- Any solution of the renormalisation group equation is the running coupling at every energy
  scale `μ` of the interval. -/
lemma eq_runningCoupling (h : R.IsSolutionOn g I) (hμ : μ ∈ I) : g μ = R.runningCoupling μ :=
  (R.runningCoupling_eq_of_one_div_sq_eq (h.apply_pos hμ)
    (h.one_div_sq_eq_inverseSquaredCoupling hμ)).symm

/-!

## D. The high-energy limit of a solution

-/

/-- For a positive one-loop coefficient any solution that reaches all sufficiently high energy
  scales tends to zero at high energies. -/
lemma tendsto_atTop_zero (h : R.IsSolutionOn g I) (hb : 0 < R.oneLoopCoefficient)
    (hI : I ∈ atTop) : Tendsto g atTop (𝓝 0) :=
  (R.tendsto_runningCoupling_atTop_zero hb).congr'
    (eventually_of_mem hI fun _ hμ => (h.eq_runningCoupling hμ).symm)

/-- For a one-loop coefficient that is zero or negative a solution at an energy scale `μ` above the
  reference scale is at least the reference coupling. -/
lemma referenceCoupling_le_apply (h : R.IsSolutionOn g I) (hb : R.oneLoopCoefficient ≤ 0)
    (hμ : μ ∈ I) (hμ₀ : R.referenceScale ≤ μ) : R.referenceCoupling ≤ g μ := by
  have hle := R.inverseSquaredCoupling_le_of_oneLoopCoefficient_nonpos hb hμ₀
  rw [← h.one_div_sq_eq_inverseSquaredCoupling hμ,
    one_div_le_one_div (pow_pos (h.apply_pos hμ) 2) (pow_pos R.referenceCoupling_pos 2)] at hle
  exact (pow_le_pow_iff_left₀ R.referenceCoupling_pos.le (h.apply_pos hμ).le two_ne_zero).1 hle

/-- For a one-loop coefficient that is zero or negative no solution that reaches all sufficiently
  high energy scales tends to zero at high energies. -/
lemma not_tendsto_atTop_zero (h : R.IsSolutionOn g I) (hb : R.oneLoopCoefficient ≤ 0)
    (hI : I ∈ atTop) : ¬ Tendsto g atTop (𝓝 0) := fun ht =>
  (ht.eventually (gt_mem_nhds R.referenceCoupling_pos)).and
    ((eventually_of_mem hI fun _ hμ => hμ).and (eventually_ge_atTop R.referenceScale))
    |>.exists.elim fun _ ⟨hlt, hμ, hμ₀⟩ =>
      (h.referenceCoupling_le_apply hb hμ hμ₀).not_gt hlt

end IsSolutionOn

end OneLoopRunning
