/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
import PhyslibFrontier
/-!

# Challenge: the one-loop running coupling and asymptotic freedom

The data `R : OneLoopRunning` are the one-loop coefficient `b₀ = R.oneLoopCoefficient`, the
reference scale `μ₀ = R.referenceScale` and the reference coupling `g₀ = R.referenceCoupling`. The
coefficient `b₀` can be any real number, and `μ₀` and `g₀` are positive. The energy scales are
positive real numbers.

`R.IsSolutionOn g I` says that the coupling `g` solves `μ dg/dμ = -b₀ g³ / (16π²)` at every scale
in the interval `I` of positive scales. The interval `I` contains `μ₀`, and `g(μ₀) = g₀`. The
function `g` is differentiable on `I`. Nothing is assumed about its sign away from `μ₀`.

The first two lemmas solve the equation. A solution exists at all scales `μ > 0` where
`1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is positive. Every solution is positive and its inverse square is
this expression.

The next four lemmas take `b₀ > 0`. The scale `Λ = μ₀ exp(-8π² / (b₀ g₀²))` is written out in each.
A solution exists at all scales above `Λ`. No solution reaches `Λ` or a scale below it. Any solution
defined at all high scales tends to zero as `μ → ∞`. Any solution defined at all scales just above
`Λ` grows without bound as `μ` decreases to `Λ`.

`R.IsAsymptoticallyFree` says that a solution exists at all scales `μ ≥ μ₀` and tends to zero as
`μ → ∞`. The seventh lemma shows that this holds exactly when `b₀ > 0`. The last three lemmas
treat the gauge group `SU(N)` with `n_f` quark flavours, where `b₀ = 11N/3 - 2n_f/3`. The structure
`QuantumChromodynamics` holds `N = Q.numberOfColors ≥ 2` and `n_f = Q.numberOfFlavors`.

-/

namespace AsymptoticFreedom

open Filter Real Set Topology

variable (R : OneLoopRunning)

/-- The renormalisation group equation has a solution at every energy scale `μ > 0` where
`1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` is positive. -/
lemma exists_isSolutionOn :
    ∃ g : ℝ → ℝ, R.IsSolutionOn g {μ | 0 < μ ∧ 0 < 1 / R.referenceCoupling ^ 2 +
      R.oneLoopCoefficient / (8 * π ^ 2) * log (μ / R.referenceScale)} := sorry

/-- Every solution `g` is positive at each energy scale `μ` it reaches, and there
`1/g(μ)² = 1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)`. -/
lemma apply_pos_and_one_div_sq_eq {g : ℝ → ℝ} {I : Set ℝ} (h : R.IsSolutionOn g I) {μ : ℝ}
    (hμ : μ ∈ I) :
    0 < g μ ∧ 1 / g μ ^ 2 = 1 / R.referenceCoupling ^ 2 +
      R.oneLoopCoefficient / (8 * π ^ 2) * log (μ / R.referenceScale) := sorry

/-- For `b₀ > 0` the renormalisation group equation has a solution at every energy scale above
`Λ = μ₀ exp(-8π² / (b₀ g₀²))`. -/
lemma exists_isSolutionOn_Ioi (hb : 0 < R.oneLoopCoefficient) :
    ∃ g : ℝ → ℝ, R.IsSolutionOn g (Ioi (R.referenceScale *
      exp (-(8 * π ^ 2) / (R.oneLoopCoefficient * R.referenceCoupling ^ 2)))) := sorry

/-- For `b₀ > 0` every energy scale `μ` that a solution reaches lies above
`Λ = μ₀ exp(-8π² / (b₀ g₀²))`. -/
lemma lt_of_isSolutionOn (hb : 0 < R.oneLoopCoefficient) {g : ℝ → ℝ} {I : Set ℝ}
    (h : R.IsSolutionOn g I) {μ : ℝ} (hμ : μ ∈ I) :
    R.referenceScale * exp (-(8 * π ^ 2) / (R.oneLoopCoefficient * R.referenceCoupling ^ 2)) <
      μ := sorry

/-- For `b₀ > 0` a solution defined at all high energy scales tends to zero as `μ → ∞`. -/
lemma tendsto_atTop_zero (hb : 0 < R.oneLoopCoefficient) {g : ℝ → ℝ} {I : Set ℝ}
    (h : R.IsSolutionOn g I) (hI : I ∈ atTop) : Tendsto g atTop (𝓝 0) := sorry

/-- For `b₀ > 0` a solution defined at all energy scales just above
`Λ = μ₀ exp(-8π² / (b₀ g₀²))` grows without bound as `μ` decreases to `Λ`. -/
lemma tendsto_nhdsGT_atTop (hb : 0 < R.oneLoopCoefficient) {g : ℝ → ℝ} {I : Set ℝ}
    (h : R.IsSolutionOn g I) (hI : I ∈ 𝓝[>] (R.referenceScale *
      exp (-(8 * π ^ 2) / (R.oneLoopCoefficient * R.referenceCoupling ^ 2)))) :
    Tendsto g (𝓝[>] (R.referenceScale *
      exp (-(8 * π ^ 2) / (R.oneLoopCoefficient * R.referenceCoupling ^ 2)))) atTop := sorry

/-- The coupling is asymptotically free exactly when `b₀ > 0`. -/
lemma isAsymptoticallyFree_iff : R.IsAsymptoticallyFree ↔ 0 < R.oneLoopCoefficient := sorry

variable (Q : QuantumChromodynamics)

/-- For the gauge group `SU(N)` with `n_f` quark flavours, `b₀ = 11N/3 - 2n_f/3` is positive
exactly when `n_f < 11N/2`. -/
lemma oneLoopCoefficient_pos_iff
    (hR : R.oneLoopCoefficient = 11 * Q.numberOfColors / 3 - 2 * Q.numberOfFlavors / 3) :
    0 < R.oneLoopCoefficient ↔ (Q.numberOfFlavors : ℝ) < 11 * Q.numberOfColors / 2 := sorry

/-- For the gauge group `SU(N)` with `n_f` quark flavours, the coupling with
`b₀ = 11N/3 - 2n_f/3` is asymptotically free exactly when `n_f < 11N/2`. -/
lemma isAsymptoticallyFree_iff_numberOfFlavors_lt
    (hR : R.oneLoopCoefficient = 11 * Q.numberOfColors / 3 - 2 * Q.numberOfFlavors / 3) :
    R.IsAsymptoticallyFree ↔ (Q.numberOfFlavors : ℝ) < 11 * Q.numberOfColors / 2 := sorry

/-- For the gauge group `SU(N)` with `N = 3` and `n_f` quark flavours, the coupling with
`b₀ = 11N/3 - 2n_f/3` is asymptotically free exactly when `n_f ≤ 16`. -/
lemma isAsymptoticallyFree_iff_numberOfFlavors_le_sixteen (hN : Q.numberOfColors = 3)
    (hR : R.oneLoopCoefficient = 11 * Q.numberOfColors / 3 - 2 * Q.numberOfFlavors / 3) :
    R.IsAsymptoticallyFree ↔ Q.numberOfFlavors ≤ 16 := sorry

end AsymptoticFreedom
