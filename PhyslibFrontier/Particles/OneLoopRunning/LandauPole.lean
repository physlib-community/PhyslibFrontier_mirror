/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.OneLoopRunning.IsSolutionOn
/-!

# The Landau pole of the one-loop running

## i. Overview

At one loop the inverse squared coupling `1/g₀² + (b₀ / (8π²)) ln(μ/μ₀)` vanishes at one energy
scale. This scale is `μ₀ exp(-8π² / (b₀ g₀²))`. It is called the Landau pole, because the coupling
diverges there. Measured from the pole the inverse squared coupling is `(b₀ / (8π²)) ln(μ/Λ)`, where
`Λ` is the Landau pole. The name comes from quantum electrodynamics, where Landau and his
colleagues pointed out in 1954 that the coupling could diverge at a finite scale.

This file treats a positive one-loop coefficient `b₀`, the case of quantum chromodynamics. The pole
then lies below the reference scale `μ₀`. The coupling exists at every scale above the pole. It
grows without bound as the scale is lowered to the pole. Near the pole the coupling is large, so the
one-loop approximation is no longer reliable there.

## ii. Key results

- `OneLoopRunning.landauPole` : the scale `μ₀ exp(-8π² / (b₀ g₀²))`.
- `OneLoopRunning.inverseSquaredCoupling_pos_iff` : for `b₀ > 0` the inverse squared coupling is
  positive exactly above the Landau pole.
- `OneLoopRunning.isSolutionOn_runningCoupling_Ioi` : for `b₀ > 0` the running coupling is a
  solution at all scales above the Landau pole.
- `OneLoopRunning.IsSolutionOn.tendsto_nhdsGT_landauPole_atTop` : for `b₀ > 0` any solution
  that comes down to the Landau pole diverges there.

## iii. Table of contents

- A. The Landau pole
- B. The inverse squared coupling measured from the Landau pole
- C. The running coupling above the Landau pole
- D. Every solution diverges at the Landau pole

## iv. References

* L. D. Landau, A. A. Abrikosov and I. M. Khalatnikov, On the removal of infinities in quantum
  electrodynamics, Dokl. Akad. Nauk SSSR 95 (1954), 497–500 (ultraviolet behaviour of the
  effective coupling in quantum electrodynamics).
  [ref: landau_abrikosov_khalatnikov_1954_infinities]
* L. D. Landau, A. A. Abrikosov and I. M. Khalatnikov, An asymptotic expression for the photon
  Green function in quantum electrodynamics, Dokl. Akad. Nauk SSSR 95 (1954), 1177–1180 (the
  finite-scale pole in the running coupling of quantum electrodynamics).
  [ref: landau_abrikosov_khalatnikov_1954_photon]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Section 17.2 (the scale at which the one-loop strong coupling diverges).
  [ref: peskin_schroeder_qft]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.2,
  equation (3.16) (the scale `Λ` at one loop, in terms of `α_s = g² / (4π)`).
  <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S2>. [ref: deur_brodsky_deteramond_2016]
* A. Deur, S. J. Brodsky and G. F. de Téramond, The QCD Running Coupling, Section 3.6 (the
  Landau pole as the point where the perturbative strong coupling diverges, first identified in
  quantum electrodynamics). <https://ar5iv.labs.arxiv.org/html/1604.08082#Ch3.S6>.
  [ref: deur_brodsky_deteramond_2016]
* Wikipedia contributors, Landau pole, introduction, which credits the pole to Landau and his
  colleagues (1954). <https://en.wikipedia.org/wiki/Landau_pole>. [ref: wikipedia_landau_pole]

-/

@[expose] public section

noncomputable section

namespace OneLoopRunning

open Filter Real Set Topology

variable (R : OneLoopRunning) {μ : ℝ}

/-!

## A. The Landau pole

-/

/-- The Landau pole `μ₀ exp(-8π² / (b₀ g₀²))`, the energy scale at which the one-loop coupling
  diverges (Landau, Abrikosov and Khalatnikov 1954). It has this meaning only for a nonzero
  one-loop coefficient `b₀`. -/
def landauPole : ℝ :=
  R.referenceScale * exp (-(8 * π ^ 2) / (R.oneLoopCoefficient * R.referenceCoupling ^ 2))

/-- The Landau pole is a positive energy scale. -/
lemma landauPole_pos : 0 < R.landauPole := mul_pos R.referenceScale_pos (exp_pos _)

/-- For a positive one-loop coefficient the Landau pole lies below the reference scale. -/
lemma landauPole_lt_referenceScale (hb : 0 < R.oneLoopCoefficient) :
    R.landauPole < R.referenceScale := by
  have hg := R.referenceCoupling_pos
  refine mul_lt_of_lt_one_right R.referenceScale_pos (exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (by positivity)

/-!

## B. The inverse squared coupling measured from the Landau pole

-/

/-- The inverse squared coupling at the energy scale `μ` is `b₀ / (8π²)` times the logarithm of the
  ratio of `μ` to the Landau pole. -/
lemma inverseSquaredCoupling_eq_log_div_landauPole (hb : R.oneLoopCoefficient ≠ 0) (hμ : 0 < μ) :
    R.inverseSquaredCoupling μ =
      R.oneLoopCoefficient / (8 * π ^ 2) * log (μ / R.landauPole) := by
  have hg := R.referenceCoupling_pos.ne'
  rw [inverseSquaredCoupling, landauPole, ← div_div μ,
    log_div (div_pos hμ R.referenceScale_pos).ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

/-- The inverse squared coupling vanishes at the Landau pole. -/
lemma inverseSquaredCoupling_landauPole (hb : R.oneLoopCoefficient ≠ 0) :
    R.inverseSquaredCoupling R.landauPole = 0 := by
  rw [R.inverseSquaredCoupling_eq_log_div_landauPole hb R.landauPole_pos,
    div_self R.landauPole_pos.ne', log_one, mul_zero]

/-- For a positive one-loop coefficient the inverse squared coupling at the energy scale `μ` is
  positive exactly when `μ` is above the Landau pole. -/
lemma inverseSquaredCoupling_pos_iff (hb : 0 < R.oneLoopCoefficient) (hμ : 0 < μ) :
    0 < R.inverseSquaredCoupling μ ↔ R.landauPole < μ := by
  rw [R.inverseSquaredCoupling_eq_log_div_landauPole hb.ne' hμ,
    mul_pos_iff_of_pos_left (by positivity), log_pos_iff (div_pos hμ R.landauPole_pos).le,
    one_lt_div R.landauPole_pos]

/-!

## C. The running coupling above the Landau pole

-/

/-- For a positive one-loop coefficient the running coupling solves the renormalisation group
  equation at all energy scales above the Landau pole. -/
lemma isSolutionOn_runningCoupling_Ioi (hb : 0 < R.oneLoopCoefficient) :
    R.IsSolutionOn R.runningCoupling (Ioi R.landauPole) := by
  convert R.isSolutionOn_runningCoupling using 1
  ext μ
  exact ⟨fun h => ⟨R.landauPole_pos.trans h,
    (R.inverseSquaredCoupling_pos_iff hb (R.landauPole_pos.trans h)).2 h⟩,
    fun h => (R.inverseSquaredCoupling_pos_iff hb h.1).1 h.2⟩

/-- For a positive one-loop coefficient the running coupling grows without bound as the energy
  scale is lowered to the Landau pole. -/
lemma tendsto_runningCoupling_nhdsGT_landauPole_atTop (hb : 0 < R.oneLoopCoefficient) :
    Tendsto R.runningCoupling (𝓝[>] R.landauPole) atTop := by
  have hcont : Tendsto (fun μ => √(R.inverseSquaredCoupling μ)) (𝓝[>] R.landauPole) (𝓝 0) := by
    have h := (R.hasDerivAt_inverseSquaredCoupling R.landauPole_pos).continuousAt.sqrt.tendsto
    rw [R.inverseSquaredCoupling_landauPole hb.ne', sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ μ in 𝓝[>] R.landauPole, √(R.inverseSquaredCoupling μ) ∈ Ioi 0 :=
    eventually_nhdsWithin_of_forall fun μ hμ => sqrt_pos.2
      ((R.inverseSquaredCoupling_pos_iff hb (R.landauPole_pos.trans hμ)).2 hμ)
  refine (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hcont, hpos⟩)).congr fun μ => ?_
  rw [Function.comp_apply, runningCoupling, one_div]

/-!

## D. Every solution diverges at the Landau pole

-/

namespace IsSolutionOn

variable {R : OneLoopRunning} {g : ℝ → ℝ} {I : Set ℝ} {μ : ℝ}

/-- For a positive one-loop coefficient every energy scale `μ` that a solution reaches lies above
  the Landau pole. -/
lemma landauPole_lt (h : R.IsSolutionOn g I) (hb : 0 < R.oneLoopCoefficient) (hμ : μ ∈ I) :
    R.landauPole < μ :=
  (R.inverseSquaredCoupling_pos_iff hb (h.scale_pos μ hμ)).1 (h.inverseSquaredCoupling_pos hμ)

/-- For a positive one-loop coefficient any solution defined at all scales just above the Landau
  pole grows without bound as the energy scale is lowered to the pole. -/
lemma tendsto_nhdsGT_landauPole_atTop (h : R.IsSolutionOn g I) (hb : 0 < R.oneLoopCoefficient)
    (hI : I ∈ 𝓝[>] R.landauPole) : Tendsto g (𝓝[>] R.landauPole) atTop :=
  (R.tendsto_runningCoupling_nhdsGT_landauPole_atTop hb).congr'
    (eventually_of_mem hI fun _ hμ => (h.eq_runningCoupling hμ).symm)

end IsSolutionOn

end OneLoopRunning
