/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.Basic

/-!
# Gaussian smearing in time

## i. Overview

A sharp time measurement can be replaced by a Gaussian average over nearby times.
Here we average the evolution of an operator `A` at times `ε * s` with weight proportional
to `exp (-s²)`. The scale `ε` sets the time resolution. As it tends to zero the average
converges in norm to `A`.

For nonzero resolution, time translation of the average amounts to shifting the Gaussian.
The shift makes sense even for complex times, although the original operator may only
have a real time evolution. This gives a dense supply of entire analytic operators for
testing the KMS condition.

## ii. Key results

* `CStarDynamicalSystem.differentiable_gaussianSmearing` gives analyticity in the center.
* `CStarDynamicalSystem.tendsto_gaussianSmearing` gives convergence in norm.
* `CStarDynamicalSystem.dense_gaussianSmearing` gives density of Gaussian averages.

## iii. Table of contents

- A. Gaussian averages
- B. Analyticity in the center of the Gaussian
- C. Time translation
- D. Approximation in norm

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.3, Proposition 2.5.22](https://doi.org/10.1007/978-3-662-02520-8_2)
  [ref: bratteli_robinson_1]
-/

@[expose] public noncomputable section

namespace CStarDynamicalSystem

open Complex MeasureTheory Filter Topology

variable {𝒜 : Type*} [CStarAlgebra 𝒜] (τ : CStarDynamicalSystem 𝒜)

/-! ## A. Gaussian averages -/

/-- The evolved operator weighted by the unnormalized Gaussian centered at `z`,
with time scale `ε` and integration variable `s`. -/
def gaussianSmearingIntegrand (A : 𝒜) (ε : ℝ) (z : ℂ) (s : ℝ) : 𝒜 :=
  exp (-((s : ℂ) - z) ^ 2) • τ (ε * s) A

/-- The Gaussian average of the time evolution of an operator `A` at times `ε * s`,
where `ε` is the smearing time scale. The Gaussian is centered at `z` in the integration
variable `s`. -/
def gaussianSmearing (A : 𝒜) (ε : ℝ) (z : ℂ) : 𝒜 :=
  (Real.sqrt Real.pi)⁻¹ • ∫ s : ℝ, τ.gaussianSmearingIntegrand A ε z s

variable (A : 𝒜) (ε : ℝ)

lemma norm_gaussianSmearingIntegrand_le (s : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖τ.gaussianSmearingIntegrand A ε z s‖ ≤
      Real.exp (-(1 / 2) * s ^ 2) * (Real.exp (R ^ 2) * ‖A‖) := by
  rw [gaussianSmearingIntegrand, norm_smul, norm_apply, norm_exp, ← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm, normSq_apply] at h
  simp only [neg_re, pow_two, mul_re, sub_re, sub_im, ofReal_re, ofReal_im]
  nlinarith [sq_nonneg (s - 2 * z.re)]

lemma continuous_gaussianSmearingIntegrand (z : ℂ) :
    Continuous (τ.gaussianSmearingIntegrand A ε z) := by
  have h : Continuous (fun s : ℝ => exp (-((s : ℂ) - z) ^ 2)) := by fun_prop
  exact h.smul ((τ.continuous_apply A).comp (continuous_const.mul continuous_id))

lemma integrable_gaussianSmearingIntegrand (z : ℂ) :
    Integrable (τ.gaussianSmearingIntegrand A ε z) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
    (Real.exp (‖z‖ ^ 2) * ‖A‖)) ?_ (Eventually.of_forall fun s =>
      τ.norm_gaussianSmearingIntegrand_le A ε s (le_refl ‖z‖))
  exact (τ.continuous_gaussianSmearingIntegrand A ε z).aestronglyMeasurable

/-! ## B. Analyticity in the center of the Gaussian -/

/-- The Gaussian average of an operator is entire in the center of the Gaussian. -/
lemma differentiable_gaussianSmearing : Differentiable ℂ (τ.gaussianSmearing A ε) := by
  let F := τ.gaussianSmearingIntegrand A ε
  let F' := fun (z : ℂ) (s : ℝ) =>
    (exp (-((s : ℂ) - z) ^ 2) * (2 * (s - z))) • τ (ε * s) A
  intro z
  let R := ‖z‖ + 1
  have hs : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  have hi : Integrable (fun s : ℝ =>
      2 * ((‖s‖ + R) * Real.exp (-(1 / 2) * s ^ 2)) * (Real.exp (R ^ 2) * ‖A‖)) := by
    have hp : (0 : ℝ) < 1 / 2 := by norm_num
    simpa only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      add_mul] using
      (((integrable_mul_exp_neg_mul_sq hp).norm.add
        ((integrable_exp_neg_mul_sq hp).const_mul R)).const_mul 2).mul_const
          (Real.exp (R ^ 2) * ‖A‖)
  have hd : ∀ s : ℝ, ∀ w : ℂ, HasDerivAt (fun x => F x s) (F' w s) w := by
    intro s w
    simpa [F, F', gaussianSmearingIntegrand] using
      ((((hasDerivAt_id' w).const_sub (s : ℂ)).pow 2).neg.cexp.smul_const
      (τ (ε * s) A))
  have hm : AEStronglyMeasurable (F' z) volume := by
    exact (Continuous.smul (by fun_prop) ((τ.continuous_apply A).comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hbound (s : ℝ) {w : ℂ} (hz : ‖w‖ ≤ R) :
      ‖(exp (-((s : ℂ) - w) ^ 2) * (2 * (s - w))) • τ (ε * s) A‖ ≤
        2 * ((‖s‖ + R) * Real.exp (-(1 / 2) * s ^ 2)) * (Real.exp (R ^ 2) * ‖A‖) := by
    rw [mul_comm (exp _), mul_smul, norm_smul, norm_mul, norm_ofNat, mul_assoc, mul_assoc,
      mul_assoc]
    have h : ‖(s : ℂ) - w‖ ≤ ‖s‖ + R :=
      (norm_sub_le _ _).trans (by rw [norm_real]; exact add_le_add le_rfl hz)
    have hb := τ.norm_gaussianSmearingIntegrand_le A ε s hz
    rw [gaussianSmearingIntegrand] at hb
    have hR := (norm_nonneg w).trans hz
    gcongr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (Eventually.of_forall fun w => (τ.integrable_gaussianSmearingIntegrand A ε w).1)
    (τ.integrable_gaussianSmearingIntegrand A ε z) hm
    (Eventually.of_forall fun s w hw => hbound s (le_of_lt hw)) hi
    (Eventually.of_forall fun s w _ => hd s w)
  exact h.2.differentiableAt.const_smul _

/-! ## C. Time translation -/

/-- Evolving a Gaussian average shifts its center by the elapsed time in units of the
smearing scale. -/
lemma gaussianSmearing_add_ofReal (z : ℂ) (t : ℝ) :
    τ.gaussianSmearing A ε (z + t) = τ (ε * t) (τ.gaussianSmearing A ε z) := by
  let L : 𝒜 →L[ℂ] 𝒜 := ContinuousLinearMap.mk (τ (ε * t)).toAlgEquiv.toLinearMap
    (StarAlgEquiv.isometry (τ (ε * t))).continuous
  have hL (B : 𝒜) : L B = τ (ε * t) B := rfl
  simp only [gaussianSmearing]
  have hr (r : ℝ) (B : 𝒜) : L (r • B) = r • L B := (L.restrictScalars ℝ).map_smul r B
  rw [← hL, hr, ← L.integral_comp_comm
    (τ.integrable_gaussianSmearingIntegrand A ε z), ← integral_add_right_eq_self
      (τ.gaussianSmearingIntegrand A ε (z + t)) t]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  simp only [gaussianSmearingIntegrand]
  rw [map_smul, hL, ofReal_add, add_sub_add_right_eq_sub, add_comm s, mul_add, apply_add]

lemma differentiable_gaussianSmearing_add_div (z : ℂ) :
    Differentiable ℂ (fun w => τ.gaussianSmearing A ε (z + w / ε)) :=
  (τ.differentiable_gaussianSmearing A ε).comp (by fun_prop)

lemma gaussianSmearing_add_div (hε : ε ≠ 0) (z : ℂ) (t : ℝ) :
    τ.gaussianSmearing A ε (z + t / (ε : ℂ)) = τ t (τ.gaussianSmearing A ε z) := by
  rw [← ofReal_div, gaussianSmearing_add_ofReal, mul_div_cancel₀ _ hε]

/-! ## D. Approximation in norm -/

lemma gaussianSmearing_zero : τ.gaussianSmearing A ε 0 =
    (Real.sqrt Real.pi)⁻¹ • ∫ s : ℝ, Real.exp (-1 * s ^ 2) • τ (ε * s) A := by
  simp [gaussianSmearing, gaussianSmearingIntegrand, ← ofReal_exp,
    ← ofReal_pow, ← ofReal_neg, Complex.coe_smul]

/-- At zero scale the centered Gaussian average is the original operator. -/
@[simp] lemma gaussianSmearing_zero_zero : τ.gaussianSmearing A 0 0 = A := by
  rw [gaussianSmearing_zero]
  simp only [zero_mul, apply_zero, integral_smul_const, integral_gaussian, div_one]
  exact inv_smul_smul₀ (by positivity) _

/-- Centered Gaussian averages converge in norm to the original operator as the time scale
shrinks to zero. -/
lemma tendsto_gaussianSmearing :
    Tendsto (fun δ : ℝ => τ.gaussianSmearing A δ 0) (𝓝 0) (𝓝 A) := by
  let F := fun δ s : ℝ => Real.exp (-1 * s ^ 2) • τ (δ * s) A
  have h : Tendsto (fun δ => ∫ s, F δ s) (𝓝 0) (𝓝 (∫ s, F 0 s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ => Real.exp (-1 * s ^ 2) * ‖A‖) (Eventually.of_forall fun δ => ?_)
      (Eventually.of_forall fun δ => Eventually.of_forall fun s => ?_)
      ((integrable_exp_neg_mul_sq one_pos).mul_const _) (Eventually.of_forall fun s => ?_)
    · have hc : Continuous (fun x : ℝ => Real.exp (-1 * x ^ 2)) := by fun_prop
      exact (hc.smul ((τ.continuous_apply A).comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · simp [F, norm_smul]
    · exact (continuous_const.smul ((τ.continuous_apply A).comp
        (continuous_id.mul continuous_const))).continuousAt
  have ht : Tendsto (fun δ => τ.gaussianSmearing A δ 0) (𝓝 0)
      (𝓝 (τ.gaussianSmearing A 0 0)) := by
    simp only [gaussianSmearing_zero]
    exact h.const_smul _
  rwa [gaussianSmearing_zero_zero] at ht

/-- Centered Gaussian averages at nonzero scales are norm-dense in the operator algebra. -/
lemma dense_gaussianSmearing :
    Dense {C : 𝒜 | ∃ (B : 𝒜) (δ : ℝ), δ ≠ 0 ∧ C = τ.gaussianSmearing B δ 0} := by
  intro B
  apply mem_closure_of_tendsto ((τ.tendsto_gaussianSmearing B).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ)))
  exact eventually_mem_nhdsWithin.mono fun δ hδ => ⟨B, δ, hδ, rfl⟩

end CStarDynamicalSystem
