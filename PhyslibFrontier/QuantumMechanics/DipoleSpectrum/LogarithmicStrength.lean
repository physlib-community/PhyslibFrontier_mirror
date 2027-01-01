/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.DipoleSpectrum.EnergyWeightedStrength
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The logarithmic energy weighted strength of a dipole spectrum

## i. Overview

Bethe's self-energy of a bound electron grows logarithmically with the photon energy cutoff. The
part that does not depend on the cutoff records how large the excitation energies of the bound
state are, on a logarithmic scale. It is set by the logarithmic energy weighted strength. This is
the sum of `ω log (ω / E₀)` over the dipole spectrum, with `ω` the excitation energy and `E₀` a
reference energy. Lean's `log` takes the absolute value of its argument, so negative `ω` enter
through `|ω|`.

## ii. Key results

- `DipoleSpectrum.logarithmicStrength` : the logarithmic energy weighted strength.
- `DipoleSpectrum.tendsto_integral_mul_log_sub` : the photon energy integral at large cutoff.

## iii. Table of contents

- A. The logarithmic energy weighted strength
- B. Large photon energy cutoff

## iv. References

* H. A. Bethe, The Electromagnetic Shift of Energy Levels, Phys. Rev. 72 (1947), 339–341, the
  whole paper, the original nonrelativistic calculation,
  <https://doi.org/10.1103/PhysRev.72.339>. [ref: bethe_1947]
* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section VIII A 1,
  equation (40), the Bethe logarithm,
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S8.E40>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace DipoleSpectrum
noncomputable section
open MeasureTheory Real Filter Topology

variable (S : DipoleSpectrum) (E₀ : ℝ)

/-!
## A. The logarithmic energy weighted strength
-/

/-- The logarithmic energy weighted strength of the dipole spectrum, the sum of
`ω log (ω / E₀)` over the excitation energies `ω` with reference energy `E₀`. Lean's `log` takes
the absolute value of its argument, so negative `ω` enter through `|ω|`. -/
def logarithmicStrength : ℝ := ∫ ω, ω * log (ω / E₀) ∂S.strength

lemma logarithmicStrength_eq :
    S.logarithmicStrength E₀ = ∫ ω, ω * log (ω / E₀) ∂S.strength := rfl

/-- A change of reference energy shifts the logarithmic energy weighted strength of a dipole
spectrum by its energy weighted strength times the logarithm of the ratio of the reference
energies. -/
lemma logarithmicStrength_eq_add_mul_log_div {E₁ : ℝ} (hE : E₀ ≠ 0) (hE₁ : E₁ ≠ 0) :
    S.logarithmicStrength E₁ =
      S.logarithmicStrength E₀ + S.energyWeightedStrength * log (E₀ / E₁) := by
  rw [logarithmicStrength_eq, logarithmicStrength_eq, energyWeightedStrength_eq,
    ← integral_mul_const, ← integral_add (S.integrable_mul_log_div hE)
      (S.integrable_id.mul_const _)]
  congr 1
  funext ω
  by_cases hω : ω = 0
  · simp [hω]
  rw [log_div hω hE₁, log_div hω hE, log_div hE hE₁]
  ring

/-!
## B. Large photon energy cutoff
-/

private lemma eventually_ae_norm_mul_log_one_add_div_le :
    ∀ᶠ K in atTop, ∀ᵐ ω ∂S.strength,
      ‖ω * log (1 + ω / K)‖ ≤ 2 * log 2 * ‖ω‖ + ‖ω * log ω‖ := by
  obtain ⟨B, hB⟩ := S.exists_ae_neg_le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * B)] with K hK hKB
  refine hB.mono fun ω hω => ?_
  have hK0 : 0 < K := by linarith
  have hlo : 1 / 2 ≤ 1 + ω / K := by
    have : -(1 / 2) ≤ ω / K := by
      rw [le_div_iff₀ hK0]
      linarith
    linarith
  have hhi : 1 + ω / K ≤ 1 + |ω| := by
    have h1 : ω / K ≤ |ω| / K := div_le_div_of_nonneg_right (le_abs_self ω) hK0.le
    have h2 : |ω| / K ≤ |ω| := div_le_self (abs_nonneg ω) hK
    linarith
  have habs : log (1 + |ω|) ≤ log 2 + |log ω| := by
    rcases le_total |ω| 1 with h1 | h1
    · have := log_le_log (by positivity) (show 1 + |ω| ≤ 2 by linarith)
      linarith [abs_nonneg (log ω)]
    · have := log_le_log (by positivity) (show 1 + |ω| ≤ 2 * |ω| by linarith)
      rw [log_mul two_ne_zero (by linarith), log_abs] at this
      linarith [le_abs_self (log ω)]
  have hlog : |log (1 + ω / K)| ≤ 2 * log 2 + |log ω| := by
    have h2 := log_nonneg (one_le_two (α := ℝ))
    have hlow := log_le_log (by norm_num) hlo
    rw [one_div, log_inv] at hlow
    have hupp := log_le_log (by linarith) hhi
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (log ω)]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_comm (2 * log 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left hlog (abs_nonneg ω)

private lemma aestronglyMeasurable_mul_log_one_add_div (K : ℝ) :
    AEStronglyMeasurable (fun ω => ω * log (1 + ω / K)) S.strength :=
  (measurable_id.mul
    (measurable_log.comp ((measurable_id.div_const K).const_add 1))).aestronglyMeasurable

private lemma integrable_norm_add_norm_mul_log :
    Integrable (fun ω : ℝ => 2 * log 2 * ‖ω‖ + ‖ω * log ω‖) S.strength :=
  (S.integrable_id.norm.const_mul _).add S.integrable_mul_log.norm

private lemma tendsto_integral_mul_log_one_add_div :
    Tendsto (fun K => ∫ ω, ω * log (1 + ω / K) ∂S.strength) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := S.strength)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall S.aestronglyMeasurable_mul_log_one_add_div)
    S.eventually_ae_norm_mul_log_one_add_div_le S.integrable_norm_add_norm_mul_log
    (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun K : ℝ => 1 + ω / K) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop ω).const_add 1
  simpa using (h1.log one_ne_zero).const_mul ω

/-- At a large photon energy cutoff `K`, the integral of `ω log ((K + ω) / ω)` over the
excitation energies `ω` of a dipole spectrum grows as the energy weighted strength of that
spectrum times the logarithm of the cutoff over the reference energy `E₀`, and its constant term
is minus the logarithmic energy weighted strength with reference energy `E₀`. -/
lemma tendsto_integral_mul_log_sub (hE : E₀ ≠ 0) :
    Tendsto (fun K => ∫ ω, ω * log ((K + ω) / ω) ∂S.strength -
      (S.energyWeightedStrength * log (K / E₀) - S.logarithmicStrength E₀)) atTop (𝓝 0) := by
  refine S.tendsto_integral_mul_log_one_add_div.congr' ?_
  obtain ⟨B, hB⟩ := S.exists_ae_neg_le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * B),
    S.eventually_ae_norm_mul_log_one_add_div_le] with K hK hKB hbound
  have hK0 : K ≠ 0 := by linarith
  have hae : ∀ᵐ ω ∂S.strength, ω * log ((K + ω) / ω) =
      ω * log (K / E₀) - ω * log (ω / E₀) + ω * log (1 + ω / K) := by
    refine hB.mono fun ω hω => ?_
    by_cases hω0 : ω = 0
    · simp [hω0]
    have hKω : K + ω ≠ 0 := by linarith
    rw [show 1 + ω / K = (K + ω) / K by field_simp, log_div hKω hω0, log_div hK0 hE,
      log_div hω0 hE, log_div hKω hK0]
    ring
  have hR : Integrable (fun ω => ω * log (1 + ω / K)) S.strength :=
    S.integrable_norm_add_norm_mul_log.mono' (S.aestronglyMeasurable_mul_log_one_add_div K) hbound
  have hM := S.integrable_id.mul_const (log (K / E₀))
  have hL := S.integrable_mul_log_div hE
  have hML : Integrable (fun ω => ω * log (K / E₀) - ω * log (ω / E₀)) S.strength := hM.sub hL
  rw [integral_congr_ae hae, integral_add hML hR, integral_sub hM hL,
    integral_mul_const, ← energyWeightedStrength_eq, ← logarithmicStrength_eq]
  ring

end
end DipoleSpectrum
end QuantumMechanics
