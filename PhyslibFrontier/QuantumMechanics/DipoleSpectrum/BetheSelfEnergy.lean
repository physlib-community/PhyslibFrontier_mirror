/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.DipoleSpectrum.BetheLogarithm
public import Physlib.Relativity.SpeedOfLight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
/-!

# Bethe's self-energy of a bound electron

## i. Overview

Bethe computed the shift of a bound level from the emission and reabsorption of transverse
photons, in second order perturbation theory and in the dipole approximation. A photon of energy
`k` below the cutoff `K` contributes `-(2 α / (3 π m² c²)) Σ |⟨j|p|n⟩|² k / (ω + k)` per unit
photon energy, with `ω = E_j - E_n`. Here `p` is the momentum operator, `n` is the bound state
and the sum runs over the intermediate states `j`. Also `α` is the fine-structure constant, `m`
the electron mass and `c` the speed of light.

A free electron has the same shift with `ω = 0`. That part is already contained in the observed
mass, so it is subtracted. For a state with downward transitions the photon integral is a
principal value, so we define the renormalized self-energy by its evaluated form.

## ii. Key results

- `DipoleSpectrum.betheSelfEnergy` : the mass renormalized level shift.
- `DipoleSpectrum.betheSelfEnergy_eq_mul_intervalIntegral` : it is an integral over the photon
  energy up to the cutoff.
- `DipoleSpectrum.betheSelfEnergy_eq_sub_integral` : it is the bound electron shift minus
  the free electron shift.
- `DipoleSpectrum.tendsto_betheSelfEnergy_sub` : its behaviour at large cutoff.

## iii. Table of contents

- A. The renormalized self-energy
- B. Mass renormalization
- C. Large cutoff

## iv. References

* H. A. Bethe, The Electromagnetic Shift of Energy Levels, Phys. Rev. 72 (1947), 339–341, the
  whole paper, the original nonrelativistic calculation,
  <https://doi.org/10.1103/PhysRev.72.339>. [ref: bethe_1947]
* Wikipedia, Lamb shift, section "In the hydrogen spectrum", mass renormalization as the
  difference between the shifts of a bound and a free electron,
  <https://en.wikipedia.org/wiki/Lamb_shift>. [ref: wikipedia_lamb_shift]
* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section VIII A 1,
  equation (40), the logarithmic self-energy and the Bethe logarithm in the complete one-loop
  result, <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S8.E40>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace DipoleSpectrum
noncomputable section
open MeasureTheory Real Filter Topology

variable (S : DipoleSpectrum) (α m : ℝ) (c : SpeedOfLight)

/-!
## A. The renormalized self-energy
-/

/-- Bethe's mass renormalized self-energy of a bound state with photon energy cutoff `K`,
for fine-structure constant `α`, electron mass `m` and speed of light `c`. -/
def betheSelfEnergy (K : ℝ) : ℝ :=
  2 * α / (3 * π * (m * c) ^ 2) * ∫ ω, ω * log ((K + ω) / ω) ∂S.strength

lemma betheSelfEnergy_eq (K : ℝ) :
    S.betheSelfEnergy α m c K =
      2 * α / (3 * π * (m * c) ^ 2) * ∫ ω, ω * log ((K + ω) / ω) ∂S.strength := rfl

/-!
## B. Mass renormalization
-/

private lemma ae_norm_div_add_le_one (h : ∀ᵐ ω ∂S.strength, 0 ≤ ω) :
    ∀ᵐ ω ∂S.strength, ∀ k : ℝ, 0 < k → ‖ω / (ω + k)‖ ≤ 1 := by
  refine h.mono fun ω hω k hk => ?_
  rw [norm_of_nonneg (div_nonneg hω (by linarith)), div_le_one (by linarith)]
  linarith

private lemma integrable_div_add_prod (h : ∀ᵐ ω ∂S.strength, 0 ≤ ω) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (Function.uncurry fun k ω : ℝ => ω / (ω + k))
      ((volume.restrict (Set.uIoc 0 K)).prod S.strength) := by
  have hae : ∀ᵐ p ∂(volume.restrict (Set.uIoc 0 K)).prod S.strength,
      0 < p.1 ∧ ∀ k : ℝ, 0 < k → ‖p.2 / (p.2 + k)‖ ≤ 1 := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_ |>.and
      (Measure.quasiMeasurePreserving_snd.ae (S.ae_norm_div_add_le_one h))
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with k hk
    rw [Set.uIoc_of_le hK] at hk
    exact hk.1
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 K)) := by
    rw [Set.uIoc_of_le hK]
    infer_instance
  exact .of_bound (measurable_snd.div (measurable_snd.add measurable_fst)).aestronglyMeasurable
    1 (hae.mono fun p hp => hp.2 p.1 hp.1)

/-- For a state with no downward transitions, the renormalized self-energy is an integral over
the photon energies up to the cutoff of the excitation energies divided by the energy
denominators. -/
lemma betheSelfEnergy_eq_mul_intervalIntegral (h : ∀ᵐ ω ∂S.strength, 0 ≤ ω) {K : ℝ}
    (hK : 0 ≤ K) :
    S.betheSelfEnergy α m c K =
      2 * α / (3 * π * (m * c) ^ 2) * ∫ k in (0 : ℝ)..K, ∫ ω, ω / (ω + k) ∂S.strength := by
  rw [betheSelfEnergy_eq]
  congr 1
  symm
  rw [intervalIntegral_integral_swap (S.integrable_div_add_prod h hK)]
  refine integral_congr_ae (h.mono fun ω hω => ?_)
  rcases hω.eq_or_lt with rfl | hω
  · simp
  simp only [div_eq_mul_inv ω]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹), add_zero,
    integral_inv_of_pos hω (by linarith), add_comm ω K, div_eq_mul_inv]

/-- For a state with no downward transitions, the renormalized self-energy is the shift of the
bound electron by photons below the cutoff minus the shift of a free electron with the same
momentum distribution. -/
lemma betheSelfEnergy_eq_sub_integral (h : ∀ᵐ ω ∂S.strength, 0 ≤ ω) {K : ℝ}
    (hK : 0 ≤ K) :
    S.betheSelfEnergy α m c K =
      -(2 * α / (3 * π * (m * c) ^ 2)) * (∫ k in (0 : ℝ)..K, ∫ ω, k / (ω + k) ∂S.strength) -
        -(2 * α / (3 * π * (m * c) ^ 2)) *
          ∫ _ in (0 : ℝ)..K, S.strength.real Set.univ := by
  have hsplit : ∫ k in (0 : ℝ)..K, ∫ ω, k / (ω + k) ∂S.strength =
      (∫ _ in (0 : ℝ)..K, S.strength.real Set.univ) -
        ∫ k in (0 : ℝ)..K, ∫ ω, ω / (ω + k) ∂S.strength := by
    have hI : IntervalIntegrable (fun k => ∫ ω, ω / (ω + k) ∂S.strength) volume 0 K :=
      intervalIntegrable_iff.mpr (S.integrable_div_add_prod h hK).integral_prod_left
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hI]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun k hk => ?_)
    rw [Set.uIoc_of_le hK] at hk
    have hk0 : 0 < k := hk.1
    have heq : ∫ ω, k / (ω + k) ∂S.strength = ∫ ω, (1 - ω / (ω + k)) ∂S.strength := by
      refine integral_congr_ae (h.mono fun ω hω => ?_)
      have : ω + k ≠ 0 := by linarith
      dsimp only
      field_simp
      ring
    have hdiv : Integrable (fun ω => ω / (ω + k)) S.strength :=
      .of_bound (measurable_id.div (measurable_id.add_const k)).aestronglyMeasurable 1
        ((S.ae_norm_div_add_le_one h).mono fun _ hω => hω k hk0)
    rw [heq, integral_sub (integrable_const 1) hdiv, integral_const, smul_eq_mul, mul_one]
  rw [S.betheSelfEnergy_eq_mul_intervalIntegral α m c h hK, hsplit]
  ring

/-!
## C. Large cutoff
-/

/-- At a large photon energy cutoff, Bethe's renormalized self-energy grows as the logarithm of
the cutoff over the reference energy `E₀`, with a coefficient set by the energy weighted strength
of the dipole spectrum and a constant term set by its logarithmic energy weighted strength. -/
lemma tendsto_betheSelfEnergy_sub {E₀ : ℝ} (hE : E₀ ≠ 0) :
    Tendsto (fun K => S.betheSelfEnergy α m c K -
      2 * α / (3 * π * (m * c) ^ 2) *
        (S.energyWeightedStrength * log (K / E₀) - S.logarithmicStrength E₀))
      atTop (𝓝 0) := by
  simpa only [betheSelfEnergy_eq, mul_sub, mul_zero] using
    (S.tendsto_integral_mul_log_sub E₀ hE).const_mul (2 * α / (3 * π * (m * c) ^ 2))

end
end DipoleSpectrum
end QuantumMechanics
