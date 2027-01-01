/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.DipoleSpectrum.LogarithmicStrength
/-!

# The Bethe logarithm

## i. Overview

Bethe's mass renormalized self-energy is the part of the Lamb shift that comes from low energy
photons. Its constant term, which does not depend on the photon energy cutoff, is fixed by a
typical excitation energy of the bound state. The Bethe logarithm `log (k₀ / E₀)` measures this
mean excitation energy `k₀` in units of a reference energy `E₀`. It is the average of
`log (ω / E₀)` over the dipole spectrum, weighted by the excitation energy `ω`. Lean's `log`
takes the absolute value of its argument. For hydrogen `E₀` is usually the Rydberg energy.

For S states of hydrogen the weights have a nonzero sum, the energy weighted strength, and the
average is normalized by it. For states of nonzero orbital angular momentum that sum vanishes.

## ii. Key results

- `DipoleSpectrum.betheLogarithm` : the logarithm of the mean excitation energy.
- `DipoleSpectrum.betheLogarithm_mem_Icc` : the mean excitation energy lies within the range of
  the excitation energies.

## iii. Table of contents

- A. The Bethe logarithm

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section VIII A 1,
  equation (40), <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S8.E40>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace DipoleSpectrum
noncomputable section
open MeasureTheory Real

variable (S : DipoleSpectrum) (E₀ : ℝ)

/-!
## A. The Bethe logarithm
-/

/-- The Bethe logarithm `log (k₀ / E₀)` of the dipole spectrum, with mean excitation energy `k₀`
and reference energy `E₀`. The value is not physical when the energy weighted strength vanishes,
where Lean sets it to zero. -/
def betheLogarithm : ℝ := S.logarithmicStrength E₀ / S.energyWeightedStrength

lemma betheLogarithm_eq :
    S.betheLogarithm E₀ = S.logarithmicStrength E₀ / S.energyWeightedStrength := rfl

/-- The logarithmic energy weighted strength of a dipole spectrum is its energy weighted strength
times its Bethe logarithm. -/
lemma energyWeightedStrength_mul_betheLogarithm (h : S.energyWeightedStrength ≠ 0) :
    S.energyWeightedStrength * S.betheLogarithm E₀ = S.logarithmicStrength E₀ :=
  mul_div_cancel₀ _ h

/-- The mean excitation energy of a state lies between the smallest and largest of its
excitation energies, when these are positive. -/
lemma betheLogarithm_mem_Icc {a b : ℝ} (hE : 0 < E₀) (ha : 0 < a) (hS : S.strength ≠ 0)
    (h : ∀ᵐ ω ∂S.strength, ω ∈ Set.Icc a b) :
    S.betheLogarithm E₀ ∈ Set.Icc (log (a / E₀)) (log (b / E₀)) := by
  have hpos : 0 < S.energyWeightedStrength := by
    have hle : ∫ _, a ∂S.strength ≤ S.energyWeightedStrength :=
      integral_mono_ae (integrable_const a) S.integrable_id (h.mono fun ω hω => hω.1)
    rw [integral_const, smul_eq_mul] at hle
    have : NeZero S.strength := ⟨hS⟩
    exact lt_of_lt_of_le (mul_pos measureReal_univ_pos ha) hle
  rw [betheLogarithm_eq, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos, mul_comm,
    mul_comm (log (b / E₀)), energyWeightedStrength_eq, logarithmicStrength_eq,
    ← integral_mul_const, ← integral_mul_const]
  constructor
  · refine integral_mono_ae (S.integrable_id.mul_const _)
      (S.integrable_mul_log_div hE.ne') (h.mono fun ω hω => ?_)
    have hω0 : 0 < ω := ha.trans_le hω.1
    exact mul_le_mul_of_nonneg_left
      (log_le_log (div_pos ha hE) (div_le_div_of_nonneg_right hω.1 hE.le)) hω0.le
  · refine integral_mono_ae (S.integrable_mul_log_div hE.ne')
      (S.integrable_id.mul_const _) (h.mono fun ω hω => ?_)
    have hω0 : 0 < ω := ha.trans_le hω.1
    exact mul_le_mul_of_nonneg_left
      (log_le_log (div_pos hω0 hE) (div_le_div_of_nonneg_right hω.2 hE.le)) hω0.le

end
end DipoleSpectrum
end QuantumMechanics
