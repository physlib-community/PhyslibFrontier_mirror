/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicEnergyLevel
/-!

# The leading logarithmic Lamb shift of hydrogen

## i. Overview

We use the sign convention that a positive Lamb shift puts the first excited S level
above the lower P level. We compute the energy difference, not the transition frequency.
This approximation omits nonlogarithmic terms, including vacuum polarization.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicLambShift_eq_mul_log` : the explicit hydrogen estimate.
- `HydrogenAtom.tendsto_leadingLogarithmicLambShift_div_diracEnergyLevel_sub` : the Lamb shift
  becomes small compared with the P splitting in the nonrelativistic limit.

## iii. Table of contents

- A. The first excited doublet
- B. Comparison with the P splitting

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (30)–(32), <https://arxiv.org/pdf/hep-ph/0002158#page=23>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. The first excited doublet
-/

/-- The hydrogen Lamb shift in the leading logarithmic approximation, defined as the
energy of `2S_{1/2}` minus that of `2P_{1/2}`. -/
def leadingLogarithmicLambShift : ℝ :=
  H.leadingLogarithmicEnergyLevel c 1 (-1) - H.leadingLogarithmicEnergyLevel c 1 1

/-- The leading logarithmic Lamb shift comes entirely from the first excited S state. -/
lemma leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection :
    H.leadingLogarithmicLambShift c = H.leadingLogarithmicCorrection c 1 (-1) :=
  H.leadingLogarithmicEnergyLevel_neg_one_sub_one c 1

/-- The leading logarithmic Lamb shift is one eighth of the corresponding ground state
correction. -/
lemma leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection_zero_neg_one_div :
    H.leadingLogarithmicLambShift c = H.leadingLogarithmicCorrection c 0 (-1) / 8 := by
  rw [leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection,
    leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div]
  norm_num

/-- In units of the electron rest energy the leading logarithmic Lamb shift scales as
the fifth power of the fine-structure constant times the logarithm of its inverse square. -/
lemma leadingLogarithmicLambShift_eq_mul_log :
    H.leadingLogarithmicLambShift c = H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 5 *
      log (1 / H.fineStructureConstant c ^ 2) / (6 * π) := by
  rw [leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection,
    leadingLogarithmicCorrection_neg_one, Nat.cast_one]
  field_simp
  ring

/-- The leading logarithmic hydrogen Lamb shift is positive for weak attractive coupling. -/
lemma leadingLogarithmicLambShift_pos (hk : 0 < H.k) (hα : H.fineStructureConstant c < 1) :
    0 < H.leadingLogarithmicLambShift c :=
  sub_pos.mpr (H.leadingLogarithmicEnergyLevel_one_lt_neg_one c 1 hk hα)

/-!
## B. Comparison with the P splitting
-/

/-- The leading logarithmic Lamb shift in units of the leading Dirac P splitting
is proportional to the fine-structure constant times the logarithm of its reciprocal. -/
lemma leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div :
    H.leadingLogarithmicLambShift c /
        (H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 16) =
      32 * H.fineStructureConstant c * log (H.fineStructureConstant c)⁻¹ / (3 * π) := by
  rw [leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection,
    leadingLogarithmicCorrection_neg_one_eq_rydbergEnergy_mul, Nat.cast_one, one_div,
    log_inv, log_pow, log_inv]
  by_cases hk : H.k = 0
  · simp [fineStructureConstant, hk]
  have hr := H.rydbergEnergy_pos hk
  have ha := H.fineStructureConstant_ne_zero c hk
  norm_num
  field_simp
  ring

/-- The ratio of the leading logarithmic Lamb shift to the Dirac splitting of the first
excited P levels tends to zero in the nonrelativistic limit. -/
lemma tendsto_leadingLogarithmicLambShift_div_diracEnergyLevel_sub (hk : H.k ≠ 0) :
    Tendsto (fun c : SpeedOfLight => H.leadingLogarithmicLambShift c /
      (H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1))
      (comap SpeedOfLight.val atTop) (𝓝 0) := by
  have h := (H.tendsto_leadingLogarithmicCorrection_div_fineStructureConstant_sq 1 (-1)).div
    (H.tendsto_diracEnergyLevel_zero_neg_two_sub_one_one_div_fineStructureConstant_sq hk)
    (div_ne_zero (H.rydbergEnergy_pos hk).ne' (by norm_num))
  rw [zero_div] at h
  refine h.congr' (Eventually.of_forall fun c => ?_)
  simp only [Pi.div_apply]
  rw [leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection,
    div_div_div_cancel_right₀ (pow_ne_zero 2 (H.fineStructureConstant_ne_zero c hk))]

/-- Near the hydrogen coupling the leading logarithmic Lamb shift lies between
11.9 and 12.3 percent of the leading fine-structure term for the first excited P splitting. -/
lemma leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div_mem_Ioo
    (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) :
    H.leadingLogarithmicLambShift c /
        (H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 16) ∈ Set.Ioo 0.119 0.123 := by
  rw [leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div]
  have ha : 0 < H.fineStructureConstant c := by linarith
  have hmax : (H.fineStructureConstant c)⁻¹ ≤ (138 : ℝ) := by
    rw [← one_div, div_le_iff₀ ha]
    linarith
  have hmin : (137 : ℝ) ≤ (H.fineStructureConstant c)⁻¹ := by
    rw [← one_div, le_div_iff₀ ha]
    linarith
  have hp : log 128 = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]
    norm_num
  have hl : 4.85 < log (H.fineStructureConstant c)⁻¹ := by
    refine lt_of_lt_of_le ?_ (log_le_log (by norm_num : (0 : ℝ) < 128)
      (by linarith : (128 : ℝ) ≤ (H.fineStructureConstant c)⁻¹))
    linarith [log_two_gt_d9]
  have hu : log (H.fineStructureConstant c)⁻¹ < 4.94 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 138 / 128)
    rw [log_div (by norm_num) (by norm_num)] at h
    exact lt_of_le_of_lt (log_le_log (by positivity) hmax) (by linarith [log_two_lt_d9])
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 0.119 * (3 * 3.15 : ℝ) := by gcongr; exact pi_lt_d2.le
      _ < 32 * (1 / 138 : ℝ) * 4.85 := by norm_num
      _ ≤ _ := by gcongr
  · rw [div_lt_iff₀ (by positivity)]
    have : 0 ≤ log (H.fineStructureConstant c)⁻¹ := by linarith
    calc
      _ ≤ 32 * (1 / 137 : ℝ) * 4.94 := by gcongr
      _ < 0.123 * (3 * 3.14 : ℝ) := by norm_num
      _ ≤ _ := by gcongr; exact pi_gt_d2.le

end
end HydrogenAtom
end QuantumMechanics
