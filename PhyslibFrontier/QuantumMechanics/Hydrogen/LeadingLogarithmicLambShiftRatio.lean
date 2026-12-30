/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicLambShift
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
/-!

# The leading logarithmic Lamb shift relative to the P splitting

## i. Overview

For the first excited shell of hydrogen we measure the S shift in units of the Dirac
fine-structure splitting of the P levels. This removes the overall energy scale.
We bound the error from replacing the P splitting by its leading term, keeping the
leading logarithmic model of the radiative correction fixed throughout.
The numerical bounds are conditional on a range of couplings. They do not bound the
error from neglected radiative terms or predict an interval for the measured shift.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicLambShiftRatio_bounds` : finite coupling bounds.
- `HydrogenAtom.leadingLogarithmicLambShiftRatio_mem_Ioo` : numerical bounds near the
  hydrogen coupling.

## iii. Table of contents

- A. Ratio and leading term
- B. Error from the fine-structure approximation
- C. The first excited shell near the hydrogen coupling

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
## A. Ratio and leading term
-/

/-- The leading logarithmic Lamb shift of hydrogen divided by the Dirac splitting
of the first excited P levels. At zero coupling both splittings vanish and the
quotient is set to zero. -/
def leadingLogarithmicLambShiftRatio : ℝ :=
  H.leadingLogarithmicLambShift c /
    (H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1)

/-- For weak attraction the leading logarithmic Lamb shift is a positive multiple
of the Dirac P splitting. -/
lemma leadingLogarithmicLambShiftRatio_pos (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    0 < H.leadingLogarithmicLambShiftRatio c := by
  have ha := H.fineStructureConstant_pos c hk
  exact div_pos (H.leadingLogarithmicLambShift_pos c hk hα)
    (sub_pos.mpr (H.diracEnergyLevel_one_one_lt_zero_neg_two c hk.ne'
      (by rwa [abs_of_pos ha])))

/-- For weak attraction the first excited S level lies below the upper P level in
the leading logarithmic model exactly when the leading logarithmic Lamb shift
divided by the Dirac P splitting is below unity. -/
lemma leadingLogarithmicLambShiftRatio_lt_one_iff (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    H.leadingLogarithmicLambShiftRatio c < 1 ↔
      H.leadingLogarithmicEnergyLevel c 1 (-1) < H.leadingLogarithmicEnergyLevel c 0 (-2) := by
  have ha := H.fineStructureConstant_pos c hk
  have hg := sub_pos.mpr (H.diracEnergyLevel_one_one_lt_zero_neg_two c hk.ne'
    (by rwa [abs_of_pos ha]))
  rw [leadingLogarithmicLambShiftRatio, div_lt_one hg,
    leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection,
    ← sub_pos (a := H.leadingLogarithmicEnergyLevel c 0 (-2)),
    leadingLogarithmicEnergyLevel_zero_neg_two_sub_one_neg_one, sub_pos]

/-- For weak attraction, the ratio of the leading logarithmic Lamb shift to the full
Dirac splitting of the first excited P levels, divided by the product of the fine-structure
constant and the logarithm of its reciprocal, is inversely proportional to that splitting
in units of its leading term. -/
lemma leadingLogarithmicLambShiftRatio_div_mul_log (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    H.leadingLogarithmicLambShiftRatio c /
        (H.fineStructureConstant c * log (H.fineStructureConstant c)⁻¹) =
      (2 * H.rydbergEnergy / (3 * π)) /
        ((H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1) /
          H.fineStructureConstant c ^ 2) := by
  have ha := H.fineStructureConstant_pos c hk
  have hl := log_pos (one_lt_inv₀ ha |>.mpr hα)
  have hg := sub_pos.mpr (H.diracEnergyLevel_one_one_lt_zero_neg_two c hk.ne'
    (by rwa [abs_of_pos ha]))
  have hr := H.rydbergEnergy_pos hk.ne'
  have he := (div_eq_iff (by positivity : H.rydbergEnergy *
    H.fineStructureConstant c ^ 2 / 16 ≠ 0)).mp
      (H.leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div c)
  rw [leadingLogarithmicLambShiftRatio, he]
  generalize log (H.fineStructureConstant c)⁻¹ = l at hl ⊢
  field_simp
  ring

/-- In the nonrelativistic limit for attractive Coulomb potentials, the ratio of the
leading logarithmic Lamb shift to the Dirac P splitting approaches a universal constant
after division by the fine-structure constant times the logarithm of its reciprocal. -/
lemma tendsto_leadingLogarithmicLambShiftRatio_div_mul_log (hk : 0 < H.k) :
    Tendsto (fun c : SpeedOfLight => H.leadingLogarithmicLambShiftRatio c /
      (H.fineStructureConstant c * log (H.fineStructureConstant c)⁻¹))
      (comap SpeedOfLight.val atTop) (𝓝 (32 / (3 * π))) := by
  have hr := H.rydbergEnergy_pos hk.ne'
  have h := (tendsto_const_nhds (x := 2 * H.rydbergEnergy / (3 * π))).div
    (H.tendsto_diracEnergyLevel_zero_neg_two_sub_one_one_div_fineStructureConstant_sq hk.ne')
    (by positivity)
  rw [show 2 * H.rydbergEnergy / (3 * π) / (H.rydbergEnergy / 16) =
    32 / (3 * π) by field_simp; norm_num] at h
  refine h.congr' ?_
  filter_upwards [H.eventually_abs_fineStructureConstant_lt_one] with c hc
  exact (H.leadingLogarithmicLambShiftRatio_div_mul_log c hk (lt_of_abs_lt hc)).symm

/-!
## B. Error from the fine-structure approximation
-/

/-- For weak attraction, using only the leading term of the Dirac P splitting
overestimates the ratio of the leading logarithmic Lamb shift to that splitting by at
most a factor of one plus thirty-two times the square of the fine-structure constant. -/
lemma leadingLogarithmicLambShiftRatio_bounds (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    let a := H.fineStructureConstant c
    let r := 32 * a * log a⁻¹ / (3 * π)
    r / (1 + 32 * a ^ 2) ≤ H.leadingLogarithmicLambShiftRatio c ∧
      H.leadingLogarithmicLambShiftRatio c ≤ r := by
  have ha := H.fineStructureConstant_pos c hk
  have habs : |H.fineStructureConstant c| < 1 := by rwa [abs_of_pos ha]
  have hr := H.rydbergEnergy_pos hk.ne'
  have hl := H.leadingLogarithmicLambShift_pos c hk hα
  have hg := sub_pos.mpr (H.diracEnergyLevel_one_one_lt_zero_neg_two c hk.ne' habs)
  dsimp only
  rw [← H.leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div c,
    leadingLogarithmicLambShiftRatio, div_div]
  constructor
  · apply div_le_div_of_nonneg_left hl.le hg
    refine le_trans (
    diracEnergyLevel_zero_neg_two_sub_one_one_le_rydbergEnergy_mul_fineStructureConstant_sq_div_add
        H c habs) ?_
    exact le_of_eq (by ring)
  · exact div_le_div_of_nonneg_left hl.le (by positivity)
      (H.rydbergEnergy_mul_fineStructureConstant_sq_div_le_diracEnergyLevel_zero_neg_two_sub_one_one
        c habs)

/-- For weak attraction, replacing the Dirac P splitting by its leading term in the
ratio of the leading logarithmic Lamb shift to that splitting incurs an absolute error
bounded by a constant times the cube of the fine-structure constant times the logarithm
of its reciprocal. -/
lemma abs_leadingLogarithmicLambShiftRatio_sub_le (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    let a := H.fineStructureConstant c
    |H.leadingLogarithmicLambShiftRatio c - 32 * a * log a⁻¹ / (3 * π)| ≤
      1024 * a ^ 3 * log a⁻¹ / (3 * π) := by
  intro a
  obtain ⟨hlo, hhi⟩ := H.leadingLogarithmicLambShiftRatio_bounds c hk hα
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  have h := (div_le_iff₀ (by positivity : 0 < 1 + 32 * a ^ 2)).mp hlo
  calc
    _ ≤ H.leadingLogarithmicLambShiftRatio c * (32 * a ^ 2) := by linarith
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ 32 * a ^ 2)).trans ?_
      exact le_of_eq (by ring)

/-!
## C. The first excited shell near the hydrogen coupling
-/

/-- For inverse fine-structure constant between 137 and 138 the leading logarithmic
Lamb shift lies between 11.8 and 12.3 percent of the Dirac P splitting. -/
lemma leadingLogarithmicLambShiftRatio_mem_Ioo (hk : 0 < H.k)
    (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) :
    H.leadingLogarithmicLambShiftRatio c ∈ Set.Ioo 0.118 0.123 := by
  have hlog : 4.85 < log (H.fineStructureConstant c)⁻¹ ∧
      log (H.fineStructureConstant c)⁻¹ < 4.94 := by
    have ha : 0 < H.fineStructureConstant c := by linarith
    have hmin : (137 : ℝ) ≤ (H.fineStructureConstant c)⁻¹ := by
      rw [← one_div, le_div_iff₀ ha]
      linarith
    have hmax : (H.fineStructureConstant c)⁻¹ ≤ (138 : ℝ) := by
      rw [← one_div, div_le_iff₀ ha]
      linarith
    have hp : log 128 = 7 * log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]
      norm_num
    constructor
    · refine lt_of_lt_of_le ?_ (log_le_log (by norm_num : (0 : ℝ) < 128)
        (by linarith : (128 : ℝ) ≤ (H.fineStructureConstant c)⁻¹))
      linarith [log_two_gt_d9]
    · have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 138 / 128)
      rw [log_div (by norm_num) (by norm_num)] at h
      exact lt_of_le_of_lt (log_le_log (by positivity) hmax) (by linarith [log_two_lt_d9])
  obtain ⟨hl, hu⟩ := hlog
  obtain ⟨hmin, hmax⟩ := H.leadingLogarithmicLambShiftRatio_bounds c hk (by linarith)
  have ha := H.fineStructureConstant_pos c hk
  constructor
  · refine lt_of_lt_of_le ?_ hmin
    rw [div_div, lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 0.118 * (3 * 3.15 * (1 + 32 * (1 / 137 : ℝ) ^ 2)) := by
        gcongr
        exact pi_lt_d2.le
      _ < 32 * (1 / 138 : ℝ) * 4.85 := by norm_num
      _ ≤ _ := by gcongr
  · refine lt_of_le_of_lt hmax ?_
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ ≤ 32 * (1 / 137 : ℝ) * 4.94 := by gcongr
      _ < 0.123 * (3 * 3.14 : ℝ) := by norm_num
      _ ≤ _ := by gcongr; exact pi_gt_d2.le

end
end HydrogenAtom
end QuantumMechanics
