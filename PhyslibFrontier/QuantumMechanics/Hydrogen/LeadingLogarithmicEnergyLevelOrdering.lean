/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicLambShiftRatio
/-!

# Ordering of excited hydrogen levels

## i. Overview

We characterize the ordering of the first excited levels in the leading logarithmic
model by comparing the Lamb shift with the Dirac P splitting. Near the hydrogen
coupling the S shift stays below 12.3 percent of the P splitting in every excited shell.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicEnergyLevelOrdering_iff` : the ratio criterion.
- `HydrogenAtom.leadingLogarithmicEnergyLevel_one_neg_one_mem_Ioo` : the ordering near
  the hydrogen coupling.

## iii. Table of contents

- A. Ordering at finite coupling
- B. All excited shells near the hydrogen coupling

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (30)–(32), <https://arxiv.org/pdf/hep-ph/0002158#page=23>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. Ordering at finite coupling
-/

/-- The strict ordering of the first excited hydrogen levels with the S level between
the lower and upper P levels in the leading logarithmic approximation. -/
def LeadingLogarithmicEnergyLevelOrdering : Prop :=
  H.leadingLogarithmicEnergyLevel c 1 1 < H.leadingLogarithmicEnergyLevel c 1 (-1) ∧
    H.leadingLogarithmicEnergyLevel c 1 (-1) < H.leadingLogarithmicEnergyLevel c 0 (-2)

/-- For weak attraction the first excited S level lies strictly between the P levels
in the leading logarithmic model exactly when the Lamb shift is smaller than the
Dirac P splitting. -/
lemma leadingLogarithmicEnergyLevelOrdering_iff (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    H.LeadingLogarithmicEnergyLevelOrdering c ↔ H.leadingLogarithmicLambShiftRatio c < 1 := by
  rw [LeadingLogarithmicEnergyLevelOrdering, H.leadingLogarithmicLambShiftRatio_lt_one_iff c hk hα,
    and_iff_right (H.leadingLogarithmicEnergyLevel_one_lt_neg_one c 1 hk hα)]

/-- For inverse fine-structure constant between 137 and 138 the leading logarithmic
approximation places the first excited S level strictly between the two P levels. -/
lemma leadingLogarithmicEnergyLevel_one_neg_one_mem_Ioo (hk : 0 < H.k)
    (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) :
    H.leadingLogarithmicEnergyLevel c 1 (-1) ∈ Set.Ioo
      (H.leadingLogarithmicEnergyLevel c 1 1) (H.leadingLogarithmicEnergyLevel c 0 (-2)) := by
  have ha : H.fineStructureConstant c < 1 := by linarith
  exact (H.leadingLogarithmicEnergyLevelOrdering_iff c hk ha).mpr
    ((H.leadingLogarithmicLambShiftRatio_mem_Ioo c hk hlo hhi).2.trans (by norm_num))

/-!
## B. All excited shells near the hydrogen coupling
-/

/-- For inverse fine-structure constant between 137 and 138 the leading logarithmic S shift
is less than 12.3 percent of the Dirac P splitting in every excited shell. -/
lemma leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub_of_bounds
    (hk : 0 < H.k) (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) -
        H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1 <
      0.123 * (H.diracEnergyLevel c nᵣ (-2) - H.diracEnergyLevel c (nᵣ + 1) 1) := by
  apply H.leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub c hk
    (by linarith) (by norm_num) _ nᵣ
  have h := (H.leadingLogarithmicLambShift_div_rydbergEnergy_mul_sq_div_mem_Ioo c hlo hhi).2
  have hr := H.rydbergEnergy_pos hk.ne'
  have ha := H.fineStructureConstant_pos c hk
  rw [leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection_zero_neg_one_div,
    div_lt_iff₀ (by positivity)] at h
  linarith

/-- For inverse fine-structure constant between 137 and 138 the leading logarithmic
approximation puts every excited S level strictly between its P partners. -/
lemma leadingLogarithmicEnergyLevel_neg_one_mem_Ioo (hk : 0 < H.k)
    (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) ∈ Set.Ioo
      (H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1)
      (H.leadingLogarithmicEnergyLevel c nᵣ (-2)) := by
  have hl := H.leadingLogarithmicEnergyLevel_one_lt_neg_one c (nᵣ + 1) hk (by linarith)
  have hg := H.leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub_of_bounds
    c hk hlo hhi nᵣ
  refine ⟨hl, ?_⟩
  rw [leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c nᵣ
    (by decide : (-2 : ℤ) ≠ -1)]
  rw [leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c (nᵣ + 1)
    (by decide : (1 : ℤ) ≠ -1)] at hl hg
  linarith

end
end HydrogenAtom
end QuantumMechanics
