/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicLambShiftRatio
/-!

# Ordering of the first excited levels of hydrogen

## i. Overview

We characterize the ordering of the first excited levels in the leading logarithmic
model by comparing the Lamb shift with the Dirac P splitting.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicEnergyLevelOrdering_iff` : the ratio criterion.
- `HydrogenAtom.leadingLogarithmicEnergyLevel_one_neg_one_mem_Ioo` : the ordering near
  the hydrogen coupling.

## iii. Table of contents

- A. Ordering at finite coupling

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

end
end HydrogenAtom
end QuantumMechanics
