/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.DiracEnergyLevel
public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicCorrection
/-!

# Hydrogen levels with the leading logarithmic self-energy correction

## i. Overview

Adding the leading logarithmic shift to the Dirac spectrum lifts the degeneracy between
S and P states of total angular momentum one half. At sufficiently weak coupling the
first excited S level still lies below the upper P level.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicEnergyLevel_one_lt_neg_one` : excited S levels lie
  above their P partners.
- `HydrogenAtom.eventually_leadingLogarithmicEnergyLevel_one_neg_one_lt_zero_neg_two` : the upper
  P level lies above the S level for sufficiently large speed of light.

## iii. Table of contents

- A. Lifting the Dirac degeneracy
- B. Ordering of the first excited levels

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equation (30), <https://arxiv.org/pdf/hep-ph/0002158#page=23>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. Lifting the Dirac degeneracy
-/

/-- The hydrogen energy including rest energy and the leading logarithmic radiative
correction for radial quantum number `nᵣ` and Dirac quantum number `κ`. -/
def leadingLogarithmicEnergyLevel (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  H.diracEnergyLevel c nᵣ κ + H.leadingLogarithmicCorrection c nᵣ κ

/-- Levels with nonzero orbital angular momentum retain their Dirac energies in the
leading logarithmic approximation. -/
lemma leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one (nᵣ : ℕ) {κ : ℤ}
    (hκ : κ ≠ -1) :
    H.leadingLogarithmicEnergyLevel c nᵣ κ = H.diracEnergyLevel c nᵣ κ := by
  rw [leadingLogarithmicEnergyLevel,
    leadingLogarithmicCorrection_eq_zero_of_ne_neg_one H c nᵣ hκ, add_zero]

/-- The splitting of an excited S level from its P partner of total angular momentum one half
is the leading logarithmic S correction in this approximation. -/
lemma leadingLogarithmicEnergyLevel_neg_one_sub_one (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c nᵣ (-1) - H.leadingLogarithmicEnergyLevel c nᵣ 1 =
      H.leadingLogarithmicCorrection c nᵣ (-1) := by
  rw [leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c nᵣ
      (by decide : (1 : ℤ) ≠ -1),
    leadingLogarithmicEnergyLevel, diracEnergyLevel_neg, add_sub_cancel_left]

/-- For weak attractive coupling the leading logarithmic correction puts each excited S
level above the P level with the same principal and total angular momentum quantum numbers. -/
lemma leadingLogarithmicEnergyLevel_one_lt_neg_one (nᵣ : ℕ) (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    H.leadingLogarithmicEnergyLevel c nᵣ 1 < H.leadingLogarithmicEnergyLevel c nᵣ (-1) := by
  rw [← sub_pos, leadingLogarithmicEnergyLevel_neg_one_sub_one]
  exact H.leadingLogarithmicCorrection_neg_one_pos c nᵣ hk hα

/-!
## B. Ordering of the first excited levels
-/

/-- In the leading logarithmic approximation the gap from the first excited S level to
its P partner of total angular momentum three halves is the Dirac fine-structure splitting
less the S correction. -/
lemma leadingLogarithmicEnergyLevel_zero_neg_two_sub_one_neg_one :
    H.leadingLogarithmicEnergyLevel c 0 (-2) - H.leadingLogarithmicEnergyLevel c 1 (-1) =
      H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1 -
        H.leadingLogarithmicCorrection c 1 (-1) := by
  rw [leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c 0
      (by decide : (-2 : ℤ) ≠ -1),
    leadingLogarithmicEnergyLevel, diracEnergyLevel_one_neg_one_eq_one_one, sub_add_eq_sub_sub]

/-- The leading logarithmic correction leaves the leading nonrelativistic coefficient
of the gap from the first excited S level to the upper P level unchanged. -/
lemma tendsto_leadingLogarithmicEnergyLevel_zero_neg_two_sub_div_fineStructureConstant_sq
    (hk : H.k ≠ 0) :
    Tendsto (fun c : SpeedOfLight =>
      (H.leadingLogarithmicEnergyLevel c 0 (-2) - H.leadingLogarithmicEnergyLevel c 1 (-1)) /
        H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (H.rydbergEnergy / 16)) := by
  simp only [leadingLogarithmicEnergyLevel_zero_neg_two_sub_one_neg_one, sub_div]
  simpa only [sub_zero, sub_div] using
    (H.tendsto_diracEnergyLevel_zero_neg_two_sub_one_one_div_fineStructureConstant_sq hk).sub
      (H.tendsto_leadingLogarithmicCorrection_div_fineStructureConstant_sq 1 (-1))

/-- At sufficiently large speed of light the leading logarithmic approximation places
the first excited S level below the upper P level for an attractive Coulomb potential. -/
lemma eventually_leadingLogarithmicEnergyLevel_one_neg_one_lt_zero_neg_two (hk : 0 < H.k) :
    ∀ᶠ c : SpeedOfLight in comap SpeedOfLight.val atTop,
      H.leadingLogarithmicEnergyLevel c 1 (-1) < H.leadingLogarithmicEnergyLevel c 0 (-2) := by
  have h :=
    H.tendsto_leadingLogarithmicEnergyLevel_zero_neg_two_sub_div_fineStructureConstant_sq
      hk.ne'
  have hr := div_pos (H.rydbergEnergy_pos hk.ne') (by norm_num : (0 : ℝ) < 16)
  filter_upwards [h.eventually (lt_mem_nhds hr)] with c hc
  exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos (H.fineStructureConstant_pos c hk) 2)).mp hc)

end
end HydrogenAtom
end QuantumMechanics
