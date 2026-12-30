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
- C. Uniform bounds across excited shells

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

/-!
## C. Uniform bounds across excited shells

The Dirac P splitting has an inverse cube lower bound with the same dependence on
principal quantum number as the leading logarithmic S correction. Thus one comparison
at the scale of the ground state correction suffices for every excited shell.
-/

/-- A bound on the leading logarithmic ground state correction gives a uniform bound
on the S shift as a fraction of the Dirac P splitting in every excited shell. -/
lemma leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub
    (hk : 0 < H.k) (hα : H.fineStructureConstant c < 1) {ε : ℝ} (hε : 0 < ε)
    (h : H.leadingLogarithmicCorrection c 0 (-1) <
      ε * (H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 2)) (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) -
        H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1 <
      ε * (H.diracEnergyLevel c nᵣ (-2) - H.diracEnergyLevel c (nᵣ + 1) 1) := by
  have ha : |H.fineStructureConstant c| < 1 := by
    rwa [abs_of_pos (H.fineStructureConstant_pos c hk)]
  rw [leadingLogarithmicEnergyLevel_neg_one_sub_one,
    leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div, Nat.cast_add, Nat.cast_one]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (H.rydbergEnergy_mul_sq_div_le_diracEnergyLevel_sub_of_neg_two c hk.ne' ha nᵣ) hε.le)
  refine (div_lt_div_of_pos_right h (by positivity : 0 < (nᵣ + 1 + 1 : ℝ) ^ 3)).trans_eq ?_
  rw [← div_div]
  ring

/-- In the nonrelativistic limit the leading logarithmic S shift becomes smaller than
any positive fraction of the Dirac P splitting simultaneously in all excited shells. -/
lemma eventually_forall_leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub
    (hk : 0 < H.k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : SpeedOfLight in comap SpeedOfLight.val atTop, ∀ nᵣ : ℕ,
      H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) -
          H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1 <
        ε * (H.diracEnergyLevel c nᵣ (-2) - H.diracEnergyLevel c (nᵣ + 1) 1) := by
  have hp := mul_pos hε (half_pos (H.rydbergEnergy_pos hk.ne'))
  have hl := H.tendsto_leadingLogarithmicCorrection_div_fineStructureConstant_sq 0 (-1)
  filter_upwards [H.eventually_abs_fineStructureConstant_lt_one,
    hl.eventually_lt_const hp] with c ha hc
  apply H.leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub c hk
    ((le_abs_self _).trans_lt ha) hε
  exact ((div_lt_iff₀ (pow_pos (H.fineStructureConstant_pos c hk) 2)).mp hc).trans_eq (by ring)

/-- If the leading logarithmic ground state correction is below half the Rydberg energy
 times the squared fine-structure constant, every excited S level lies between its P partners
 in the leading logarithmic approximation. -/
lemma leadingLogarithmicEnergyLevel_neg_one_mem_Ioo_of_leadingLogarithmicCorrection_lt
    (hk : 0 < H.k) (hα : H.fineStructureConstant c < 1)
    (h : H.leadingLogarithmicCorrection c 0 (-1) <
      H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 2) (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) ∈ Set.Ioo
      (H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1)
      (H.leadingLogarithmicEnergyLevel c nᵣ (-2)) := by
  have hg := H.leadingLogarithmicEnergyLevel_neg_one_sub_one_lt_mul_diracEnergyLevel_sub
    c hk hα one_pos (by rwa [one_mul]) nᵣ
  refine ⟨H.leadingLogarithmicEnergyLevel_one_lt_neg_one c _ hk hα, ?_⟩
  rw [leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c nᵣ (by decide)]
  rw [one_mul, leadingLogarithmicEnergyLevel_eq_diracEnergyLevel_of_ne_neg_one H c (nᵣ + 1)
    (by decide : (1 : ℤ) ≠ -1), sub_lt_sub_iff_right] at hg
  exact hg

end
end HydrogenAtom
end QuantumMechanics
