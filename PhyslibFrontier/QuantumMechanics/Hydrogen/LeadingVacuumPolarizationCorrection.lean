/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.CoulombContactShift
public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicEnergyLevelOrdering
/-!

# Leading vacuum polarization correction in hydrogen

## i. Overview

For a fixed point proton we take the low-momentum one-loop correction to the Coulomb
potential as a contact interaction. Its coefficient is negative, unlike that of the
leading logarithmic electron self-energy. We evaluate its contribution to the Lamb
splitting using the nonrelativistic contact density.

We compare these two terms only. Their sum omits other terms of the same order as
vacuum polarization, notably the nonlogarithmic part of the self-energy. The numerical
bounds below do not estimate the error from those omissions.

## ii. Key results

- `HydrogenAtom.leadingVacuumPolarizationCorrection_neg_one` : the S level shift.
- `HydrogenAtom.leadingVacuumPolarizationCorrection_one_neg_one_sub_one_one` :
  the vacuum polarization contribution to the first excited doublet splitting.
- `HydrogenAtom.leadingLogarithmicEnergyLevel_add_leadingVacuumPolarizationCorrection_mem_Ioo` :
  ordering of the excited levels in this approximation.

## iii. Table of contents

- A. Contact interaction
- B. Comparison with electron self-energy
- C. Excited levels

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (30)–(32), <https://arxiv.org/pdf/hep-ph/0002158#page=23>.
  [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Constants Real Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. Contact interaction
-/

/-- The first-order energy shift from the leading vacuum polarization contact potential
for radial quantum number `nᵣ` and Dirac quantum number `κ`. The speed of light `c`
enters through the reduced Compton wavelength and the fine-structure constant. -/
def leadingVacuumPolarizationCorrection (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  -4 * H.k * H.fineStructureConstant c / 15 * ((ℏ : ℝ) / (H.m * c)) ^ 2 *
    H.contactDensity nᵣ κ

/-- The leading vacuum polarization interaction acts like a Coulomb contact term
with a negative effective mean square radius for attractive coupling. -/
lemma leadingVacuumPolarizationCorrection_eq_coulombContactShift (nᵣ : ℕ) (κ : ℤ) :
    H.leadingVacuumPolarizationCorrection c nᵣ κ =
      H.coulombContactShift (-2 * H.fineStructureConstant c / (5 * π) *
        ((ℏ : ℝ) / (H.m * c)) ^ 2) nᵣ κ := by
  rw [leadingVacuumPolarizationCorrection, coulombContactShift_eq]
  have hp := pi_pos
  field_simp
  ring

/-- Leading vacuum polarization leaves states of nonzero orbital angular momentum
unchanged in the contact approximation. -/
lemma leadingVacuumPolarizationCorrection_eq_zero_of_ne_neg_one (nᵣ : ℕ) {κ : ℤ}
    (hκ : κ ≠ -1) : H.leadingVacuumPolarizationCorrection c nᵣ κ = 0 := by
  rw [leadingVacuumPolarizationCorrection_eq_coulombContactShift,
    H.coulombContactShift_eq_zero_of_ne_neg_one _ _ hκ]

/-- In Rydberg units the leading vacuum polarization shift of an S state scales as
the cube of the fine-structure constant. -/
lemma leadingVacuumPolarizationCorrection_neg_one_eq_rydbergEnergy_mul (hk : 0 < H.k)
    (nᵣ : ℕ) :
    H.leadingVacuumPolarizationCorrection c nᵣ (-1) =
      -8 * H.rydbergEnergy * H.fineStructureConstant c ^ 3 / (15 * π * (nᵣ + 1 : ℝ) ^ 3) := by
  have ha := H.fineStructureConstant_pos c hk
  have hm := H.m_pos
  have hc := c.val_pos
  have hh := ℏ_pos
  rw [leadingVacuumPolarizationCorrection_eq_coulombContactShift,
    coulombContactShift_neg_one_eq_mul_rydbergEnergy, H.bohrRadius_eq_div_fineStructureConstant c]
  field_simp
  ring

/-- In rest energy units the leading vacuum polarization shift of an S state scales as
the fifth power of the fine-structure constant. -/
lemma leadingVacuumPolarizationCorrection_neg_one (hk : 0 < H.k) (nᵣ : ℕ) :
    H.leadingVacuumPolarizationCorrection c nᵣ (-1) =
      -4 * H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 5 / (15 * π * (nᵣ + 1 : ℝ) ^ 3) := by
  rw [H.leadingVacuumPolarizationCorrection_neg_one_eq_rydbergEnergy_mul c hk,
    H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
  ring

/-- Leading vacuum polarization lowers precisely the S levels for attractive coupling. -/
lemma leadingVacuumPolarizationCorrection_neg_iff (hk : 0 < H.k) (nᵣ : ℕ) (κ : ℤ) :
    H.leadingVacuumPolarizationCorrection c nᵣ κ < 0 ↔ κ = -1 := by
  by_cases hκ : κ = -1
  · rw [hκ, H.leadingVacuumPolarizationCorrection_neg_one c hk]
    refine iff_of_true ?_ rfl
    have ha := H.fineStructureConstant_pos c hk
    have hm := H.m_pos
    have hc := c.val_pos
    simp only [neg_mul, neg_div, neg_lt_zero]
    positivity
  simp [H.leadingVacuumPolarizationCorrection_eq_zero_of_ne_neg_one c nᵣ hκ, hκ]

/-- The leading vacuum polarization contribution cancels in the specific difference
between the ground state shift and the cubically weighted S level shift. -/
lemma leadingVacuumPolarizationCorrection_zero_neg_one_sub_cube_mul_eq_zero (hk : 0 < H.k)
    (nᵣ : ℕ) :
    H.leadingVacuumPolarizationCorrection c 0 (-1) -
      (nᵣ + 1 : ℝ) ^ 3 * H.leadingVacuumPolarizationCorrection c nᵣ (-1) = 0 := by
  rw [H.leadingVacuumPolarizationCorrection_neg_one c hk,
    H.leadingVacuumPolarizationCorrection_neg_one c hk, Nat.cast_zero, zero_add, one_pow, mul_one]
  field_simp
  ring

/-!
## B. Comparison with electron self-energy
-/

/-- The ratio of leading vacuum polarization to leading logarithmic self-energy for
S states is independent of the principal quantum number. -/
lemma leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection
    (hk : 0 < H.k) (hα : H.fineStructureConstant c < 1) (nᵣ : ℕ) :
    H.leadingVacuumPolarizationCorrection c nᵣ (-1) /
        H.leadingLogarithmicCorrection c nᵣ (-1) =
      -1 / (10 * log (H.fineStructureConstant c)⁻¹) := by
  have ha := H.fineStructureConstant_pos c hk
  have hm := H.m_pos
  have hc := c.val_pos
  have hl := log_pos ((one_lt_inv₀ ha).mpr hα)
  rw [H.leadingVacuumPolarizationCorrection_neg_one c hk, leadingLogarithmicCorrection_neg_one,
    one_div, ← inv_pow, log_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- In the nonrelativistic limit vacuum polarization in the contact approximation
becomes negligible relative to the leading logarithmic S level shift. -/
lemma tendsto_leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection
    (hk : 0 < H.k) (nᵣ : ℕ) :
    Tendsto (fun c : SpeedOfLight => H.leadingVacuumPolarizationCorrection c nᵣ (-1) /
      H.leadingLogarithmicCorrection c nᵣ (-1)) (comap SpeedOfLight.val atTop) (𝓝 0) := by
  have ha := H.tendsto_fineStructureConstant_nhds_zero
  have hp := (tendsto_nhdsWithin_iff (s := Set.Ioi (0 : ℝ))).mpr ⟨ha, Eventually.of_forall
    (fun c => H.fineStructureConstant_pos c hk)⟩
  have hl := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hp)
  refine ((hl.const_mul_atTop (by norm_num : (0 : ℝ) < 10)).const_div_atTop (-1)).congr' ?_
  filter_upwards [ha.eventually_lt_const one_pos] with c hc
  exact (H.leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection
    c hk hc nᵣ).symm

/-- Near the hydrogen coupling leading vacuum polarization cancels between 2 and
2.1 percent of the leading logarithmic S level shift. -/
lemma leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection_mem_Ioo
    (hk : 0 < H.k) (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) (nᵣ : ℕ) :
    H.leadingVacuumPolarizationCorrection c nᵣ (-1) /
      H.leadingLogarithmicCorrection c nᵣ (-1) ∈ Set.Ioo (-0.021) (-0.02) := by
  rw [H.leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection c hk
    (by linarith) nᵣ]
  obtain ⟨hl, hu⟩ := H.log_inv_fineStructureConstant_mem_Ioo c hlo hhi
  have hp : 0 < 10 * log (H.fineStructureConstant c)⁻¹ := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

/-!
## C. Excited levels
-/

/-- Leading vacuum polarization contributes negatively to the Lamb splitting of
the first excited doublet in hydrogen. -/
lemma leadingVacuumPolarizationCorrection_one_neg_one_sub_one_one (hk : 0 < H.k) :
    H.leadingVacuumPolarizationCorrection c 1 (-1) -
        H.leadingVacuumPolarizationCorrection c 1 1 =
      -H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 5 / (30 * π) := by
  rw [H.leadingVacuumPolarizationCorrection_eq_zero_of_ne_neg_one c _ (by decide : (1 : ℤ) ≠ -1),
    sub_zero, H.leadingVacuumPolarizationCorrection_neg_one c hk, Nat.cast_one]
  ring

/-- Near the hydrogen coupling every excited S level stays between its P partners
when leading vacuum polarization is added to the leading logarithmic self-energy. -/
lemma leadingLogarithmicEnergyLevel_add_leadingVacuumPolarizationCorrection_mem_Ioo
    (hk : 0 < H.k) (hlo : 1 / 138 ≤ H.fineStructureConstant c)
    (hhi : H.fineStructureConstant c ≤ 1 / 137) (nᵣ : ℕ) :
    H.leadingLogarithmicEnergyLevel c (nᵣ + 1) (-1) +
        H.leadingVacuumPolarizationCorrection c (nᵣ + 1) (-1) ∈ Set.Ioo
      (H.leadingLogarithmicEnergyLevel c (nᵣ + 1) 1 +
        H.leadingVacuumPolarizationCorrection c (nᵣ + 1) 1)
      (H.leadingLogarithmicEnergyLevel c nᵣ (-2) +
        H.leadingVacuumPolarizationCorrection c nᵣ (-2)) := by
  rw [H.leadingVacuumPolarizationCorrection_eq_zero_of_ne_neg_one c _ (by decide : (1 : ℤ) ≠ -1),
    H.leadingVacuumPolarizationCorrection_eq_zero_of_ne_neg_one c _ (by decide : (-2 : ℤ) ≠ -1),
    add_zero, add_zero]
  constructor
  · have hp := H.leadingLogarithmicCorrection_neg_one_pos c (nᵣ + 1) hk (by linarith)
    have hl :=
      (H.leadingVacuumPolarizationCorrection_neg_one_div_leadingLogarithmicCorrection_mem_Ioo
        c hk hlo hhi (nᵣ + 1)).1
    rw [lt_div_iff₀ hp] at hl
    linarith [H.leadingLogarithmicEnergyLevel_neg_one_sub_one c (nᵣ + 1)]
  · exact (add_lt_of_neg_right _ ((H.leadingVacuumPolarizationCorrection_neg_iff c hk _ _).2
      rfl)).trans (H.leadingLogarithmicEnergyLevel_neg_one_mem_Ioo c hk hlo hhi nᵣ).2

end
end HydrogenAtom
end QuantumMechanics
