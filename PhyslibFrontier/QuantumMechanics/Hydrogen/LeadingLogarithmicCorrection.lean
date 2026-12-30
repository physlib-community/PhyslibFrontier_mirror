/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.FineStructureConstant
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!

# Leading logarithmic radiative correction in hydrogen

## i. Overview

We take the leading logarithmic self-energy estimate as input, not as a derivation from QED.
The estimate treats the nucleus as a fixed point charge. We specialize to hydrogen so that
`fineStructureConstant` gives both the Coulomb coupling and the radiative coupling.
The contact interaction samples the nonrelativistic probability density at the nucleus.
Only S states contribute at this accuracy. Their principal quantum number is one more than
the radial quantum number. In particular, the first excited S state gets one eighth of the
ground state correction.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicCorrection_neg_one_pos` : the S levels move up.
- `HydrogenAtom.leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div` : inverse cube scaling.
- `HydrogenAtom.tendsto_leadingLogarithmicCorrection_div_fineStructureConstant_sq` : the correction
  vanishes faster than the fine structure in the nonrelativistic limit.

## iii. Table of contents

- A. State dependence
- B. Comparison with the fine-structure scale

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (28)–(30), <https://arxiv.org/pdf/hep-ph/0002158#page=22> and
  <https://arxiv.org/pdf/hep-ph/0002158#page=23>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. State dependence
-/

/-- The leading logarithmic self-energy correction in hydrogen for radial quantum number
`nᵣ` and Dirac quantum number `κ`. The factor of the speed of light squared converts the
mass in the natural-unit formula to rest energy. The estimate applies to weak attractive
coupling and physical states, with `κ ≠ 0` and `nᵣ > 0` for positive `κ`. -/
def leadingLogarithmicCorrection (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  if κ = -1 then
    4 * H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 5 *
      log (1 / H.fineStructureConstant c ^ 2) / (3 * π * (nᵣ + 1 : ℝ) ^ 3)
  else 0

lemma leadingLogarithmicCorrection_neg_one (nᵣ : ℕ) :
    H.leadingLogarithmicCorrection c nᵣ (-1) =
      4 * H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 5 *
        log (1 / H.fineStructureConstant c ^ 2) / (3 * π * (nᵣ + 1 : ℝ) ^ 3) :=
  ite_eq_left rfl

/-- States with nonzero orbital angular momentum have no leading logarithmic shift. -/
lemma leadingLogarithmicCorrection_eq_zero_of_ne_neg_one (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ -1) :
    H.leadingLogarithmicCorrection c nᵣ κ = 0 :=
  ite_eq_right hκ

/-- The leading logarithmic correction raises the S levels for weak attractive coupling. -/
lemma leadingLogarithmicCorrection_neg_one_pos (nᵣ : ℕ) (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    0 < H.leadingLogarithmicCorrection c nᵣ (-1) := by
  have ha := H.fineStructureConstant_pos c hk
  have hl := log_pos ((one_lt_div (pow_pos ha 2)).2
    (pow_lt_one₀ ha.le hα (by decide : 2 ≠ 0)))
  have hm := H.m_pos
  have hc := c.val_pos
  rw [leadingLogarithmicCorrection_neg_one]
  positivity

/-- The leading logarithmic S shift scales inversely with the cube of the principal
quantum number. -/
lemma leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div (nᵣ : ℕ) :
    H.leadingLogarithmicCorrection c nᵣ (-1) =
      H.leadingLogarithmicCorrection c 0 (-1) / (nᵣ + 1 : ℝ) ^ 3 := by
  rw [leadingLogarithmicCorrection_neg_one, leadingLogarithmicCorrection_neg_one]
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one, div_div]

/-- At weak attractive coupling the leading logarithmic S shift decreases strictly with
radial excitation. -/
lemma leadingLogarithmicCorrection_neg_one_strictAnti (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    StrictAnti (fun nᵣ => H.leadingLogarithmicCorrection c nᵣ (-1)) := by
  intro i j hij
  dsimp only
  rw [H.leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div c j,
    H.leadingLogarithmicCorrection_neg_one_eq_zero_neg_one_div c i]
  exact div_lt_div_of_pos_left (H.leadingLogarithmicCorrection_neg_one_pos c 0 hk hα)
    (by positivity) (by gcongr)

/-!
## B. Comparison with the fine-structure scale
-/

/-- In Rydberg units the leading logarithmic S correction is proportional to the cube
of the fine-structure constant times the logarithm of its inverse square. -/
lemma leadingLogarithmicCorrection_neg_one_eq_rydbergEnergy_mul (nᵣ : ℕ) :
    H.leadingLogarithmicCorrection c nᵣ (-1) =
      8 * H.rydbergEnergy * H.fineStructureConstant c ^ 3 *
        log (1 / H.fineStructureConstant c ^ 2) / (3 * π * (nᵣ + 1 : ℝ) ^ 3) := by
  rw [leadingLogarithmicCorrection_neg_one, H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
  ring

lemma leadingLogarithmicCorrection_neg_one_div_fineStructureConstant_sq (nᵣ : ℕ) :
    H.leadingLogarithmicCorrection c nᵣ (-1) / H.fineStructureConstant c ^ 2 =
      -16 * H.rydbergEnergy * (H.fineStructureConstant c * log (H.fineStructureConstant c)) /
        (3 * π * (nᵣ + 1 : ℝ) ^ 3) := by
  rw [leadingLogarithmicCorrection_neg_one_eq_rydbergEnergy_mul, one_div, log_inv, log_pow]
  by_cases ha : H.fineStructureConstant c = 0
  · simp [ha]
  push_cast
  field_simp
  ring

/-- In the nonrelativistic limit the leading logarithmic shift divided by the square
of the fine-structure constant tends to zero. -/
lemma tendsto_leadingLogarithmicCorrection_div_fineStructureConstant_sq (nᵣ : ℕ) (κ : ℤ) :
    Tendsto (fun c : SpeedOfLight =>
      H.leadingLogarithmicCorrection c nᵣ κ / H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 0) := by
  by_cases hκ : κ = -1
  · subst κ
    have h := (continuous_mul_log.tendsto 0).comp H.tendsto_fineStructureConstant_nhds_zero
    simpa only [Function.comp_def, zero_mul, mul_zero, zero_div,
      leadingLogarithmicCorrection_neg_one_div_fineStructureConstant_sq] using
      (h.const_mul (-16 * H.rydbergEnergy)).div_const (3 * π * (nᵣ + 1 : ℝ) ^ 3)
  simp [leadingLogarithmicCorrection_eq_zero_of_ne_neg_one H _ _ hκ]
  exact tendsto_const_nhds

end
end HydrogenAtom
end QuantumMechanics
