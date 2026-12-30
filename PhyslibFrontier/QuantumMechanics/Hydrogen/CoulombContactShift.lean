/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.ContactDensity
public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicElectronMeanSquareRadius
public import PhyslibFrontier.QuantumMechanics.Hydrogen.LeadingLogarithmicLambShift
/-!

# Coulomb contact shift in hydrogen

## i. Overview

At first order the isotropic smearing of the Coulomb potential contributes one sixth
of the mean square radius times the expectation of the Laplacian of the potential.
We use the resulting contact formula as input. Substituting the leading logarithmic
estimate of the electron charge radius gives the leading self-energy correction for
a fixed point nucleus. This does not derive the contact interaction from QED.

## ii. Key results

- `HydrogenAtom.coulombContactShift_eq_leadingLogarithmicCorrection` : evaluation for all states.
- `HydrogenAtom.coulombContactShift_one_neg_one_sub_one_one_eq_leadingLogarithmicLambShift` :
  the Lamb splitting.

## iii. Table of contents

- A. Response to charge smearing
- B. Electron self-energy

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (28)–(30), <https://arxiv.org/pdf/hep-ph/0002158#page=22> and
  <https://arxiv.org/pdf/hep-ph/0002158#page=23>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real

variable (H : HydrogenAtom 3)

/-!
## A. Response to charge smearing
-/

/-- The first-order Coulomb contact shift for mean square charge radius `rSq`, radial
quantum number `nᵣ` and Dirac quantum number `κ`. The shift uses the nonrelativistic
electron probability density at the nucleus. The radius describes the charge distribution
that smears the Coulomb potential. -/
def coulombContactShift (rSq : ℝ) (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  2 * π * H.k / 3 * rSq * H.contactDensity nᵣ κ

/-- The Coulomb contact shift is proportional to the electron probability density
at the nucleus. -/
lemma coulombContactShift_eq (rSq : ℝ) (nᵣ : ℕ) (κ : ℤ) :
    H.coulombContactShift rSq nᵣ κ = 2 * π * H.k / 3 * rSq * H.contactDensity nᵣ κ := rfl

/-- The Coulomb contact shift vanishes for states of nonzero orbital angular momentum. -/
lemma coulombContactShift_eq_zero_of_ne_neg_one (rSq : ℝ) (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ -1) :
    H.coulombContactShift rSq nᵣ κ = 0 := by
  rw [coulombContactShift_eq, contactDensity_eq_zero_of_ne_neg_one H _ hκ, mul_zero]

/-- For attractive coupling the contact shift is positive exactly for S states when the
charge distribution smearing the Coulomb potential has positive mean square radius. -/
lemma coulombContactShift_pos_iff (hk : 0 < H.k) {rSq : ℝ} (hr : 0 < rSq)
    (nᵣ : ℕ) (κ : ℤ) : 0 < H.coulombContactShift rSq nᵣ κ ↔ κ = -1 := by
  rw [coulombContactShift_eq, ← H.contactDensity_pos_iff hk nᵣ κ,
    mul_pos_iff_of_pos_left (by positivity)]

/-- The S state contact shift in Rydberg units scales with the mean square charge radius
in units of the squared Bohr radius. -/
lemma coulombContactShift_neg_one_eq_mul_rydbergEnergy (rSq : ℝ) (nᵣ : ℕ) :
    H.coulombContactShift rSq nᵣ (-1) =
      4 * H.rydbergEnergy * rSq / (3 * (nᵣ + 1 : ℝ) ^ 3 * H.bohrRadius ^ 2) := by
  have h : H.k / H.bohrRadius = 2 * H.rydbergEnergy := by
    simpa [neg_div] using congrArg Neg.neg H.neg_div_bohrRadius_eq_neg_two_mul_rydbergEnergy
  rw [coulombContactShift_eq, contactDensity_neg_one, show 4 * H.rydbergEnergy =
    2 * (H.k / H.bohrRadius) by rw [h]; ring]
  have hp := pi_pos
  field_simp

/-!
## B. Electron self-energy
-/

variable (c : SpeedOfLight)

/-- The radiative smearing of the electron charge reproduces the leading logarithmic
self-energy correction in the contact approximation. -/
lemma coulombContactShift_eq_leadingLogarithmicCorrection (hk : 0 < H.k) (nᵣ : ℕ) (κ : ℤ) :
    H.coulombContactShift (H.leadingLogarithmicElectronMeanSquareRadius c) nᵣ κ =
      H.leadingLogarithmicCorrection c nᵣ κ := by
  by_cases hκ : κ = -1
  · have ha := H.bohrRadius_pos hk
    rw [hκ, coulombContactShift_neg_one_eq_mul_rydbergEnergy,
      H.leadingLogarithmicElectronMeanSquareRadius_eq_mul_bohrRadius_sq c hk.ne',
      H.rydbergEnergy_eq_mul_fineStructureConstant_sq c, leadingLogarithmicCorrection_neg_one]
    field_simp
  rw [coulombContactShift_eq_zero_of_ne_neg_one H _ _ hκ,
    leadingLogarithmicCorrection_eq_zero_of_ne_neg_one H _ _ hκ]

/-- The difference of the radiative contact shifts of the first excited S and lower P
levels gives the leading logarithmic Lamb shift. -/
lemma coulombContactShift_one_neg_one_sub_one_one_eq_leadingLogarithmicLambShift (hk : 0 < H.k) :
    H.coulombContactShift (H.leadingLogarithmicElectronMeanSquareRadius c) 1 (-1) -
      H.coulombContactShift (H.leadingLogarithmicElectronMeanSquareRadius c) 1 1 =
        H.leadingLogarithmicLambShift c := by
  rw [H.coulombContactShift_eq_zero_of_ne_neg_one _ _ (by decide : (1 : ℤ) ≠ -1), sub_zero,
    H.coulombContactShift_eq_leadingLogarithmicCorrection c hk,
    leadingLogarithmicLambShift_eq_leadingLogarithmicCorrection]

end
end HydrogenAtom
end QuantumMechanics
