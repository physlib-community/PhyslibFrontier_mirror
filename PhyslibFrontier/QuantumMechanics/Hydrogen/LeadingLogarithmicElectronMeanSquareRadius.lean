/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.BohrRadius
/-!

# Radiative smearing of the electron charge

## i. Overview

The leading logarithmic estimate of the electron charge radius uses the atomic binding
scale as the infrared cutoff. It is not the spatial extent of the bound state.
We take the radiative estimate as input and restore units using the reduced Compton
wavelength. The model assumes weak attractive coupling and a fixed point nucleus.

## ii. Key results

- `HydrogenAtom.leadingLogarithmicElectronMeanSquareRadius_eq_mul_bohrRadius_sq` : comparison
  with the atomic length scale.

## iii. Table of contents

- A. The radiative length scale

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section V,
  equations (28)–(30), <https://arxiv.org/pdf/hep-ph/0002158#page=22> and
  <https://arxiv.org/pdf/hep-ph/0002158#page=23>. [ref: eides_grotch_shelyuto_2001]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Constants Real

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. The radiative length scale
-/

/-- The effective mean square charge radius of the electron in hydrogen at leading
logarithmic accuracy, for speed of light `c`. -/
def leadingLogarithmicElectronMeanSquareRadius : ℝ :=
  2 * H.fineStructureConstant c / π * ((ℏ : ℝ) / (H.m * c)) ^ 2 *
    log (1 / H.fineStructureConstant c ^ 2)

/-- The leading logarithmic electron mean square charge radius scales with the square
of the reduced Compton wavelength at fixed fine-structure constant. -/
lemma leadingLogarithmicElectronMeanSquareRadius_eq :
    H.leadingLogarithmicElectronMeanSquareRadius c =
      2 * H.fineStructureConstant c / π * ((ℏ : ℝ) / (H.m * c)) ^ 2 *
        log (1 / H.fineStructureConstant c ^ 2) := rfl

/-- The leading logarithmic mean square charge radius of the electron is positive for
weak attractive coupling. -/
lemma leadingLogarithmicElectronMeanSquareRadius_pos (hk : 0 < H.k)
    (hα : H.fineStructureConstant c < 1) :
    0 < H.leadingLogarithmicElectronMeanSquareRadius c := by
  rw [leadingLogarithmicElectronMeanSquareRadius_eq]
  have ha := H.fineStructureConstant_pos c hk
  have hl := log_pos ((one_lt_div (pow_pos ha 2)).2
    (pow_lt_one₀ ha.le hα (by decide : 2 ≠ 0)))
  exact mul_pos (mul_pos (div_pos (mul_pos two_pos ha) pi_pos)
    (pow_pos (div_pos ℏ_pos (mul_pos H.m_pos c.val_pos)) 2)) hl

/-- In units of the squared Bohr radius the leading logarithmic electron mean square
radius depends only on the fine-structure constant. -/
lemma leadingLogarithmicElectronMeanSquareRadius_eq_mul_bohrRadius_sq (hk : H.k ≠ 0) :
    H.leadingLogarithmicElectronMeanSquareRadius c =
      2 * H.fineStructureConstant c ^ 3 / π * log (1 / H.fineStructureConstant c ^ 2) *
        H.bohrRadius ^ 2 := by
  have ha := H.fineStructureConstant_ne_zero c hk
  rw [leadingLogarithmicElectronMeanSquareRadius_eq,
    H.bohrRadius_eq_div_fineStructureConstant c]
  field_simp

end
end HydrogenAtom
end QuantumMechanics
