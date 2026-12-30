/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.FineStructureConstant
/-!

# The Bohr radius of hydrogen

## i. Overview

The Bohr radius sets the length scale for the nonrelativistic density at the nucleus.
We use the mass in the Coulomb Hamiltonian. For a fixed nucleus this is the electron mass.

## ii. Key results

- `HydrogenAtom.bohrRadius_eq_div_fineStructureConstant` : the atomic length scale.

## iii. Table of contents

- A. Length and energy scales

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
## A. Length and energy scales
-/

/-- The Bohr radius for the attractive potential `-k / r` with coupling `k` and
distance `r` from the nucleus. -/
def bohrRadius : ℝ := (ℏ : ℝ) ^ 2 / (H.m * H.k)

lemma bohrRadius_eq : H.bohrRadius = (ℏ : ℝ) ^ 2 / (H.m * H.k) := rfl

/-- The Bohr radius is positive for attractive coupling. -/
lemma bohrRadius_pos (hk : 0 < H.k) : 0 < H.bohrRadius :=
  div_pos (pow_pos ℏ_pos 2) (mul_pos H.m_pos hk)

/-- The Bohr radius is the reduced Compton wavelength divided by the fine-structure constant. -/
lemma bohrRadius_eq_div_fineStructureConstant :
    H.bohrRadius = (ℏ : ℝ) / (H.m * c) / H.fineStructureConstant c := by
  have hc := c.val_pos
  rw [bohrRadius_eq, fineStructureConstant_eq, div_div_eq_mul_div]
  ring_nf
  field_simp

/-- The Coulomb potential energy at the Bohr radius is minus twice the Rydberg energy. -/
lemma neg_div_bohrRadius_eq_neg_two_mul_rydbergEnergy :
    -H.k / H.bohrRadius = -2 * H.rydbergEnergy := by
  rw [bohrRadius_eq, rydbergEnergy_eq, div_div_eq_mul_div]
  ring

end
end HydrogenAtom
end QuantumMechanics
