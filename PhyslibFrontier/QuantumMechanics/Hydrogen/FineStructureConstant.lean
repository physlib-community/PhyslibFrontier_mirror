/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Hydrogen.Rydberg
/-!

# The fine-structure constant of the hydrogen atom

## i. Overview

The strength of the Coulomb attraction `-k / r` in the hydrogen atom is measured by the
dimensionless fine-structure constant `α = k / (ℏ c)`, with `c` the speed of light. For hydrogen
`k = e² / (4 π ε₀)` and `α ≈ 1 / 137`. For a hydrogen-like ion with nuclear charge `Z` the
coefficient `k` carries a factor of `Z`, and the quantity defined here is `Z α`.

Sommerfeld introduced the fine-structure constant in 1916, when he extended the Bohr model of the
atom. It is the ratio of the speed of the electron in the first Bohr orbit to the speed of light.
It sets the size of the fine structure, which is the relativistic correction to the Bohr levels,
and of the Lamb shift. This module defines it and writes the Rydberg energy
and the Bohr levels in terms of it and the rest energy `m c ^ 2`. It also shows that the
fine-structure constant vanishes in the non-relativistic limit, in which the speed of light tends
to infinity.

## ii. Key results

- `HydrogenAtom.fineStructureConstant` : the fine-structure constant `α = k / (ℏ c)`.
- `HydrogenAtom.rydbergEnergy_eq_mul_fineStructureConstant_sq` : the Rydberg energy is
    `Ry = m c ^ 2 α ^ 2 / 2`.
- `HydrogenAtom.energyLevel_eq_mul_fineStructureConstant_sq` : the Bohr levels are
    `energyLevel n = -(m c ^ 2 α ^ 2) / (2 levelIndex d n ^ 2)`. Here `levelIndex d n` is the
    principal quantum number of the level `n` of the atom in `d` spatial dimensions, which is
    `n + 1` for `d = 3`.
- `HydrogenAtom.tendsto_fineStructureConstant_nhds_zero` : the fine-structure constant tends to
    zero as the speed of light tends to infinity.

## iii. Table of contents

- A. The fine-structure constant
- B. The Rydberg energy and the Bohr levels
- C. The non-relativistic limit

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II (the
  expansion parameter `Z α`). <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S2>.
  [ref: eides_grotch_shelyuto_2001]
* A. Sommerfeld, Zur Quantentheorie der Spektrallinien, Ann. Phys. 356 (1916), 1–94, part II,
  section 3, equation (12a), p. 51. Volume 356 is volume 51 of the fourth series of the journal.
  The paper extends the Bohr model of the atom to relativistic orbits. Equation (12a) introduces
  the constant `α`. <https://archive.org/details/sim_annalen-der-physik_1916_51_17/page/51>.
  Section 12 of part II, equation (49), p. 91, calls it the characteristic constant of the fine
  structures. <https://archive.org/details/sim_annalen-der-physik_1916_51_17/page/91>.
  [ref: sommerfeld_1916]
* Wikipedia contributors, Fine-structure constant, sections History and Physical
  interpretations. Section History says that Sommerfeld introduced the constant in 1916.
  <https://en.wikipedia.org/wiki/Fine-structure_constant#History>.
  Section Physical interpretations gives the constant as the ratio of the speed of the electron
  in the first Bohr orbit to the speed of light.
  <https://en.wikipedia.org/wiki/Fine-structure_constant#Physical_interpretations>.
  [ref: wikipedia_fine_structure_constant]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Constants Filter Topology

variable {d : ℕ} (H : HydrogenAtom d) (c : SpeedOfLight)

/-!
## A. The fine-structure constant
-/

/-- Sommerfeld's fine-structure constant `α = k / (ℏ c)` of the atom, the dimensionless strength
of its Coulomb potential `-k / r`. Here `c` is the speed of light. -/
def fineStructureConstant : ℝ := H.k / ((ℏ : ℝ) * c)

/-- The defining formula of the fine-structure constant. -/
lemma fineStructureConstant_eq : H.fineStructureConstant c = H.k / ((ℏ : ℝ) * c) := rfl

/-- The fine-structure constant vanishes exactly when there is no Coulomb potential. -/
@[simp]
lemma fineStructureConstant_eq_zero_iff : H.fineStructureConstant c = 0 ↔ H.k = 0 := by
  simp [fineStructureConstant_eq]

/-- The fine-structure constant is nonzero when the strength `k` of the Coulomb potential
`-k / r` is nonzero. -/
lemma fineStructureConstant_ne_zero (hk : H.k ≠ 0) : H.fineStructureConstant c ≠ 0 :=
  (H.fineStructureConstant_eq_zero_iff c).not.mpr hk

/-- The fine-structure constant is positive for an attractive Coulomb potential. -/
lemma fineStructureConstant_pos (hk : 0 < H.k) : 0 < H.fineStructureConstant c :=
  div_pos hk (mul_pos ℏ_pos c.val_pos)

/-!
## B. The Rydberg energy and the Bohr levels

The non-relativistic binding energies of the atom are of the order `m c ^ 2 α ^ 2`, with
`m c ^ 2` the rest energy and `α` the fine-structure constant.
-/

/-- The Rydberg energy is `Ry = m c ^ 2 α ^ 2 / 2`, with `m c ^ 2` the rest energy and `α` the
fine-structure constant. -/
lemma rydbergEnergy_eq_mul_fineStructureConstant_sq :
    H.rydbergEnergy = H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 2 / 2 := by
  have hc := c.val_ne_zero
  rw [rydbergEnergy_eq, fineStructureConstant_eq]
  field

/-- The Bohr levels are `energyLevel n = -(m c ^ 2 α ^ 2) / (2 levelIndex d n ^ 2)`. Here
`m c ^ 2` is the rest energy and `α` is the fine-structure constant. `levelIndex d n` is the
principal quantum number of the level `n` of the atom in `d` spatial dimensions, which is `n + 1`
for `d = 3`. -/
lemma energyLevel_eq_mul_fineStructureConstant_sq (n : ℕ) :
    H.energyLevel n =
      -(H.m * (c : ℝ) ^ 2 * H.fineStructureConstant c ^ 2) / (2 * levelIndex d n ^ 2) := by
  rw [energyLevel_eq, H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
  ring

/-!
## C. The non-relativistic limit

In the non-relativistic limit the speed of light tends to infinity, while the mass, the strength
of the Coulomb potential and `ℏ` stay fixed. The fine-structure constant then tends to zero.
-/

/-- The fine-structure constant tends to zero as the speed of light tends to infinity. -/
lemma tendsto_fineStructureConstant_nhds_zero :
    Tendsto (fun c : SpeedOfLight => H.fineStructureConstant c)
      (comap SpeedOfLight.val atTop) (𝓝 0) :=
  (tendsto_comap.const_mul_atTop ℏ_pos).const_div_atTop H.k

/-- The fine-structure constant `α` satisfies `|α| < 1` once the speed of light is large
enough. -/
lemma eventually_abs_fineStructureConstant_lt_one :
    ∀ᶠ c : SpeedOfLight in comap SpeedOfLight.val atTop, |H.fineStructureConstant c| < 1 := by
  have h := H.tendsto_fineStructureConstant_nhds_zero.abs
  rw [abs_zero] at h
  exact h.eventually_lt_const one_pos

end
end HydrogenAtom
end QuantumMechanics
