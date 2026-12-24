/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.DiracEffectivePrincipalQuantumNumber
/-!

# The Dirac energy levels of the hydrogen atom

## i. Overview

In Dirac's relativistic theory the bound state of the three-dimensional hydrogen atom with radial
quantum number `nᵣ` and Dirac quantum number `κ` has the energy
`E = m c ^ 2 / √(1 + (α / N) ^ 2)`. Here `m c ^ 2` is the rest energy and `α` is the
fine-structure constant. `N` is the effective principal quantum number. The module
`DiracEffectivePrincipalQuantumNumber` defines it and explains the quantum numbers.

This module defines these Dirac levels and derives their basic properties by algebra. Levels
with the same principal quantum number are split according to `|κ|`, which is the fine structure.
They do not depend on the sign of `κ`, so that `2S_{1/2}` and `2P_{1/2}` have the same energy.
The Lamb shift is the small splitting of these two levels found in experiment. Dirac's theory
does not give it, and quantum electrodynamics explains it.

The statement that these values are the eigenvalues of the Dirac Hamiltonian with a Coulomb
potential is not proved here. Nothing in this module depends on that Hamiltonian.

## ii. Key results

- `HydrogenAtom.diracEnergyLevel` : the Dirac levels `E = m c ^ 2 / √(1 + (α / N) ^ 2)`.
- `HydrogenAtom.diracEnergyLevel_zero` : without radial excitation,
    `E = m c ^ 2 √(1 - α ^ 2 / κ ^ 2)`.
- `HydrogenAtom.diracEnergyLevel_neg` : the levels of `κ` and `-κ` are degenerate.
- `HydrogenAtom.diracEnergyLevel_one_neg_one_eq_one_one` : `2S_{1/2}` and `2P_{1/2}` are
    degenerate, which is the degeneracy that the Lamb shift lifts.
- `HydrogenAtom.diracEnergyLevel_lt_of_natAbs_lt` : at a fixed principal quantum number the
    energy increases with `|κ|`, which is the fine structure.

## iii. Table of contents

- A. The Dirac levels
- B. Bound states
- C. Degeneracy and fine structure

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II,
  equations (4) and (5) (the Dirac levels, their degeneracy and the Lamb shift).
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S2>. [ref: eides_grotch_shelyuto_2001]
* Wikipedia, Hydrogen-like atom, section "Solution to Dirac equation", subsection "Energy".
  <https://en.wikipedia.org/wiki/Hydrogen-like_atom#Energy>. [ref: wikipedia_hydrogen_like_atom]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. The Dirac levels
-/

/-- The Dirac level `E = m c ^ 2 / √(1 + (α / N) ^ 2)` of the state with radial quantum number
`nᵣ` and Dirac quantum number `κ`. Here `α` is the fine-structure constant and `N` is the
effective principal quantum number.

It includes the rest energy `m c ^ 2`. These are the bound-state energies of the Dirac equation
with a Coulomb potential, which is not proved here. The physical states have `κ ≠ 0`, and
`0 < nᵣ` when `0 < κ`. -/
def diracEnergyLevel (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  H.m * (c : ℝ) ^ 2 /
    √(1 + (H.fineStructureConstant c / H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2)

/-- The defining formula of the Dirac levels. -/
lemma diracEnergyLevel_eq (nᵣ : ℕ) (κ : ℤ) :
    H.diracEnergyLevel c nᵣ κ = H.m * (c : ℝ) ^ 2 /
      √(1 + (H.fineStructureConstant c / H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) := rfl

/-- For a positive effective principal quantum number `N`, the Dirac level is
`E = m c ^ 2 √(N ^ 2 / (N ^ 2 + α ^ 2))`. Here `m c ^ 2` is the rest energy and `α` is the
fine-structure constant. -/
lemma diracEnergyLevel_eq_mul_sqrt {nᵣ : ℕ} {κ : ℤ}
    (hN : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ) :
    H.diracEnergyLevel c nᵣ κ = H.m * (c : ℝ) ^ 2 *
      √(H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 /
        (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2)) := by
  have h : 1 + (H.fineStructureConstant c / H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2 =
      (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 /
        (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2))⁻¹ := by
    field_simp
  rw [diracEnergyLevel_eq, h, Real.sqrt_inv, div_inv_eq_mul]

/-- Without radial excitation the Dirac level is `E = m c ^ 2 √(1 - α ^ 2 / κ ^ 2)`, with
`m c ^ 2` the rest energy. This holds when the fine-structure constant `α` satisfies `|α| < 1`
and the Dirac quantum number `κ` is nonzero. -/
lemma diracEnergyLevel_zero (hα : |H.fineStructureConstant c| < 1) {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEnergyLevel c 0 κ =
      H.m * (c : ℝ) ^ 2 * √(1 - H.fineStructureConstant c ^ 2 / (κ : ℝ) ^ 2) := by
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  rw [H.diracEnergyLevel_eq_mul_sqrt c (H.diracEffectivePrincipalQuantumNumber_pos c hα 0 hκ),
    H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ]
  congr 2
  field_simp
  ring

/-!
## B. Bound states

The Dirac levels lie between zero and the rest energy `m c ^ 2`, so that the states are bound.
-/

/-- The Dirac levels are positive. -/
lemma diracEnergyLevel_pos (nᵣ : ℕ) (κ : ℤ) : 0 < H.diracEnergyLevel c nᵣ κ := by
  have := H.m_pos
  have := c.val_pos
  rw [diracEnergyLevel_eq]
  positivity

/-- A Dirac level with a smaller effective principal quantum number has a lower energy when the
strength `k` of the Coulomb potential is nonzero. -/
lemma diracEnergyLevel_lt_of_diracEffectivePrincipalQuantumNumber_lt (hk : H.k ≠ 0)
    {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hN : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ)
    (h : H.diracEffectivePrincipalQuantumNumber c nᵣ κ <
      H.diracEffectivePrincipalQuantumNumber c nᵣ' κ') :
    H.diracEnergyLevel c nᵣ κ < H.diracEnergyLevel c nᵣ' κ' := by
  have hm := H.m_pos
  have hc := c.val_pos
  have hα := pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)
  rw [diracEnergyLevel_eq, diracEnergyLevel_eq]
  refine div_lt_div_of_pos_left (by positivity) (by positivity) (Real.sqrt_lt_sqrt
    (by positivity) ?_)
  rw [div_pow, div_pow, add_lt_add_iff_left]
  exact div_lt_div_of_pos_left hα (pow_pos hN 2) (pow_lt_pow_left₀ h hN.le two_ne_zero)

/-- The Dirac levels lie below the rest energy `m c ^ 2`. This holds when the strength `k` of the
Coulomb potential and the Dirac quantum number `κ` are nonzero and the fine-structure constant
`α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_lt_mul_sq (hk : H.k ≠ 0) (hα : |H.fineStructureConstant c| < 1)
    (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ 0) : H.diracEnergyLevel c nᵣ κ < H.m * (c : ℝ) ^ 2 := by
  have hm := H.m_pos
  have hc := c.val_pos
  have hsq := pow_two_pos_of_ne_zero (div_ne_zero (H.fineStructureConstant_ne_zero c hk)
    (H.diracEffectivePrincipalQuantumNumber_pos c hα nᵣ hκ).ne')
  rw [diracEnergyLevel_eq]
  exact div_lt_self (by positivity) (Real.lt_sqrt_of_sq_lt (by linarith))

/-- For a fixed nonzero Dirac quantum number `κ` the Dirac levels increase strictly with the
radial quantum number. This holds when the strength `k` of the Coulomb potential is nonzero and
the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_strictMono (hk : H.k ≠ 0) (hα : |H.fineStructureConstant c| < 1)
    {κ : ℤ} (hκ : κ ≠ 0) : StrictMono (fun nᵣ => H.diracEnergyLevel c nᵣ κ) := by
  intro n₁ n₂ hn
  refine H.diracEnergyLevel_lt_of_diracEffectivePrincipalQuantumNumber_lt c hk
    (H.diracEffectivePrincipalQuantumNumber_pos c hα n₁ hκ) ?_
  rw [diracEffectivePrincipalQuantumNumber_eq, diracEffectivePrincipalQuantumNumber_eq,
    add_lt_add_iff_right]
  exact_mod_cast hn

/-!
## C. Degeneracy and fine structure

The Dirac levels depend on `κ` only through `|κ| = j + 1 / 2`, with `j` the total angular
momentum. Two states with the same principal quantum number and the same `j`, but opposite signs
of `κ`, therefore have the same energy. The first such pair is `2S_{1/2}` and `2P_{1/2}`, and the
Lamb shift is the splitting of this pair found in experiment. States with the same principal
quantum number and different `|κ|` are split, which is the fine structure.
-/

/-- The Dirac levels of the states with Dirac quantum numbers `κ` and `-κ` and the same radial
quantum number are degenerate. -/
@[simp]
lemma diracEnergyLevel_neg (nᵣ : ℕ) (κ : ℤ) :
    H.diracEnergyLevel c nᵣ (-κ) = H.diracEnergyLevel c nᵣ κ := by
  rw [diracEnergyLevel_eq, diracEnergyLevel_eq, diracEffectivePrincipalQuantumNumber_neg]

/-- The states `2S_{1/2}` and `2P_{1/2}` have the same Dirac energy, which is the degeneracy
that the Lamb shift lifts. -/
lemma diracEnergyLevel_one_neg_one_eq_one_one :
    H.diracEnergyLevel c 1 (-1) = H.diracEnergyLevel c 1 1 :=
  H.diracEnergyLevel_neg c 1 1

/-- Take two states with radial quantum numbers `nᵣ`, `nᵣ'` and Dirac quantum numbers `κ`,
`κ'`, and the same principal quantum number `nᵣ + κ.natAbs = nᵣ' + κ'.natAbs`. The state with
the smaller `κ.natAbs` has the lower Dirac energy. This holds when the strength `k` of the
Coulomb potential is nonzero and the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_lt_of_natAbs_lt (hk : H.k ≠ 0) (hα : |H.fineStructureConstant c| < 1)
    {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hκ : κ ≠ 0) (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs)
    (h : κ.natAbs < κ'.natAbs) :
    H.diracEnergyLevel c nᵣ κ < H.diracEnergyLevel c nᵣ' κ' :=
  H.diracEnergyLevel_lt_of_diracEffectivePrincipalQuantumNumber_lt c hk
    (H.diracEffectivePrincipalQuantumNumber_pos c hα nᵣ hκ)
    (H.diracEffectivePrincipalQuantumNumber_lt_of_natAbs_lt c hk hα hκ hn h)

end
end HydrogenAtom
end QuantumMechanics
