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

Measured from the rest energy, the Dirac levels lie slightly below the non-relativistic Bohr
levels. The module bounds the energy `E - m c ^ 2` from both sides by the Bohr formula.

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
- `HydrogenAtom.diracEnergyLevel_sub_mul_sq_lt_energyLevel` : the energy `E - m c ^ 2` measured
    from the rest energy lies below the Bohr level with the same principal quantum number.
- `HydrogenAtom.neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq` : the energy measured from
    the rest energy satisfies `-Ry / N ^ 2 ≤ E - m c ^ 2`, with `Ry` the Rydberg energy.

## iii. Table of contents

- A. The Dirac levels
- B. Bound states
- C. Degeneracy and fine structure
- D. Comparison with the Bohr levels

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II,
  equations (4) and (5) (the Dirac levels, their degeneracy, their expansion about the Bohr
  levels and the Lamb shift).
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

/-- Without a Coulomb potential every Dirac level is the rest energy `m c ^ 2`. -/
lemma diracEnergyLevel_eq_mul_sq_of_k_eq_zero (hk : H.k = 0) (nᵣ : ℕ) (κ : ℤ) :
    H.diracEnergyLevel c nᵣ κ = H.m * (c : ℝ) ^ 2 := by
  simp [diracEnergyLevel_eq, (H.fineStructureConstant_eq_zero_iff c).mpr hk]

/-!
## B. Bound states

The Dirac levels lie between zero and the rest energy `m c ^ 2`, so that the states are bound.
-/

/-- The Dirac levels are at most the rest energy `m c ^ 2`. -/
lemma diracEnergyLevel_le_mul_sq (nᵣ : ℕ) (κ : ℤ) :
    H.diracEnergyLevel c nᵣ κ ≤ H.m * (c : ℝ) ^ 2 := by
  have hm := H.m_pos
  rw [diracEnergyLevel_eq]
  exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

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

/-!
## D. Comparison with the Bohr levels

Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`. Measured
from the rest energy it is `E - m c ^ 2`, which is the quantity to compare with the
non-relativistic Bohr level `-Ry / (nᵣ + |κ|) ^ 2`. Here `Ry` is the Rydberg energy and
`nᵣ + |κ|` is the principal quantum number. Relativity lowers every level. The energy
`E - m c ^ 2` lies between the Bohr formula at the effective principal quantum number `N` and the
Bohr level itself, `-Ry / N ^ 2 ≤ E - m c ^ 2 ≤ -Ry / (nᵣ + |κ|) ^ 2`.
-/

/-- The Dirac level with radial quantum number `nᵣ` and Dirac quantum number `κ` is at most
`m c ^ 2 √(1 - α ^ 2 / (nᵣ + |κ|) ^ 2)`. Here `m c ^ 2` is the rest energy and `nᵣ + |κ|` is the
principal quantum number. This holds when the fine-structure constant `α` satisfies `|α| < 1`
and `κ` is nonzero. -/
lemma diracEnergyLevel_le_mul_sqrt (hα : |H.fineStructureConstant c| < 1) (nᵣ : ℕ) {κ : ℤ}
    (hκ : κ ≠ 0) :
    H.diracEnergyLevel c nᵣ κ ≤ H.m * (c : ℝ) ^ 2 *
      √(1 - H.fineStructureConstant c ^ 2 / (nᵣ + |(κ : ℝ)|) ^ 2) := by
  have hm := H.m_pos
  have hN := H.diracEffectivePrincipalQuantumNumber_pos c hα nᵣ hκ
  have hsplit : H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 /
      (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2) =
      1 - H.fineStructureConstant c ^ 2 /
        (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2) := by
    field_simp
    ring
  rw [H.diracEnergyLevel_eq_mul_sqrt c hN, hsplit]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (H.diracEffectivePrincipalQuantumNumber_sq_add_fineStructureConstant_sq_le_add_abs_sq
        c hα nᵣ hκ)) 1)) (by positivity)

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`, and
the Bohr level of index `n` with the same principal quantum number `nᵣ + κ.natAbs = n + 1`. The
energy `E - m c ^ 2` measured from the rest energy `m c ^ 2` lies strictly below this Bohr level.
This holds when the strength `k` of the Coulomb potential and `κ` are nonzero and the
fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_sub_mul_sq_lt_energyLevel (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) {nᵣ n : ℕ} {κ : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = n + 1) :
    H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 < H.energyLevel n := by
  have hmc : 0 < H.m * (c : ℝ) ^ 2 := mul_pos H.m_pos (pow_pos c.val_pos 2)
  have hindex : levelIndex 3 n = n + 1 := by
    rw [levelIndex_eq]
    norm_num
  have hn' : (nᵣ : ℝ) + |(κ : ℝ)| = levelIndex 3 n := by
    rw [hindex]
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ) hn
  have hL : (1 : ℝ) ≤ levelIndex 3 n ^ 2 := by
    rw [hindex]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle := H.diracEnergyLevel_le_mul_sqrt c hα nᵣ hκ
  rw [hn'] at hle
  have hα' := (sq_lt_one_iff_abs_lt_one _).mpr hα
  have hu : 0 < H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 :=
    div_pos (pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)) (by linarith)
  have hu' : H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 ≤ H.fineStructureConstant c ^ 2 :=
    div_le_self (sq_nonneg _) hL
  have hsqrt : √(1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2) <
      1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  calc H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2
    _ ≤ H.m * (c : ℝ) ^ 2 * √(1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2) -
        H.m * (c : ℝ) ^ 2 := by linarith
    _ < H.m * (c : ℝ) ^ 2 * (1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 / 2) -
        H.m * (c : ℝ) ^ 2 := by gcongr
    _ = H.energyLevel n := by
      rw [H.energyLevel_eq_mul_fineStructureConstant_sq c]
      ring

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`, and
the Bohr level of index `n` with the same principal quantum number `nᵣ + κ.natAbs = n + 1`. The
energy `E - m c ^ 2` measured from the rest energy `m c ^ 2` is at most this Bohr level. This
holds when `κ` is nonzero and the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_sub_mul_sq_le_energyLevel (hα : |H.fineStructureConstant c| < 1)
    {nᵣ n : ℕ} {κ : ℤ} (hκ : κ ≠ 0) (hn : nᵣ + κ.natAbs = n + 1) :
    H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 ≤ H.energyLevel n := by
  by_cases hk : H.k = 0
  · rw [H.diracEnergyLevel_eq_mul_sq_of_k_eq_zero c hk, H.energyLevel_eq_zero hk, sub_self]
  · exact (H.diracEnergyLevel_sub_mul_sq_lt_energyLevel c hk hα hκ hn).le

/-- A Dirac level `E`, measured from the rest energy `m c ^ 2`, satisfies
`-Ry / N ^ 2 ≤ E - m c ^ 2`. Here `Ry` is the Rydberg energy and `N` is the effective principal
quantum number of the level. -/
lemma neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq (nᵣ : ℕ) (κ : ℤ) :
    -H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 ≤
      H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 := by
  have hmc : 0 < H.m * (c : ℝ) ^ 2 := mul_pos H.m_pos (pow_pos c.val_pos 2)
  have hRy : -H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 =
      -(H.m * (c : ℝ) ^ 2 / 2) *
        (H.fineStructureConstant c / H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2 := by
    rw [H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
    ring
  rw [hRy, diracEnergyLevel_eq, le_sub_iff_add_le]
  generalize H.fineStructureConstant c / H.diracEffectivePrincipalQuantumNumber c nᵣ κ = x
  have hpos : 0 < √(1 + x ^ 2) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (mul_nonneg hmc.le (sq_nonneg (√(1 + x ^ 2) - 1)))
    (add_pos hpos two_pos).le, congrArg (fun t => H.m * (c : ℝ) ^ 2 * √(1 + x ^ 2) * t) hsq]

end
end HydrogenAtom
end QuantumMechanics
