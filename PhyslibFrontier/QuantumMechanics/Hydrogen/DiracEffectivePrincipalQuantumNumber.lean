/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Hydrogen.FineStructureConstant
/-!

# The effective principal quantum number of the Dirac levels of hydrogen

## i. Overview

In Dirac's relativistic theory the bound states of the three-dimensional hydrogen atom are
labelled by the radial quantum number `nᵣ` and the Dirac quantum number `κ`, a nonzero integer.
The total angular momentum is `j = |κ| - 1 / 2`. The orbital angular momentum is `ℓ = κ` for
`0 < κ` and `ℓ = -κ - 1` for `κ < 0`. The principal quantum number is `n = nᵣ + |κ|`, and
`nᵣ = 0` occurs only for `κ < 0`. For example `1S_{1/2}` is `(nᵣ, κ) = (0, -1)`, `2S_{1/2}` is
`(1, -1)`, `2P_{1/2}` is `(1, 1)` and `2P_{3/2}` is `(0, -2)`.

The energy of such a state depends on the quantum numbers only through the effective principal
quantum number `N = nᵣ + √(κ ^ 2 - α ^ 2)`, with `α` the fine-structure constant. For `α = 0` it
is the principal quantum number, and relativity lowers it slightly. This module defines it and
proves the properties that the Dirac levels of the module `DiracEnergyLevel` need.

## ii. Key results

- `HydrogenAtom.diracEffectivePrincipalQuantumNumber` : the effective principal quantum number
    `N = nᵣ + √(κ ^ 2 - α ^ 2)`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_neg` : it is the same for `κ` and `-κ`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_zero_sq` : without radial excitation its
    square is `κ ^ 2 - α ^ 2`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_lt_of_natAbs_lt` : at a fixed principal
    quantum number it increases with `|κ|`.

## iii. Table of contents

- A. The effective principal quantum number
- B. States without radial excitation
- C. Fixed principal quantum number

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II,
  equation (5). <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S2>.
  [ref: eides_grotch_shelyuto_2001]
* Wikipedia, Hydrogen-like atom, section "Solution to Dirac equation", subsection "Quantum
  numbers" (the quantum number `κ`).
  <https://en.wikipedia.org/wiki/Hydrogen-like_atom#Solution_to_Dirac_equation>.
  [ref: wikipedia_hydrogen_like_atom]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. The effective principal quantum number
-/

/-- The effective principal quantum number `N = nᵣ + √(κ ^ 2 - α ^ 2)` of the Dirac level with
radial quantum number `nᵣ` and Dirac quantum number `κ`. Here `α` is the fine-structure
constant. -/
def diracEffectivePrincipalQuantumNumber (nᵣ : ℕ) (κ : ℤ) : ℝ :=
  nᵣ + √((κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2)

/-- The defining formula of the effective principal quantum number. -/
lemma diracEffectivePrincipalQuantumNumber_eq (nᵣ : ℕ) (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ =
      nᵣ + √((κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2) := rfl

/-- The effective principal quantum number does not depend on the sign of the Dirac quantum
number `κ`. -/
@[simp]
lemma diracEffectivePrincipalQuantumNumber_neg (nᵣ : ℕ) (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c nᵣ (-κ) =
      H.diracEffectivePrincipalQuantumNumber c nᵣ κ := by
  simp [diracEffectivePrincipalQuantumNumber_eq]

/-- Each radial excitation raises the effective principal quantum number by one. -/
lemma diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero
    (nᵣ : ℕ) (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ =
      nᵣ + H.diracEffectivePrincipalQuantumNumber c 0 κ := by
  simp [diracEffectivePrincipalQuantumNumber_eq]

/-- The effective principal quantum number is non-negative. -/
lemma diracEffectivePrincipalQuantumNumber_nonneg (nᵣ : ℕ) (κ : ℤ) :
    0 ≤ H.diracEffectivePrincipalQuantumNumber c nᵣ κ := by
  rw [diracEffectivePrincipalQuantumNumber_eq]
  positivity

/-!
## B. States without radial excitation

For `nᵣ = 0` the effective principal quantum number is `√(κ ^ 2 - α ^ 2)`. It is real and
positive for every `κ ≠ 0` when the fine-structure constant `α` satisfies `|α| < 1`.
-/

/-- Without radial excitation the effective principal quantum number squares to
`κ ^ 2 - α ^ 2`. This holds when the fine-structure constant `α` satisfies `|α| < 1` and the
Dirac quantum number `κ` is nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_zero_sq (hα : |H.fineStructureConstant c| < 1)
    {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ ^ 2 =
      (κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2 := by
  have hκ' : (1 : ℝ) ≤ (κ : ℝ) ^ 2 :=
    (one_le_sq_iff_one_le_abs _).mpr (by exact_mod_cast Int.one_le_abs hκ)
  have hα' := (sq_lt_one_iff_abs_lt_one _).mpr hα
  rw [diracEffectivePrincipalQuantumNumber_eq, Nat.cast_zero, zero_add,
    Real.sq_sqrt (by linarith)]

/-- The effective principal quantum number is positive when the fine-structure constant `α`
satisfies `|α| < 1` and the Dirac quantum number `κ` is nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_pos (hα : |H.fineStructureConstant c| < 1) (nᵣ : ℕ)
    {κ : ℤ} (hκ : κ ≠ 0) : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ := by
  have hκ' : (1 : ℝ) ≤ (κ : ℝ) ^ 2 :=
    (one_le_sq_iff_one_le_abs _).mpr (by exact_mod_cast Int.one_le_abs hκ)
  have hα' := (sq_lt_one_iff_abs_lt_one _).mpr hα
  have := Real.sqrt_pos.mpr (by linarith : 0 < (κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2)
  rw [diracEffectivePrincipalQuantumNumber_eq]
  positivity

/-- Without radial excitation the effective principal quantum number is below `|κ|`. This holds
when the strength `k` of the Coulomb potential and the Dirac quantum number `κ` are nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_zero_lt_abs (hk : H.k ≠ 0) {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ < |(κ : ℝ)| := by
  have hα := pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)
  rw [diracEffectivePrincipalQuantumNumber_eq, Nat.cast_zero, zero_add,
    Real.sqrt_lt' (abs_pos.mpr (by exact_mod_cast hκ)), sq_abs]
  linarith

/-- Without radial excitation the effective principal quantum number is at most `|κ|`, with `κ`
the Dirac quantum number. -/
lemma diracEffectivePrincipalQuantumNumber_zero_le_abs (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ ≤ |(κ : ℝ)| := by
  rw [diracEffectivePrincipalQuantumNumber_eq, Nat.cast_zero, zero_add, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))

/-!
## C. Fixed principal quantum number
-/

/-- The effective principal quantum number `N` of the state with radial quantum number `nᵣ` and
Dirac quantum number `κ` satisfies `N ^ 2 + α ^ 2 ≤ (nᵣ + |κ|) ^ 2`, with `nᵣ + |κ|` the principal
quantum number. This holds when the fine-structure constant `α` satisfies `|α| < 1` and `κ` is
nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_sq_add_fineStructureConstant_sq_le_add_abs_sq
    (hα : |H.fineStructureConstant c| < 1) (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2 ≤
      (nᵣ + |(κ : ℝ)|) ^ 2 := by
  have h := H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ
  rw [← sq_abs (κ : ℝ)] at h
  rw [H.diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero c nᵣ]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) nᵣ)
    (sub_nonneg.mpr (H.diracEffectivePrincipalQuantumNumber_zero_le_abs c κ))]

/-- Take two states with radial quantum numbers `nᵣ`, `nᵣ'` and Dirac quantum numbers `κ`,
`κ'`, and the same principal quantum number `nᵣ + κ.natAbs = nᵣ' + κ'.natAbs`. The state with
the smaller `κ.natAbs` has the smaller effective principal quantum number. This holds when the
strength `k` of the Coulomb potential is nonzero and the fine-structure constant `α` satisfies
`|α| < 1`. -/
lemma diracEffectivePrincipalQuantumNumber_lt_of_natAbs_lt (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs) (h : κ.natAbs < κ'.natAbs) :
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ <
      H.diracEffectivePrincipalQuantumNumber c nᵣ' κ' := by
  have hκ' : κ' ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hn' : (nᵣ : ℝ) + |(κ : ℝ)| = nᵣ' + |(κ' : ℝ)| := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ) hn
  have h' : |(κ : ℝ)| < |(κ' : ℝ)| := by
    simpa [Nat.cast_natAbs] using (Nat.cast_lt (α := ℝ)).mpr h
  have hpos : 0 < |(κ : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ)
  have h₁ := H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ
  have h₂ := H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ'
  have hlt₁ := H.diracEffectivePrincipalQuantumNumber_zero_lt_abs c hk hκ
  have hlt₂ := H.diracEffectivePrincipalQuantumNumber_zero_lt_abs c hk hκ'
  rw [← sq_abs (κ : ℝ)] at h₁
  rw [← sq_abs (κ' : ℝ)] at h₂
  rw [H.diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero c nᵣ,
    H.diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero c nᵣ']
  by_contra hcon
  nlinarith [mul_pos (sub_pos.mpr h') (add_pos hpos (hpos.trans h')),
    H.diracEffectivePrincipalQuantumNumber_nonneg c 0 κ,
    H.diracEffectivePrincipalQuantumNumber_nonneg c 0 κ']

end
end HydrogenAtom
end QuantumMechanics
