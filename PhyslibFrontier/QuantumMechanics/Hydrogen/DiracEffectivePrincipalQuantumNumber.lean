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
quantum number `N = nᵣ + √(κ ^ 2 - α ^ 2)`, with `α` the fine-structure constant. This is how the
quantum numbers enter the exact solution of the Dirac equation with a Coulomb potential, which
Darwin and Gordon found in 1928. For `α = 0` the effective principal quantum number is the
principal quantum number, and relativity lowers it slightly. This module defines it and proves
the properties that the Dirac levels of the module `DiracEnergyLevel` need. One of them is the
non-relativistic limit, in which the speed of light tends to infinity and `N` tends to the
principal quantum number.

## ii. Key results

- `HydrogenAtom.diracEffectivePrincipalQuantumNumber` : the effective principal quantum number
    `N = nᵣ + √(κ ^ 2 - α ^ 2)`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_neg` : it is the same for `κ` and `-κ`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_zero_sq` : without radial excitation its
    square is `κ ^ 2 - α ^ 2`.
- `HydrogenAtom.diracEffectivePrincipalQuantumNumber_lt_of_natAbs_lt` : at a fixed principal
    quantum number it increases with `|κ|`.
- `HydrogenAtom.add_abs_sub_diracEffectivePrincipalQuantumNumber` : it lies below the principal
    quantum number `nᵣ + |κ|` by `α ^ 2 / (|κ| + N₀)`, with `N₀` its value for the same `κ` and
    `nᵣ = 0`.
- `HydrogenAtom.tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs` : it tends to the
    principal quantum number `nᵣ + |κ|` as the speed of light tends to infinity.

## iii. Table of contents

- A. The effective principal quantum number
- B. States without radial excitation
- C. Fixed principal quantum number
- D. The non-relativistic limit

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II,
  equation (5). <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S2>.
  [ref: eides_grotch_shelyuto_2001]
* Wikipedia, Hydrogen-like atom, section "Solution to Dirac equation", subsection "Quantum
  numbers" (the quantum number `κ`). The opening of the section says that Gordon and Darwin
  solved the Dirac equation for hydrogen-like atoms independently.
  <https://en.wikipedia.org/wiki/Hydrogen-like_atom#Solution_to_Dirac_equation>.
  [ref: wikipedia_hydrogen_like_atom]
* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  section 2, equations (4) and (9). The section introduces the Dirac equation, the relativistic
  wave equation of the electron whose bound states are labelled here. Equation (4), on p. 613, is
  its first form for no field, and equation (9), on p. 615, gives it with explicit matrices. In
  the publisher's PDF, p. 613 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=4> and p. 615 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>.
  [ref: dirac_1928]
* W. Gordon, Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons, Z. Phys. 48 (1928), 11–14. The whole note is the exact solution of the Dirac
  equation with a Coulomb potential. https://doi.org/10.1007/BF01351570 [ref: gordon_1928]
* C. G. Darwin, The wave equations of the electron, Proc. R. Soc. Lond. A 118 (1928), 654–680,
  sections 7 and 8, pp. 667–672. Section 7 reduces the Dirac equation in a central field to
  radial equations. Section 8 solves the radial equations exactly for hydrogen. The energy
  levels follow on p. 672 from the condition that the series solution ends. This is the second
  exact solution, beside Gordon's. In the publisher's PDF, p. 667 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0076#page=14> and p. 672 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0076#page=19>.
  [ref: darwin_1928]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real Filter Topology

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

/-- Without radial excitation the effective principal quantum number is `√(κ ^ 2 - α ^ 2)`, with
`κ` the Dirac quantum number and `α` the fine-structure constant. -/
lemma diracEffectivePrincipalQuantumNumber_zero (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ =
      √((κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2) := by
  rw [diracEffectivePrincipalQuantumNumber_eq, Nat.cast_zero, zero_add]

/-- The effective principal quantum number is positive when the fine-structure constant `α`
satisfies `|α| < 1` and the Dirac quantum number `κ` is nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_pos (hα : |H.fineStructureConstant c| < 1) (nᵣ : ℕ)
    {κ : ℤ} (hκ : κ ≠ 0) : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ := by
  have hκ' : (1 : ℝ) ≤ (κ : ℝ) ^ 2 :=
    (one_le_sq_iff_one_le_abs _).mpr (by exact_mod_cast Int.one_le_abs hκ)
  have hα' := (sq_lt_one_iff_abs_lt_one _).mpr hα
  rw [diracEffectivePrincipalQuantumNumber_eq]
  exact add_pos_of_nonneg_of_pos nᵣ.cast_nonneg (Real.sqrt_pos.mpr (by linarith))

/-- Without radial excitation the effective principal quantum number squares to
`κ ^ 2 - α ^ 2`. This holds when the fine-structure constant `α` satisfies `|α| < 1` and the
Dirac quantum number `κ` is nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_zero_sq (hα : |H.fineStructureConstant c| < 1)
    {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ ^ 2 =
      (κ : ℝ) ^ 2 - H.fineStructureConstant c ^ 2 := by
  have h := H.diracEffectivePrincipalQuantumNumber_pos c hα 0 hκ
  rw [diracEffectivePrincipalQuantumNumber_zero] at h ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp h).le

/-- Without radial excitation the effective principal quantum number is below `|κ|`. This holds
when the strength `k` of the Coulomb potential and the Dirac quantum number `κ` are nonzero. -/
lemma diracEffectivePrincipalQuantumNumber_zero_lt_abs (hk : H.k ≠ 0) {κ : ℤ} (hκ : κ ≠ 0) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ < |(κ : ℝ)| := by
  have hα := pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)
  rw [diracEffectivePrincipalQuantumNumber_zero,
    Real.sqrt_lt' (abs_pos.mpr (by exact_mod_cast hκ)), sq_abs]
  linarith

/-- Without radial excitation the effective principal quantum number is at most `|κ|`, with `κ`
the Dirac quantum number. -/
lemma diracEffectivePrincipalQuantumNumber_zero_le_abs (κ : ℤ) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ ≤ |(κ : ℝ)| := by
  rw [diracEffectivePrincipalQuantumNumber_zero, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))

/-- Without radial excitation the effective principal quantum number does not decrease when the
magnitude `κ.natAbs` of the Dirac quantum number `κ` increases. -/
lemma diracEffectivePrincipalQuantumNumber_zero_le_of_natAbs_le {κ κ' : ℤ}
    (h : κ.natAbs ≤ κ'.natAbs) :
    H.diracEffectivePrincipalQuantumNumber c 0 κ ≤
      H.diracEffectivePrincipalQuantumNumber c 0 κ' := by
  rw [diracEffectivePrincipalQuantumNumber_zero, diracEffectivePrincipalQuantumNumber_zero]
  exact Real.sqrt_le_sqrt (sub_le_sub_right (sq_le_sq.mpr
    (by simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr h)) _)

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
  rw [H.diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero c nᵣ]
  linear_combination H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ - sq_abs (κ : ℝ) +
    2 * mul_le_mul_of_nonneg_left (H.diracEffectivePrincipalQuantumNumber_zero_le_abs c κ)
      nᵣ.cast_nonneg

/-- The effective principal quantum number `N` of the state with radial quantum number `nᵣ` and
Dirac quantum number `κ` lies below the principal quantum number `nᵣ + |κ|` by
`α ^ 2 / (|κ| + N₀)`. Here `N₀` is the effective principal quantum number of the state with the
same `κ` and no radial excitation. This holds when the fine-structure constant `α` satisfies
`|α| < 1` and `κ` is nonzero. -/
lemma add_abs_sub_diracEffectivePrincipalQuantumNumber (hα : |H.fineStructureConstant c| < 1)
    (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ 0) :
    nᵣ + |(κ : ℝ)| - H.diracEffectivePrincipalQuantumNumber c nᵣ κ =
      H.fineStructureConstant c ^ 2 /
        (|(κ : ℝ)| + H.diracEffectivePrincipalQuantumNumber c 0 κ) := by
  have hpos : 0 < |(κ : ℝ)| + H.diracEffectivePrincipalQuantumNumber c 0 κ :=
    add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast hκ))
      (H.diracEffectivePrincipalQuantumNumber_nonneg c 0 κ)
  rw [H.diracEffectivePrincipalQuantumNumber_eq_add_diracEffectivePrincipalQuantumNumber_zero c nᵣ,
    eq_div_iff hpos.ne']
  linear_combination sq_abs (κ : ℝ) - H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ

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
  have hlt := div_lt_div_of_pos_left
    (pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk))
    (add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast hκ))
      (H.diracEffectivePrincipalQuantumNumber_nonneg c 0 κ))
    (add_lt_add_of_lt_of_le h' (H.diracEffectivePrincipalQuantumNumber_zero_le_of_natAbs_le c h.le))
  linarith [H.add_abs_sub_diracEffectivePrincipalQuantumNumber c hα nᵣ hκ,
    H.add_abs_sub_diracEffectivePrincipalQuantumNumber c hα nᵣ' hκ']

/-- At fixed principal quantum number the separation of effective principal quantum
numbers is at least its leading weak-coupling value. -/
lemma fineStructureConstant_sq_mul_le_diracEffectivePrincipalQuantumNumber_sub
    (hα : |H.fineStructureConstant c| < 1) {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs) (h : κ.natAbs < κ'.natAbs) :
    H.fineStructureConstant c ^ 2 / 2 * (1 / |(κ : ℝ)| - 1 / |(κ' : ℝ)|) ≤
      H.diracEffectivePrincipalQuantumNumber c nᵣ' κ' -
        H.diracEffectivePrincipalQuantumNumber c nᵣ κ := by
  have hκ' : κ' ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hn' : (nᵣ : ℝ) + |(κ : ℝ)| = nᵣ' + |(κ' : ℝ)| := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ) hn
  let i := |(κ : ℝ)|
  let j := |(κ' : ℝ)|
  let a := H.diracEffectivePrincipalQuantumNumber c 0 κ
  let b := H.diracEffectivePrincipalQuantumNumber c 0 κ'
  have hi : 0 < i := abs_pos.mpr (by exact_mod_cast hκ)
  have hij : i < j := by
    simpa [i, j, Nat.cast_natAbs] using (Nat.cast_lt (α := ℝ)).mpr h
  have hj := hi.trans hij
  have ha : 0 < a := H.diracEffectivePrincipalQuantumNumber_pos c hα 0 hκ
  have hb : 0 < b := H.diracEffectivePrincipalQuantumNumber_pos c hα 0 hκ'
  have hai : a ≤ i := H.diracEffectivePrincipalQuantumNumber_zero_le_abs c κ
  have hbj : b ≤ j := H.diracEffectivePrincipalQuantumNumber_zero_le_abs c κ'
  have hd : j - i ≤ b - a := by
    apply le_of_mul_le_mul_right _ (add_pos hb ha)
    calc
      _ ≤ (j - i) * (j + i) := by gcongr
      _ = (b - a) * (b + a) := by
        dsimp [i, j, a, b]
        rw [mul_comm, mul_comm (_ - _) _, ← sq_sub_sq, ← sq_sub_sq, sq_abs, sq_abs,
          H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ,
          H.diracEffectivePrincipalQuantumNumber_zero_sq c hα hκ']
        ring
  calc
    _ = H.fineStructureConstant c ^ 2 * (2 * (j - i)) / ((i + i) * (j + j)) := by
      dsimp [i, j] at *
      field_simp
      ring
    _ ≤ H.fineStructureConstant c ^ 2 * (j + b - (i + a)) / ((i + a) * (j + b)) := by
      have : 0 ≤ j - i := sub_nonneg.mpr hij.le
      have : 0 ≤ j + b - (i + a) := by linarith
      gcongr
      linarith
    _ = H.fineStructureConstant c ^ 2 / (i + a) - H.fineStructureConstant c ^ 2 / (j + b) := by
      field_simp
    _ = _ := by
      dsimp [i, j, a, b]
      rw [← H.add_abs_sub_diracEffectivePrincipalQuantumNumber c hα nᵣ hκ,
        ← H.add_abs_sub_diracEffectivePrincipalQuantumNumber c hα nᵣ' hκ']
      linarith

/-!
## D. The non-relativistic limit

As the speed of light tends to infinity the fine-structure constant `α` tends to zero, and the
effective principal quantum number becomes the principal quantum number. The difference between
the two is of the order `α ^ 2`.
-/

/-- As the speed of light tends to infinity, the effective principal quantum number of the state
with radial quantum number `nᵣ` and Dirac quantum number `κ` tends to the principal quantum
number `nᵣ + |κ|`. -/
lemma tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs (nᵣ : ℕ) (κ : ℤ) :
    Tendsto (fun c : SpeedOfLight => H.diracEffectivePrincipalQuantumNumber c nᵣ κ)
      (comap SpeedOfLight.val atTop) (𝓝 (nᵣ + |(κ : ℝ)|)) := by
  have h := ((H.tendsto_fineStructureConstant_nhds_zero.pow 2).const_sub ((κ : ℝ) ^ 2)).sqrt
  rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq_eq_abs] at h
  exact h.const_add _

/-- Take the effective principal quantum number `N` of the state with radial quantum number `nᵣ`
and nonzero Dirac quantum number `κ`. As the speed of light tends to infinity,
`(nᵣ + |κ| - N) / α ^ 2` tends to `1 / (2 |κ|)`. Here `nᵣ + |κ|` is the principal quantum number
and `α` the fine-structure constant. This holds when the strength `k` of the Coulomb potential is
nonzero. -/
lemma tendsto_add_abs_sub_diracEffectivePrincipalQuantumNumber_div_fineStructureConstant_sq
    (hk : H.k ≠ 0) (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ 0) :
    Tendsto (fun c : SpeedOfLight =>
        (nᵣ + |(κ : ℝ)| - H.diracEffectivePrincipalQuantumNumber c nᵣ κ) /
          H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (1 / (2 * |(κ : ℝ)|))) := by
  have hκ' : 0 < |(κ : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ)
  have h := (H.tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs 0 κ).const_add |(κ : ℝ)|
  rw [Nat.cast_zero, zero_add, ← two_mul] at h
  rw [one_div]
  refine (h.inv₀ (by positivity)).congr' ?_
  filter_upwards [H.eventually_abs_fineStructureConstant_lt_one] with c hα
  rw [H.add_abs_sub_diracEffectivePrincipalQuantumNumber c hα nᵣ hκ,
    div_div_cancel_left₀ (pow_ne_zero 2 (H.fineStructureConstant_ne_zero c hk))]

end
end HydrogenAtom
end QuantumMechanics
