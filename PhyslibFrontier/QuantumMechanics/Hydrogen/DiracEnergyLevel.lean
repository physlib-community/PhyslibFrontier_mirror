/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhyslibFrontier.QuantumMechanics.Hydrogen.DiracEffectivePrincipalQuantumNumber
/-!

# The Dirac energy levels of the hydrogen atom

## i. Overview

In Dirac's relativistic theory the bound state of the three-dimensional hydrogen atom with radial
quantum number `nᵣ` and Dirac quantum number `κ` has the energy
`E = m c ^ 2 / √(1 + (α / N) ^ 2)`. Here `m c ^ 2` is the rest energy and `α` is the
fine-structure constant. `N` is the effective principal quantum number. The module
`DiracEffectivePrincipalQuantumNumber` defines it and explains the quantum numbers. Darwin and
Gordon found these levels in 1928, by solving the Dirac equation with a Coulomb potential.

This module defines these Dirac levels and derives their basic properties by algebra. Levels
with the same principal quantum number are split according to `|κ|`, which is the fine structure.
They do not depend on the sign of `κ`, so that `2S_{1/2}` and `2P_{1/2}` have the same energy.
The Lamb shift is the small splitting of these two levels, which Lamb and Retherford measured in
1947. Dirac's theory does not give it, and quantum electrodynamics explains it. Bethe gave the
first explanation in the same year.

Measured from the rest energy, the Dirac levels lie slightly below the non-relativistic Bohr
levels. The module bounds the energy `E - m c ^ 2` from both sides by the Bohr formula. In the
non-relativistic limit, in which the speed of light tends to infinity, this energy tends to the
Bohr level and the fine structure disappears. The module also finds the first correction to the
Bohr level in this limit, which is the fine-structure correction of the order `Ry α ^ 2`. Here
`Ry` is the Rydberg energy.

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
- `HydrogenAtom.diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div` : the energy `E - m c ^ 2`
    lies above the Bohr formula `-Ry / N ^ 2` by `Ry α ^ 2 (t + 2) / (t (t + 1) ^ 2 N ^ 4)`, with
    `t = √(1 + (α / N) ^ 2)`.
- `HydrogenAtom.neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq` : the energy measured from
    the rest energy satisfies `-Ry / N ^ 2 ≤ E - m c ^ 2`, with `Ry` the Rydberg energy.
- `HydrogenAtom.tendsto_diracEnergyLevel_sub_mul_sq_nhds_energyLevel` : as the speed of light
    tends to infinity, `E - m c ^ 2` tends to the Bohr level with the same principal quantum
    number.
- `HydrogenAtom.tendsto_diracEnergyLevel_sub_diracEnergyLevel_nhds_zero` : the fine-structure
    splitting of two levels with the same principal quantum number tends to zero in this limit.
- `HydrogenAtom.tendsto_diracEnergyLevel_sub_mul_sq_sub_energyLevel_div_fineStructureConstant_sq` :
    the fine-structure correction. In the same limit `(E - m c ^ 2 - energyLevel n) / α ^ 2`
    tends to `-Ry (levelIndex 3 n / |κ| - 3 / 4) / levelIndex 3 n ^ 4`. Here `energyLevel n` is
    the Bohr level with the same principal quantum number `levelIndex 3 n`.
- `HydrogenAtom.tendsto_diracEnergyLevel_sub_diracEnergyLevel_div_fineStructureConstant_sq` : the
    leading fine-structure splitting of two levels `E` and `E'` with Dirac quantum numbers `κ`
    and `κ'` and the same principal quantum number `nᵣ + |κ|`. In the same limit
    `(E - E') / α ^ 2` tends to `Ry (1 / |κ'| - 1 / |κ|) / (nᵣ + |κ|) ^ 3`.

- `HydrogenAtom.diracEnergyLevel_zero_neg_two_sub_one_one_eq_rydbergEnergy_mul_sq_div` :
    an exact formula for the `2P_{3/2}`–`2P_{1/2}` splitting.

## iii. Table of contents

- A. The Dirac levels
- B. Bound states
- C. Degeneracy and fine structure
- D. Comparison with the Bohr levels
- E. The non-relativistic limit
- F. The fine-structure correction
- G. The ground state and the first excited states

## iv. References

* M. I. Eides, H. Grotch, V. A. Shelyuto, Theory of Light Hydrogenlike Atoms, section II,
  equations (4) and (5) (the Dirac levels, their degeneracy, their expansion about the Bohr
  levels and the Lamb shift).
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0002158#S2>. [ref: eides_grotch_shelyuto_2001]
* Wikipedia, Hydrogen-like atom, section "Solution to Dirac equation", subsection "Energy".
  <https://en.wikipedia.org/wiki/Hydrogen-like_atom#Energy>. The opening of the section says
  that Gordon and Darwin solved the Dirac equation for hydrogen-like atoms independently.
  <https://en.wikipedia.org/wiki/Hydrogen-like_atom#Solution_to_Dirac_equation>.
  [ref: wikipedia_hydrogen_like_atom]
* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  section 2, equations (4) and (9), and section 6. Section 2 introduces the Dirac equation, the
  relativistic wave equation of the electron on which these levels rest. Equation (4), on p. 613,
  is its first form for no field, and equation (9), on p. 615, gives it with explicit matrices.
  Section 6, which begins on p. 621, finds the energy levels in a central field to the first
  approximation only. In the publisher's PDF, p. 613 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=4>, p. 615 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6> and p. 621 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=12>.
  [ref: dirac_1928]
* W. Gordon, Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons, Z. Phys. 48 (1928), 11–14. The whole note is the exact solution of the Dirac
  equation with a Coulomb potential, which gives the Dirac levels.
  https://doi.org/10.1007/BF01351570 [ref: gordon_1928]
* C. G. Darwin, The wave equations of the electron, Proc. R. Soc. Lond. A 118 (1928), 654–680,
  section 8, pp. 670–672. The section solves the radial equations of section 7 exactly for
  hydrogen. The energy levels follow on p. 672 from the condition that the series solution
  ends. The paper says there that they are exactly Sommerfeld's original expression.
  In the publisher's PDF, p. 670 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0076#page=17> and p. 672 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0076#page=19>.
  [ref: darwin_1928]
* A. Sommerfeld, Zur Quantentheorie der Spektrallinien, Ann. Phys. 356 (1916), 1–94, part II,
  section 4, pp. 52–54. Volume 356 is volume 51 of the fourth series of the journal. The section
  quantises the relativistic orbits of the Bohr model. It begins on p. 52,
  <https://archive.org/details/sim_annalen-der-physik_1916_51_17/page/52>. Its equation (17), on
  p. 53, is Sommerfeld's relativistic formula for the spectrum of hydrogen. It comes from the old
  quantum theory, before Dirac's theory.
  <https://archive.org/details/sim_annalen-der-physik_1916_51_17/page/53>.
  [ref: sommerfeld_1916]
* W. E. Lamb and R. C. Retherford, Fine Structure of the Hydrogen Atom by a Microwave Method,
  Phys. Rev. 72 (1947), 241–243. The whole letter reports the measurement of the splitting of
  `2S_{1/2}` and `2P_{1/2}`, now called the Lamb shift.
  https://doi.org/10.1103/PhysRev.72.241 [ref: lamb_retherford_1947]
* H. A. Bethe, The Electromagnetic Shift of Energy Levels, Phys. Rev. 72 (1947), 339–341. The
  whole letter is the first calculation of the Lamb shift.
  https://doi.org/10.1103/PhysRev.72.339 [ref: bethe_1947]
* Wikipedia contributors, Lamb shift, sections Lamb–Retherford experiment and In the hydrogen
  spectrum. Section Lamb–Retherford experiment describes the measurement of 1947 on the levels
  `2S_{1/2}` and `2P_{1/2}`.
  <https://en.wikipedia.org/wiki/Lamb_shift#Lamb%E2%80%93Retherford_experiment>.
  Section In the hydrogen spectrum describes Bethe's explanation of 1947.
  <https://en.wikipedia.org/wiki/Lamb_shift#In_the_hydrogen_spectrum>.
  [ref: wikipedia_lamb_shift]

-/

@[expose] public section

namespace QuantumMechanics
namespace HydrogenAtom
noncomputable section
open Real Filter Topology

variable (H : HydrogenAtom 3) (c : SpeedOfLight)

/-!
## A. The Dirac levels
-/

/-- The Dirac level `E = m c ^ 2 / √(1 + (α / N) ^ 2)` of the state with radial quantum number
`nᵣ` and Dirac quantum number `κ`. Here `α` is the fine-structure constant and `N` is the
effective principal quantum number.

It includes the rest energy `m c ^ 2`. These are the bound-state energies of the Dirac equation
with a Coulomb potential, as Darwin and Gordon found. That result is not proved here. The
physical states have `κ ≠ 0`, and `0 < nᵣ` when `0 < κ`. -/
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

/-- The Dirac energy in units of the rest energy is the effective principal quantum
number divided by its sum in quadrature with the fine-structure constant. -/
lemma diracEnergyLevel_eq_mul_div_sqrt {nᵣ : ℕ} {κ : ℤ}
    (hN : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ) :
    H.diracEnergyLevel c nᵣ κ = H.m * (c : ℝ) ^ 2 *
      (H.diracEffectivePrincipalQuantumNumber c nᵣ κ /
        √(H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 +
          H.fineStructureConstant c ^ 2)) := by
  rw [H.diracEnergyLevel_eq_mul_sqrt c hN, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hN.le]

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
Lamb shift is the splitting of this pair measured by Lamb and Retherford. States with the same
principal quantum number and different `|κ|` are split, which is the fine structure.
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

/-- A Dirac energy difference equals the separation of effective principal quantum numbers
weighted by the energy slope at an intermediate effective principal quantum number. -/
lemma diracEnergyLevel_sub_eq_two_mul_rydbergEnergy_div_mul (hk : H.k ≠ 0)
    {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hN : 0 < H.diracEffectivePrincipalQuantumNumber c nᵣ κ)
    (hlt : H.diracEffectivePrincipalQuantumNumber c nᵣ κ <
      H.diracEffectivePrincipalQuantumNumber c nᵣ' κ') :
    ∃ x ∈ Set.Ioo (H.diracEffectivePrincipalQuantumNumber c nᵣ κ)
        (H.diracEffectivePrincipalQuantumNumber c nᵣ' κ'),
      H.diracEnergyLevel c nᵣ' κ' - H.diracEnergyLevel c nᵣ κ =
        2 * H.rydbergEnergy / √(x ^ 2 + H.fineStructureConstant c ^ 2) ^ 3 *
          (H.diracEffectivePrincipalQuantumNumber c nᵣ' κ' -
            H.diracEffectivePrincipalQuantumNumber c nᵣ κ) := by
  let f := fun x : ℝ => x / √(x ^ 2 + H.fineStructureConstant c ^ 2)
  let g := fun x : ℝ => H.fineStructureConstant c ^ 2 /
    √(x ^ 2 + H.fineStructureConstant c ^ 2) ^ 3
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have ha := pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)
    have hp := add_pos_of_nonneg_of_pos (sq_nonneg x) ha
    have hs := Real.sqrt_pos.mpr hp
    have hx := hasDerivAt_id' x
    have hr := (((hx.pow 2).add_const (H.fineStructureConstant c ^ 2)).sqrt hp.ne')
    dsimp [f, g]
    convert hx.div hr hs.ne' using 1
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g hlt
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn (fun x _ => hd x)
  refine ⟨x, hx, ?_⟩
  rw [H.diracEnergyLevel_eq_mul_div_sqrt c (hN.trans hlt),
    H.diracEnergyLevel_eq_mul_div_sqrt c hN, ← mul_sub,
    H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  dsimp [f, g] at he
  rw [← he]
  ring

/-- Within a principal shell the Dirac fine-structure splitting is bounded below
by its leading weak-coupling term. -/
lemma rydbergEnergy_mul_sq_div_mul_le_diracEnergyLevel_sub (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs) (h : κ.natAbs < κ'.natAbs) :
    H.rydbergEnergy * H.fineStructureConstant c ^ 2 / (nᵣ' + |(κ' : ℝ)|) ^ 3 *
        (1 / |(κ : ℝ)| - 1 / |(κ' : ℝ)|) ≤
      H.diracEnergyLevel c nᵣ' κ' - H.diracEnergyLevel c nᵣ κ := by
  have hκ' : κ' ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hN := H.diracEffectivePrincipalQuantumNumber_pos c hα nᵣ hκ
  have hlt := H.diracEffectivePrincipalQuantumNumber_lt_of_natAbs_lt c hk hα hκ hn h
  obtain ⟨x, hx, he⟩ := H.diracEnergyLevel_sub_eq_two_mul_rydbergEnergy_div_mul c hk hN hlt
  have hx0 := hN.trans hx.1
  have hb : √(x ^ 2 + H.fineStructureConstant c ^ 2) ≤ nᵣ' + |(κ' : ℝ)| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, le_trans ?_
      (H.diracEffectivePrincipalQuantumNumber_sq_add_fineStructureConstant_sq_le_add_abs_sq
        c hα nᵣ' hκ')⟩
    gcongr
    exact hx.2.le
  have hr := H.rydbergEnergy_pos hk
  have hp : 0 < |(κ' : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ')
  rw [he]
  calc
    _ = 2 * H.rydbergEnergy / (nᵣ' + |(κ' : ℝ)|) ^ 3 *
        (H.fineStructureConstant c ^ 2 / 2 * (1 / |(κ : ℝ)| - 1 / |(κ' : ℝ)|)) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ (H.fineStructureConstant_sq_mul_le_diracEffectivePrincipalQuantumNumber_sub
        c hα hκ hn h) (by
          have hi : 0 < |(κ : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ)
          have hj : |(κ : ℝ)| < |(κ' : ℝ)| := by
            simpa [Nat.cast_natAbs] using (Nat.cast_lt (α := ℝ)).mpr h
          exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hi hj.le)))
        (by positivity)
      gcongr

/-- The Dirac P splitting in every excited shell is at least half the Rydberg energy
 times the squared fine-structure constant divided by the cube of the principal quantum number. -/
lemma rydbergEnergy_mul_sq_div_le_diracEnergyLevel_sub_of_neg_two (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) (nᵣ : ℕ) :
    H.rydbergEnergy * H.fineStructureConstant c ^ 2 / (2 * (nᵣ + 2 : ℝ) ^ 3) ≤
      H.diracEnergyLevel c nᵣ (-2) - H.diracEnergyLevel c (nᵣ + 1) 1 := by
  have h := H.rydbergEnergy_mul_sq_div_mul_le_diracEnergyLevel_sub c hk hα
    (nᵣ := nᵣ + 1) (nᵣ' := nᵣ) (κ' := -2) (by decide : (1 : ℤ) ≠ 0)
    (by simp) (by decide)
  norm_num at h
  rw [diracEnergyLevel_neg]
  refine le_trans ?_ h
  rw [mul_comm 2, ← div_div, div_eq_mul_one_div _ 2]

/-!
## D. Comparison with the Bohr levels

Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`. Measured
from the rest energy it is `E - m c ^ 2`, which is the quantity to compare with the
non-relativistic Bohr level `-Ry / (nᵣ + |κ|) ^ 2`. Here `Ry` is the Rydberg energy and
`nᵣ + |κ|` is the principal quantum number. Relativity lowers every level. The energy
`E - m c ^ 2` lies between the Bohr formula at the effective principal quantum number `N` and the
Bohr level itself, `-Ry / N ^ 2 ≤ E - m c ^ 2 ≤ -Ry / (nᵣ + |κ|) ^ 2`. The lower bound follows
from an exact formula for the distance of `E - m c ^ 2` from the Bohr formula at `N`.
-/

/-- Take the state with radial quantum number `nᵣ` and Dirac quantum number `κ`, and the Bohr
level of index `n` with `nᵣ + κ.natAbs = n + 1`. The principal quantum number `nᵣ + |κ|` of the
state is the principal quantum number `levelIndex 3 n` of this Bohr level. -/
private lemma add_abs_eq_levelIndex_of_add_natAbs_eq {nᵣ n : ℕ} {κ : ℤ}
    (hn : nᵣ + κ.natAbs = n + 1) :
    (nᵣ : ℝ) + |(κ : ℝ)| = levelIndex 3 n := by
  rw [levelIndex_eq]
  norm_num
  simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ) hn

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
  have h := H.diracEffectivePrincipalQuantumNumber_sq_add_fineStructureConstant_sq_le_add_abs_sq
    c hα nᵣ hκ
  have hsplit : H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 /
      (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2) =
      1 - H.fineStructureConstant c ^ 2 /
        (H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 + H.fineStructureConstant c ^ 2) := by
    field_simp
    ring
  rw [H.diracEnergyLevel_eq_mul_sqrt c hN, hsplit]
  gcongr

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`, and
the Bohr level of index `n` with the same principal quantum number `nᵣ + κ.natAbs = n + 1`. The
energy `E - m c ^ 2` measured from the rest energy `m c ^ 2` lies strictly below this Bohr level.
This holds when the strength `k` of the Coulomb potential and `κ` are nonzero and the
fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_sub_mul_sq_lt_energyLevel (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) {nᵣ n : ℕ} {κ : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = n + 1) :
    H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 < H.energyLevel n := by
  have hn' := add_abs_eq_levelIndex_of_add_natAbs_eq hn
  have hκ' : (1 : ℝ) ≤ |(κ : ℝ)| := by exact_mod_cast Int.one_le_abs hκ
  have hL : (1 : ℝ) ≤ levelIndex 3 n ^ 2 :=
    one_le_pow₀ (hn' ▸ le_add_of_nonneg_of_le nᵣ.cast_nonneg hκ')
  have hle := H.diracEnergyLevel_le_mul_sqrt c hα nᵣ hκ
  rw [hn'] at hle
  have hα' := (sq_lt_one_iff_abs_lt_one _).mpr hα
  have hu : 0 < H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 :=
    div_pos (pow_two_pos_of_ne_zero (H.fineStructureConstant_ne_zero c hk)) (by linarith)
  have hu' := div_le_self (sq_nonneg (H.fineStructureConstant c)) hL
  have hsqrt : √(1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2) <
      1 - H.fineStructureConstant c ^ 2 / levelIndex 3 n ^ 2 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [H.energyLevel_eq_mul_fineStructureConstant_sq c]
  linear_combination hle + mul_lt_mul_of_pos_left hsqrt (mul_pos H.m_pos (pow_pos c.val_pos 2))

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

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and Dirac quantum number `κ`, its
effective principal quantum number `N` and `t = √(1 + (α / N) ^ 2)`, with `α` the fine-structure
constant. The energy `E - m c ^ 2` measured from the rest energy lies above the Bohr formula
`-Ry / N ^ 2` by `Ry α ^ 2 (t + 2) / (t (t + 1) ^ 2 N ^ 4)`, with `Ry` the Rydberg energy. -/
lemma diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div (nᵣ : ℕ) (κ : ℤ) :
    H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 +
        H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 =
      H.rydbergEnergy * H.fineStructureConstant c ^ 2 *
        ((√(1 + (H.fineStructureConstant c /
            H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) + 2) /
          (√(1 + (H.fineStructureConstant c /
              H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) *
            (√(1 + (H.fineStructureConstant c /
              H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) + 1) ^ 2 *
            H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 4)) := by
  by_cases hα0 : H.fineStructureConstant c = 0
  · rw [H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
    simp [diracEnergyLevel_eq, hα0]
  by_cases hN0 : H.diracEffectivePrincipalQuantumNumber c nᵣ κ = 0
  · simp [diracEnergyLevel_eq, hN0]
  have hmc : H.m * (c : ℝ) ^ 2 = 2 * H.rydbergEnergy / H.fineStructureConstant c ^ 2 := by
    rw [H.rydbergEnergy_eq_mul_fineStructureConstant_sq c]
    field_simp
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + (H.fineStructureConstant c /
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2 by positivity)
  have ht0 : 0 < √(1 + (H.fineStructureConstant c /
      H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) := by positivity
  rw [diracEnergyLevel_eq, hmc]
  generalize √(1 + (H.fineStructureConstant c /
    H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2) = t at hsq ht0 ⊢
  have hα2 : H.fineStructureConstant c ^ 2 =
      H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 * (t ^ 2 - 1) := by
    rw [hsq]
    field_simp
    ring
  have ht1 : t ^ 2 - 1 ≠ 0 := by
    rw [hsq, add_sub_cancel_left]
    positivity
  rw [hα2]
  field_simp
  ring

/-- A Dirac level `E`, measured from the rest energy `m c ^ 2`, satisfies
`-Ry / N ^ 2 ≤ E - m c ^ 2`. Here `Ry` is the Rydberg energy and `N` is the effective principal
quantum number of the level. -/
lemma neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq (nᵣ : ℕ) (κ : ℤ) :
    -H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2 ≤
      H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 := by
  have hRy := H.rydbergEnergy_nonneg
  have h := H.diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div c nᵣ κ
  rw [neg_div, neg_le_iff_add_nonneg, h]
  positivity

/-!
## E. The non-relativistic limit

In the non-relativistic limit the speed of light tends to infinity, while the mass, the strength
of the Coulomb potential and `ℏ` stay fixed. The rest energy `m c ^ 2` then grows without bound,
and the Dirac levels measured from it become the Bohr levels. The fine structure disappears.
-/

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and nonzero Dirac quantum number
`κ`, and the Bohr level of index `n` with the same principal quantum number
`nᵣ + κ.natAbs = n + 1`. As the speed of light tends to infinity, the energy `E - m c ^ 2`
measured from the rest energy `m c ^ 2` tends to this Bohr level. -/
lemma tendsto_diracEnergyLevel_sub_mul_sq_nhds_energyLevel {nᵣ n : ℕ} {κ : ℤ} (hκ : κ ≠ 0)
    (hn : nᵣ + κ.natAbs = n + 1) :
    Tendsto (fun c : SpeedOfLight => H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (H.energyLevel n)) := by
  have hn' := add_abs_eq_levelIndex_of_add_natAbs_eq hn
  have hlower : Tendsto
      (fun c : SpeedOfLight => -H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (H.energyLevel n)) := by
    rw [energyLevel_eq, ← hn']
    exact tendsto_const_nhds.div
      ((H.tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs nᵣ κ).pow 2)
      (hn' ▸ (pow_pos (levelIndex_pos (d := 3) (by norm_num) n) 2).ne')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    (Eventually.of_forall fun c => H.neg_rydbergEnergy_div_le_diracEnergyLevel_sub_mul_sq c nᵣ κ)
    (H.eventually_abs_fineStructureConstant_lt_one.mono fun c hα =>
      H.diracEnergyLevel_sub_mul_sq_le_energyLevel c hα hκ hn)

/-- Take two states with radial quantum numbers `nᵣ`, `nᵣ'` and nonzero Dirac quantum numbers
`κ`, `κ'`, and the same principal quantum number `nᵣ + κ.natAbs = nᵣ' + κ'.natAbs`. The
fine-structure splitting of their Dirac levels tends to zero as the speed of light tends to
infinity. -/
lemma tendsto_diracEnergyLevel_sub_diracEnergyLevel_nhds_zero {nᵣ nᵣ' : ℕ} {κ κ' : ℤ}
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs) :
    Tendsto (fun c : SpeedOfLight => H.diracEnergyLevel c nᵣ κ - H.diracEnergyLevel c nᵣ' κ')
      (comap SpeedOfLight.val atTop) (𝓝 0) := by
  obtain ⟨n, h⟩ : ∃ n, nᵣ + κ.natAbs = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by simp [hκ])
  simpa using (H.tendsto_diracEnergyLevel_sub_mul_sq_nhds_energyLevel hκ h).sub
    (H.tendsto_diracEnergyLevel_sub_mul_sq_nhds_energyLevel hκ' (hn.symm.trans h))

/-!
## F. The fine-structure correction

The first correction to the Bohr levels is of the order `Ry α ^ 2`, with `Ry` the Rydberg energy
and `α` the fine-structure constant. It is the fine structure. For the state with radial quantum
number `nᵣ` and Dirac quantum number `κ` it is
`-Ry α ^ 2 ((nᵣ + |κ|) / |κ| - 3 / 4) / (nᵣ + |κ|) ^ 4`. Here `nᵣ + |κ|` is the principal quantum
number and `|κ| = j + 1 / 2`, with `j` the total angular momentum. This section finds it as the
limit of the difference between the Dirac level and the Bohr level, divided by `α ^ 2`, as the
speed of light tends to infinity. The limit rests on the exact formula of section D for the
distance of the Dirac level from the Bohr formula at the effective principal quantum number. The
difference of two such corrections is the leading fine-structure splitting of two levels with the
same principal quantum number.
-/

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and nonzero Dirac quantum number
`κ`, and its effective principal quantum number `N`. As the speed of light tends to infinity,
`(E - m c ^ 2 + Ry / N ^ 2) / α ^ 2` tends to `3 Ry / (4 (nᵣ + |κ|) ^ 4)`. Here `m c ^ 2` is the
rest energy, `Ry` the Rydberg energy and `α` the fine-structure constant. This holds when the
strength `k` of the Coulomb potential is nonzero. -/
lemma tendsto_diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div_div_fineStructureConstant_sq
    (hk : H.k ≠ 0) (nᵣ : ℕ) {κ : ℤ} (hκ : κ ≠ 0) :
    Tendsto (fun c : SpeedOfLight =>
        (H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 +
          H.rydbergEnergy / H.diracEffectivePrincipalQuantumNumber c nᵣ κ ^ 2) /
            H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (3 * H.rydbergEnergy / (4 * (nᵣ + |(κ : ℝ)|) ^ 4))) := by
  have hp : (0 : ℝ) < nᵣ + |(κ : ℝ)| :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg nᵣ) (abs_pos.mpr (by exact_mod_cast hκ))
  have hN := H.tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs nᵣ κ
  have ht : Tendsto (fun c : SpeedOfLight => √(1 + (H.fineStructureConstant c /
      H.diracEffectivePrincipalQuantumNumber c nᵣ κ) ^ 2))
      (comap SpeedOfLight.val atTop) (𝓝 1) := by
    simpa using (((H.tendsto_fineStructureConstant_nhds_zero.div hN hp.ne').pow 2).const_add
      1).sqrt
  have hlim := (((ht.add_const 2).div ((ht.mul ((ht.add_const 1).pow 2)).mul (hN.pow 4))
    (by positivity)).const_mul H.rydbergEnergy)
  have hval : H.rydbergEnergy * ((1 + 2) / (1 * (1 + 1) ^ 2 * (nᵣ + |(κ : ℝ)|) ^ 4)) =
      3 * H.rydbergEnergy / (4 * (nᵣ + |(κ : ℝ)|) ^ 4) := by
    ring
  rw [hval] at hlim
  refine hlim.congr fun c => ?_
  rw [Pi.div_apply, H.diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div c nᵣ κ,
    mul_right_comm H.rydbergEnergy,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (H.fineStructureConstant_ne_zero c hk))]

/-- Take the Dirac level `E` with radial quantum number `nᵣ` and nonzero Dirac quantum number
`κ`, and the Bohr level `energyLevel n` with the same principal quantum number `levelIndex 3 n`,
so that `nᵣ + κ.natAbs = n + 1`. As the speed of light tends to infinity, the fine-structure
correction `E - m c ^ 2 - energyLevel n`, divided by `α ^ 2`, tends to
`-Ry (levelIndex 3 n / |κ| - 3 / 4) / levelIndex 3 n ^ 4`. Here `m c ^ 2` is the rest energy,
`α` the fine-structure constant and `Ry` the Rydberg energy. This holds when the strength `k` of
the Coulomb potential is nonzero. -/
lemma tendsto_diracEnergyLevel_sub_mul_sq_sub_energyLevel_div_fineStructureConstant_sq
    (hk : H.k ≠ 0) {nᵣ n : ℕ} {κ : ℤ} (hκ : κ ≠ 0) (hn : nᵣ + κ.natAbs = n + 1) :
    Tendsto (fun c : SpeedOfLight =>
        (H.diracEnergyLevel c nᵣ κ - H.m * (c : ℝ) ^ 2 - H.energyLevel n) /
          H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop)
      (𝓝 (-H.rydbergEnergy * (levelIndex 3 n / |(κ : ℝ)| - 3 / 4) / levelIndex 3 n ^ 4)) := by
  have hN := H.tendsto_diracEffectivePrincipalQuantumNumber_nhds_add_abs nᵣ κ
  have h₁ :=
    H.tendsto_diracEnergyLevel_sub_mul_sq_add_rydbergEnergy_div_div_fineStructureConstant_sq
      hk nᵣ hκ
  have h₂ :=
    H.tendsto_add_abs_sub_diracEffectivePrincipalQuantumNumber_div_fineStructureConstant_sq
      hk nᵣ hκ
  have h₃ := (hN.const_add (nᵣ + |(κ : ℝ)|)).div
    ((hN.pow 2).mul_const ((nᵣ + |(κ : ℝ)|) ^ 2)) (by positivity)
  have hlim := h₁.sub ((h₂.mul h₃).const_mul H.rydbergEnergy)
  rw [energyLevel_eq, ← add_abs_eq_levelIndex_of_add_natAbs_eq hn]
  have hval : 3 * H.rydbergEnergy / (4 * (nᵣ + |(κ : ℝ)|) ^ 4) -
      H.rydbergEnergy * (1 / (2 * |(κ : ℝ)|) * ((nᵣ + |(κ : ℝ)| + (nᵣ + |(κ : ℝ)|)) /
        ((nᵣ + |(κ : ℝ)|) ^ 2 * (nᵣ + |(κ : ℝ)|) ^ 2))) =
      -H.rydbergEnergy * ((nᵣ + |(κ : ℝ)|) / |(κ : ℝ)| - 3 / 4) / (nᵣ + |(κ : ℝ)|) ^ 4 := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [H.eventually_abs_fineStructureConstant_lt_one] with c hα
  have hN0 := (H.diracEffectivePrincipalQuantumNumber_pos c hα nᵣ hκ).ne'
  have hα0 := H.fineStructureConstant_ne_zero c hk
  rw [Pi.div_apply]
  field_simp
  ring

/-- Take two states with radial quantum numbers `nᵣ`, `nᵣ'` and nonzero Dirac quantum numbers
`κ`, `κ'`, and the same principal quantum number `nᵣ + κ.natAbs = nᵣ' + κ'.natAbs`. As the speed
of light tends to infinity, the fine-structure splitting `E - E'` of their Dirac levels, divided
by `α ^ 2`, tends to `Ry (1 / |κ'| - 1 / |κ|) / (nᵣ + |κ|) ^ 3`. Here `α` is the fine-structure
constant and `Ry` the Rydberg energy. This holds when the strength `k` of the Coulomb potential
is nonzero. -/
lemma tendsto_diracEnergyLevel_sub_diracEnergyLevel_div_fineStructureConstant_sq (hk : H.k ≠ 0)
    {nᵣ nᵣ' : ℕ} {κ κ' : ℤ} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hn : nᵣ + κ.natAbs = nᵣ' + κ'.natAbs) :
    Tendsto (fun c : SpeedOfLight =>
        (H.diracEnergyLevel c nᵣ κ - H.diracEnergyLevel c nᵣ' κ') /
          H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop)
      (𝓝 (H.rydbergEnergy * (1 / |(κ' : ℝ)| - 1 / |(κ : ℝ)|) / (nᵣ + |(κ : ℝ)|) ^ 3)) := by
  obtain ⟨n, h⟩ : ∃ n, nᵣ + κ.natAbs = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by simp [hκ])
  have hκ₁ : 0 < |(κ : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ)
  have hκ₂ : 0 < |(κ' : ℝ)| := abs_pos.mpr (by exact_mod_cast hκ')
  have hp : (0 : ℝ) < nᵣ + |(κ : ℝ)| := add_pos_of_nonneg_of_pos (Nat.cast_nonneg nᵣ) hκ₁
  have hlim :=
    (H.tendsto_diracEnergyLevel_sub_mul_sq_sub_energyLevel_div_fineStructureConstant_sq
      hk hκ h).sub
    (H.tendsto_diracEnergyLevel_sub_mul_sq_sub_energyLevel_div_fineStructureConstant_sq
      hk hκ' (hn.symm.trans h))
  rw [← add_abs_eq_levelIndex_of_add_natAbs_eq h] at hlim
  have hval : -H.rydbergEnergy * ((nᵣ + |(κ : ℝ)|) / |(κ : ℝ)| - 3 / 4) / (nᵣ + |(κ : ℝ)|) ^ 4 -
      -H.rydbergEnergy * ((nᵣ + |(κ : ℝ)|) / |(κ' : ℝ)| - 3 / 4) / (nᵣ + |(κ : ℝ)|) ^ 4 =
      H.rydbergEnergy * (1 / |(κ' : ℝ)| - 1 / |(κ : ℝ)|) / (nᵣ + |(κ : ℝ)|) ^ 3 := by
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr fun c => by ring

/-!
## G. The ground state and the first excited states

The two P levels give a scale for comparison with the Lamb shift. Their energies agree
through second order in the fine-structure constant `α` in units of the rest energy.
Rationalizing the difference twice gives a numerator `Ry * α ^ 2` without subtracting nearly
equal energies. The Rydberg energy `Ry` is half the rest energy times `α ^ 2`, so the
splitting in rest-energy units carries a factor of `α ^ 4`.
-/

/-- The Dirac ground state `1S_{1/2}` has energy equal to the rest energy times
`√(1 - α ^ 2)` when the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_zero_neg_one (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 0 (-1) = H.m * (c : ℝ) ^ 2 * √(1 - H.fineStructureConstant c ^ 2) := by
  rw [H.diracEnergyLevel_zero c hα (by decide : (-1 : ℤ) ≠ 0)]
  simp

/-- The Dirac energy of `2P_{1/2}` is the rest energy times
`√((1 + √(1 - α ^ 2)) / 2)` when the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_one_one (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 1 1 =
      H.m * (c : ℝ) ^ 2 * √((1 + √(1 - H.fineStructureConstant c ^ 2)) / 2) := by
  rw [H.diracEnergyLevel_eq_mul_sqrt c
    (H.diracEffectivePrincipalQuantumNumber_pos c hα 1 one_ne_zero),
    diracEffectivePrincipalQuantumNumber_eq]
  simp only [Nat.cast_one, Int.cast_one, one_pow]
  congr 2
  have hs := Real.sq_sqrt (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hα).le)
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -(1 + √(1 - H.fineStructureConstant c ^ 2)) / 2 * hs

/-- The Dirac energy of `2S_{1/2}` is the rest energy times
`√((1 + √(1 - α ^ 2)) / 2)` when the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_one_neg_one (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 1 (-1) =
      H.m * (c : ℝ) ^ 2 * √((1 + √(1 - H.fineStructureConstant c ^ 2)) / 2) := by
  rw [diracEnergyLevel_one_neg_one_eq_one_one, diracEnergyLevel_one_one H c hα]

/-- The Dirac energy of `2P_{3/2}` is the rest energy times
`√(1 - α ^ 2 / 4)` when the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_zero_neg_two (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 0 (-2) =
      H.m * (c : ℝ) ^ 2 * √(1 - H.fineStructureConstant c ^ 2 / 4) := by
  rw [H.diracEnergyLevel_zero c hα (by decide : (-2 : ℤ) ≠ 0)]
  norm_num

/-- In a nonzero Coulomb potential `2P_{1/2}` lies below `2P_{3/2}` when
the fine-structure constant `α` satisfies `|α| < 1`. -/
lemma diracEnergyLevel_one_one_lt_zero_neg_two (hk : H.k ≠ 0)
    (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 1 1 < H.diracEnergyLevel c 0 (-2) :=
  H.diracEnergyLevel_lt_of_natAbs_lt c hk hα one_ne_zero (by decide) (by decide)

private lemma diracEnergyLevel_zero_neg_two_and_one_one_eq_mul_sqrt_and_radical_sq_eq
    (hα : |H.fineStructureConstant c| < 1) :
    let x := H.fineStructureConstant c ^ 2
    let s := √(1 - x)
    let u := √(1 - x / 4)
    let v := √((1 + s) / 2)
    H.diracEnergyLevel c 0 (-2) = H.m * (c : ℝ) ^ 2 * u ∧
      H.diracEnergyLevel c 1 1 = H.m * (c : ℝ) ^ 2 * v ∧
      s ^ 2 = 1 - x ∧ u ^ 2 = 1 - x / 4 ∧ v ^ 2 = (1 + s) / 2 := by
  intro x s u v
  have hx : x < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hα
  exact ⟨H.diracEnergyLevel_zero_neg_two c hα, H.diracEnergyLevel_one_one c hα,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)⟩

/-- When the fine-structure constant `α` satisfies `|α| < 1`, the Dirac energy of `2P_{3/2}`
minus that of `2P_{1/2}` equals the Rydberg energy times `α ^ 2` divided by
`2 * (1 + √(1 - α ^ 2)) ^ 2 * (√(1 - α ^ 2 / 4) + √((1 + √(1 - α ^ 2)) / 2))`. -/
lemma diracEnergyLevel_zero_neg_two_sub_one_one_eq_rydbergEnergy_mul_sq_div
    (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1 =
      H.rydbergEnergy * H.fineStructureConstant c ^ 2 /
        (2 * (1 + √(1 - H.fineStructureConstant c ^ 2)) ^ 2 *
          (√(1 - H.fineStructureConstant c ^ 2 / 4) +
            √((1 + √(1 - H.fineStructureConstant c ^ 2)) / 2))) := by
  set x := H.fineStructureConstant c ^ 2
  set s := √(1 - x)
  set u := √(1 - x / 4)
  set v := √((1 + s) / 2)
  obtain ⟨huE, hvE, hs, hu, hv⟩ :=
    H.diracEnergyLevel_zero_neg_two_and_one_one_eq_mul_sqrt_and_radical_sq_eq c hα
  rw [huE, hvE, H.rydbergEnergy_eq_mul_fineStructureConstant_sq c, ← mul_sub]
  have hdiff : (u - v) * (u + v) = (1 - s) ^ 2 / 4 := by
    linear_combination hu - hv - hs / 4
  have hprod : (1 - s) * (1 + s) = x := by linarith
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = H.m * (c : ℝ) ^ 2 * 2 * (1 + s) ^ 2 * ((u - v) * (u + v)) := by ring
    _ = H.m * (c : ℝ) ^ 2 / 2 * ((1 - s) * (1 + s)) ^ 2 := by rw [hdiff]; ring
    _ = _ := by rw [hprod]; ring

private lemma diracEnergyLevel_zero_neg_two_sub_one_one_denominator_bounds
    (hα : |H.fineStructureConstant c| < 1) :
    let x := H.fineStructureConstant c ^ 2
    let s := √(1 - x)
    let u := √(1 - x / 4)
    let v := √((1 + s) / 2)
    let D := 2 * (1 + s) ^ 2 * (u + v)
    H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1 = H.rydbergEnergy * x / D ∧
      1 ≤ D ∧ D ≤ 16 ∧ 16 - D ≤ 32 * x := by
  intro x s u v D
  have hx : x < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hα
  have hx₀ : 0 ≤ x := sq_nonneg _
  obtain ⟨_, _, hs, hu, hv⟩ :=
    H.diracEnergyLevel_zero_neg_two_and_one_one_eq_mul_sqrt_and_radical_sq_eq c hα
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by nlinarith
  have hs₂ : 1 - x ≤ s := by nlinarith
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hu₁ : u ≤ 1 := by nlinarith
  have hv₁ : v ≤ 1 := by nlinarith
  have huv : 1 ≤ u + v := by nlinarith
  have huv' : 2 - 2 * x ≤ u + v := by nlinarith
  have hD : 1 ≤ D := by
    calc
      _ ≤ 2 * (1 + s) ^ 2 * 1 := by nlinarith
      _ ≤ D := by dsimp only [D]; gcongr
  have hD' : D ≤ 16 := by
    calc
      D ≤ 2 * (1 + 1 : ℝ) ^ 2 * (1 + 1) := by dsimp only [D]; gcongr
      _ = 16 := by norm_num
  have herror : 16 - D ≤ 32 * x := by
    have hsq : 4 - (1 + s) ^ 2 ≤ 4 * x := by nlinarith
    calc
      _ = 2 * (4 - (1 + s) ^ 2) * (u + v) + 8 * (2 - (u + v)) := by ring
      _ ≤ 2 * (4 * x) * 2 + 8 * (2 * x) := by gcongr <;> linarith
      _ = _ := by ring
  exact ⟨H.diracEnergyLevel_zero_neg_two_sub_one_one_eq_rydbergEnergy_mul_sq_div c hα,
    hD, hD', herror⟩

/-- The Dirac splitting of `2P_{3/2}` and `2P_{1/2}` is at least `Ry * α ^ 2 / 16`, where
`Ry` is the Rydberg energy and the fine-structure constant satisfies `|α| < 1`. -/
lemma rydbergEnergy_mul_fineStructureConstant_sq_div_le_diracEnergyLevel_zero_neg_two_sub_one_one
    (hα : |H.fineStructureConstant c| < 1) :
    H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 16 ≤
      H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1 := by
  obtain ⟨hgap, hD, hD', _⟩ :=
    H.diracEnergyLevel_zero_neg_two_sub_one_one_denominator_bounds c hα
  rw [hgap]
  have hRy := H.rydbergEnergy_nonneg
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hD'

/-- The Dirac splitting of `2P_{3/2}` and `2P_{1/2}` is at most
`Ry * α ^ 2 / 16 + 2 * Ry * α ^ 4`, where `Ry` is the Rydberg energy and the fine-structure
constant `α` satisfies `|α| < 1`. -/
lemma
  diracEnergyLevel_zero_neg_two_sub_one_one_le_rydbergEnergy_mul_fineStructureConstant_sq_div_add
    (hα : |H.fineStructureConstant c| < 1) :
    H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1 ≤
      H.rydbergEnergy * H.fineStructureConstant c ^ 2 / 16 +
        2 * H.rydbergEnergy * H.fineStructureConstant c ^ 4 := by
  rw [show H.fineStructureConstant c ^ 4 = (H.fineStructureConstant c ^ 2) ^ 2 by ring]
  set x := H.fineStructureConstant c ^ 2
  have hx₀ : 0 ≤ x := sq_nonneg _
  let D := 2 * (1 + √(1 - x)) ^ 2 * (√(1 - x / 4) + √((1 + √(1 - x)) / 2))
  obtain ⟨hgap, hD, _, herror⟩ :=
    H.diracEnergyLevel_zero_neg_two_sub_one_one_denominator_bounds c hα
  have hRy := H.rydbergEnergy_nonneg
  rw [hgap]
  apply (div_le_iff₀ (by linarith : 0 < D)).mpr
  have h : 16 ≤ D + 32 * x * D := by nlinarith
  linear_combination H.rydbergEnergy * x / 16 * h

/-- For a nonzero Coulomb potential, the Dirac splitting of `2P_{3/2}` and `2P_{1/2}` divided
by the square of the fine-structure constant tends to one sixteenth of the Rydberg energy
as the speed of light tends to infinity. -/
lemma tendsto_diracEnergyLevel_zero_neg_two_sub_one_one_div_fineStructureConstant_sq
    (hk : H.k ≠ 0) :
    Tendsto (fun c : SpeedOfLight =>
        (H.diracEnergyLevel c 0 (-2) - H.diracEnergyLevel c 1 1) /
          H.fineStructureConstant c ^ 2)
      (comap SpeedOfLight.val atTop) (𝓝 (H.rydbergEnergy / 16)) := by
  have h := H.tendsto_diracEnergyLevel_sub_diracEnergyLevel_div_fineStructureConstant_sq
    hk (by decide : (-2 : ℤ) ≠ 0) (one_ne_zero : (1 : ℤ) ≠ 0)
    (nᵣ := 0) (nᵣ' := 1) (by decide)
  norm_num at h
  rw [show H.rydbergEnergy * (1 / 2) / 8 = H.rydbergEnergy / 16 by ring] at h
  simpa using h

end
end HydrogenAtom
end QuantumMechanics
