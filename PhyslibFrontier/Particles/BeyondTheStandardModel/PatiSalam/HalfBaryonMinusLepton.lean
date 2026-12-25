/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
/-!

# Half the baryon number minus the lepton number of the four colors

## i. Overview

The Pati–Salam model treats lepton number as a fourth color. The four colors are the three quark
colors, followed by the lepton color. A quark has baryon number `B = 1/3` and lepton number
`L = 0`, and a lepton has `B = 0` and `L = 1`. So `(B - L) / 2` is `1/6` on the quark colors and
`-1/2` on the lepton color. It is one of the two charges that make up the hypercharge,
`Y = T_3R + (B - L) / 2`.

## ii. Key results

- `PatiSalam.halfBaryonMinusLepton` : the charges `(B - L) / 2` of the four colors.
- `PatiSalam.sum_halfBaryonMinusLepton_eq_zero` : they sum to zero.

## iii. Table of contents

- A. The charges `(B - L) / 2`

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the
  hypercharges `1/3` and `-1` of the quark and lepton colors),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* Wikipedia contributors, Chirality (physics), section Chiral symmetry, subsection An application
  in particle physics (the electric charge `Q = T_3L + T_3R + (B - L) / 2`).
  <https://en.wikipedia.org/wiki/Chirality_(physics)#An_application_in_particle_physics>.
  [ref: wikipedia_chirality_physics]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The charges `(B - L) / 2`

-/

/-- Half the baryon number minus the lepton number, `(B - L) / 2`, of the four Pati–Salam colors.
  It is `1/6` for each of the three quark colors and `-1/2` for the lepton color, which comes
  last. The four colors are those of Pati and Salam (1974). -/
noncomputable def halfBaryonMinusLepton : Fin (3 + 1) → ℝ := ![1 / 6, 1 / 6, 1 / 6, -1 / 2]

/-- The charges `(B - L) / 2` of the four colors, given as those of the three quark colors
  followed by that of the lepton color. -/
lemma halfBaryonMinusLepton_eq_append : halfBaryonMinusLepton =
    Fin.append (fun _ : Fin 3 => 1 / 6) (fun _ : Fin 1 => -1 / 2) := by
  funext i
  fin_cases i <;> rfl

/-- Each quark color has `(B - L) / 2 = 1/6`. -/
@[simp]
lemma halfBaryonMinusLepton_castAdd (c : Fin 3) :
    halfBaryonMinusLepton (Fin.castAdd 1 c) = 1 / 6 := by
  rw [halfBaryonMinusLepton_eq_append, Fin.append_left]

/-- The lepton color has `(B - L) / 2 = -1/2`. -/
@[simp]
lemma halfBaryonMinusLepton_natAdd (l : Fin 1) :
    halfBaryonMinusLepton (Fin.natAdd 3 l) = -1 / 2 := by
  rw [halfBaryonMinusLepton_eq_append, Fin.append_right]

/-- The charges `(B - L) / 2` of the four colors sum to zero. -/
lemma sum_halfBaryonMinusLepton_eq_zero : ∑ i, halfBaryonMinusLepton i = 0 := by
  rw [Fin.sum_univ_add]
  norm_num

end PatiSalam
