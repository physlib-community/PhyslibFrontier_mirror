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

# The third component of the right-handed weak isospin

## i. Overview

The Pati–Salam model has a second weak isospin, which acts on the right-handed fermions. Its
third component is written `T_3R`. A right-handed doublet such as `(u, d)` has `T_3R = 1/2` and
`-1/2`. The fermions of the model are left-handed, so the doublet appears through its charge
conjugates `(u^c, d^c)`, whose charges are the opposite ones, `-1/2` and `1/2`. `T_3R` is one of
the two charges that make up the hypercharge, `Y = T_3R + (B - L) / 2`.

## ii. Key results

- `PatiSalam.thirdRightIsospin` : the charges `T_3R` of a doublet of conjugate fermions.
- `PatiSalam.sum_thirdRightIsospin_eq_zero` : they sum to zero.

## iii. Table of contents

- A. The charges `T_3R`

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the
  hypercharge `U(1)` acting on the right-handed `SU(2)` as `diag(α³, α⁻³)`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* Wikipedia contributors, Chirality (physics), section Chiral symmetry, subsection An application
  in particle physics (the electric charge `Q = T_3L + T_3R + (B - L) / 2`).
  <https://en.wikipedia.org/wiki/Chirality_(physics)#An_application_in_particle_physics>.
  [ref: wikipedia_chirality_physics]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The charges `T_3R`

-/

/-- The third component `T_3R` of the right-handed weak isospin, on a doublet of charge conjugates
  of right-handed fermions such as `(u^c, d^c)`. It is `-1/2` for the first fermion of the doublet
  and `1/2` for the second. -/
noncomputable def thirdRightIsospin : Fin 2 → ℝ := ![-1 / 2, 1 / 2]

/-- The first fermion of a doublet of conjugates, such as `u^c`, has `T_3R = -1/2`. -/
@[simp]
lemma thirdRightIsospin_zero : thirdRightIsospin 0 = -1 / 2 := rfl

/-- The second fermion of a doublet of conjugates, such as `d^c`, has `T_3R = 1/2`. -/
@[simp]
lemma thirdRightIsospin_one : thirdRightIsospin 1 = 1 / 2 := rfl

/-- The two values of `T_3R` on a doublet sum to zero. -/
lemma sum_thirdRightIsospin_eq_zero : ∑ i, thirdRightIsospin i = 0 := by
  rw [Fin.sum_univ_two, thirdRightIsospin_zero, thirdRightIsospin_one]
  norm_num

end PatiSalam
