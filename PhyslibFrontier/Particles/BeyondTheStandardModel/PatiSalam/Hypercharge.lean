/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.HalfBaryonMinusLepton
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.ThirdRightIsospin
/-!

# The hypercharges of the fermions of the Pati–Salam model

## i. Overview

The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` has no hypercharge factor. The hypercharge of
the Standard Model is the combination `Y = T_3R + (B - L) / 2` of two of its generators. Here
`T_3R` is the third component of the right-handed weak isospin, and `(B - L) / 2` is half the
baryon number minus the lepton number.

The `16` fermions of one generation are numbered as in `PatiSalam.oneGeneration`. The first eight
are the left-handed doublets, the `(4, 2, 1)`. They have `T_3R = 0`, so their hypercharge is
`(B - L) / 2`. The last eight are the charge conjugates of the right-handed fermions, the
`(4̄, 1, 2)`. Charge conjugation flips the sign of `B - L`, so their hypercharge is
`T_3R - (B - L) / 2`, with `(B - L) / 2` that of their color. In each set, a fermion is labelled
by its color and its weak isospin index.

## ii. Key results

- `PatiSalam.hypercharge` : the hypercharges `Y = T_3R + (B - L) / 2` of the `16` fermions.

## iii. Table of contents

- A. The hypercharges

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the map `β`
  of the Standard Model group into the Pati–Salam group, and Table 5),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* Wikipedia contributors, Chirality (physics), section Chiral symmetry, subsection An application
  in particle physics (the electric charge `Q = T_3L + T_3R + (B - L) / 2`).
  <https://en.wikipedia.org/wiki/Chirality_(physics)#An_application_in_particle_physics>.
  [ref: wikipedia_chirality_physics]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The hypercharges

-/

/-- The hypercharges `Y = T_3R + (B - L) / 2` of the `16` fermions of one generation of the
  Pati–Salam model. A left-handed doublet has the `(B - L) / 2` of its color. The conjugate of a
  right-handed fermion has its `T_3R` minus the `(B - L) / 2` of its color. -/
noncomputable def hypercharge : Fin ((3 + 1) * 2 + (3 + 1) * 2) → ℝ :=
  Fin.append (fun i => halfBaryonMinusLepton (finProdFinEquiv.symm i).1)
    (fun i => thirdRightIsospin (finProdFinEquiv.symm i).2 -
      halfBaryonMinusLepton (finProdFinEquiv.symm i).1)

/-- A left-handed doublet of color `p` has hypercharge `(B - L) / 2`, whatever its weak isospin
  index `k`. -/
lemma hypercharge_castAdd (p : Fin (3 + 1)) (k : Fin 2) :
    hypercharge (Fin.castAdd (4 * 2) (finProdFinEquiv (p, k))) = halfBaryonMinusLepton p := by
  rw [hypercharge, Fin.append_left]
  exact congrArg (fun x => halfBaryonMinusLepton x.1) (finProdFinEquiv.symm_apply_apply (p, k))

/-- The conjugate of a right-handed fermion of color `p` and right-handed weak isospin index `k`
  has hypercharge `T_3R - (B - L) / 2`. -/
lemma hypercharge_natAdd (p : Fin (3 + 1)) (k : Fin 2) :
    hypercharge (Fin.natAdd (4 * 2) (finProdFinEquiv (p, k))) =
      thirdRightIsospin k - halfBaryonMinusLepton p := by
  rw [hypercharge, Fin.append_right]
  exact congrArg (fun x => thirdRightIsospin x.2 - halfBaryonMinusLepton x.1)
    (finProdFinEquiv.symm_apply_apply (p, k))

end PatiSalam
