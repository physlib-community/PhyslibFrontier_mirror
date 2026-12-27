/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Mandelstam
public import Physlib.Relativity.SpeedOfLight
/-!

# On-shell kinematics

## i. Overview

The particles that enter or leave a scattering process are free particles. So the four-momentum of
a particle of mass `m` satisfies `⟪k, k⟫ₘ = (m c)²`, where `c` is the speed of light. The kinematics
of the process are on shell when this holds for each of the four particles.

This condition does not see the sign of the energy. It is the same for a particle in the initial
state and for its antiparticle in the final state. So the three processes related by crossing have
the same on-shell condition. They differ only in the signs of the energies, which are the subject of
the file `PhysicalRegion.lean`.

For on-shell kinematics the sum of the three Mandelstam variables is fixed by the masses. The
Mandelstam variables also determine the Minkowski product of any two of the four-momenta.

## ii. Key results

- `TwoToTwoKinematics.IsOnShell` : each of the four particles is on shell.
- `TwoToTwoKinematics.perm_smul_isOnShell_iff` : relabelling the particles relabels the masses.
- `TwoToTwoKinematics.lorentzGroup_smul_isOnShell_iff` : the on-shell condition is Lorentz
  invariant.
- `TwoToTwoKinematics.IsOnShell.sum_mandelstam` : the sum of the three Mandelstam variables is the
  sum of `(m i * c)²` over the four particles, with masses `m i` and the speed of light `c`.

## iii. Table of contents

- A. The on-shell condition
- B. Relabellings and Lorentz transformations
- C. The Mandelstam variables

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I, paragraph Conventions, the mass-shell
  conditions on incoming four-momenta with the mostly minus metric.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1>. [ref: mizera2021_crossing]
* Wikipedia, Mandelstam variables, section Sum, the sum of the three variables.
  <https://en.wikipedia.org/wiki/Mandelstam_variables#Sum>. [ref: wikipedia_mandelstam_variables]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector

variable {d : ℕ} {K : TwoToTwoKinematics (Vector d)} {c : SpeedOfLight} {m : Fin 4 → ℝ}

/-!

## A. The on-shell condition

-/

/-- The kinematics are on shell for the masses `m i` when the four-momentum of each particle `i` has
the Minkowski square `(m i * c)²`, where `c` is the speed of light. The energies may have either
sign, since outgoing particles are recorded with minus their four-momentum. -/
def IsOnShell (K : TwoToTwoKinematics (Vector d)) (c : SpeedOfLight) (m : Fin 4 → ℝ) : Prop :=
  ∀ i, ⟪K.momentum i, K.momentum i⟫ₘ = (m i * c.val) ^ 2

/-- The kinematics are on shell when the four-momentum of each particle has the Minkowski square
given by its mass. -/
lemma isOnShell_iff :
    K.IsOnShell c m ↔ ∀ i, ⟪K.momentum i, K.momentum i⟫ₘ = (m i * c.val) ^ 2 := Iff.rfl

/-- For on-shell kinematics, the four-momentum of the particle `i` has the Minkowski square given by
its mass `m i`. -/
lemma IsOnShell.minkowskiProduct_momentum_self (hK : K.IsOnShell c m) (i : Fin 4) :
    ⟪K.momentum i, K.momentum i⟫ₘ = (m i * c.val) ^ 2 := hK i

/-!

## B. Relabellings and Lorentz transformations

-/

/-- The kinematics relabelled by the permutation `σ` are on shell for the masses `m` exactly when
the original kinematics are on shell with the mass `m (σ i)` for each particle `i`. -/
lemma perm_smul_isOnShell_iff (σ : Equiv.Perm (Fin 4)) :
    (σ • K).IsOnShell c m ↔ K.IsOnShell c (m ∘ σ) := by
  rw [isOnShell_iff, isOnShell_iff, ← σ.forall_congr_right]
  simp only [perm_smul_momentum_apply, Function.comp_apply]

/-- All inertial observers agree on whether the kinematics are on shell. -/
@[simp]
lemma lorentzGroup_smul_isOnShell_iff (Λ : LorentzGroup d) :
    (Λ • K).IsOnShell c m ↔ K.IsOnShell c m := by
  simp only [isOnShell_iff, lorentzGroup_smul_momentum, minkowskiProduct_invariant]

/-!

## C. The Mandelstam variables

-/

/-- For on-shell kinematics, the Mandelstam variables `s`, `t` and `u` add up to the sum of
`(m i * c)²` over the four particles, with masses `m i` and the speed of light `c`. -/
lemma IsOnShell.sum_mandelstam (hK : K.IsOnShell c m) :
    K.mandelstam 0 1 + K.mandelstam 0 2 + K.mandelstam 0 3 = ∑ i, (m i * c.val) ^ 2 := by
  rw [mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three]
  exact Finset.sum_congr rfl fun i _ => hK.minkowskiProduct_momentum_self i

/-- For on-shell kinematics, the Mandelstam invariant of the particles `i` and `j` determines the
Minkowski product of their four-momenta. -/
lemma IsOnShell.two_mul_minkowskiProduct_momentum (hK : K.IsOnShell c m) (i j : Fin 4) :
    2 * ⟪K.momentum i, K.momentum j⟫ₘ =
      K.mandelstam i j - (m i * c.val) ^ 2 - (m j * c.val) ^ 2 := by
  rw [mandelstam_eq_minkowskiProduct_self_add_two_mul_minkowskiProduct_add_minkowskiProduct_self,
    hK.minkowskiProduct_momentum_self, hK.minkowskiProduct_momentum_self]
  ring

end TwoToTwoKinematics
