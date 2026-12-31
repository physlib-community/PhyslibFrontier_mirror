/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.CenterOfMassScattering
/-!

# The range of the centre-of-mass energy in two-particle scattering

## i. Overview

For positive masses, the production thresholds for the incoming and outgoing pairs together
are necessary and sufficient for a given value of the channel invariant. We realise every
allowed value by putting both pairs in the same centre-of-mass frame. One spatial dimension
suffices. The incoming and outgoing axes can be chosen independently.

Relabelling gives the result for all three channels. This identifies the projection of each
physical region onto its own energy variable, not the joint range of two Mandelstam variables.

## ii. Key results

- `TwoToTwoKinematics.image_mandelstam_physicalRegion_perm` : the exact range of the
  channel invariant for any labelling of the particles.

## iii. Table of contents

- A. The range in the direct channel
- B. Relabelling the channels

## iv. References

* M. Tanabashi et al. (Particle Data Group), Review of Particle Physics (2018), “Kinematics”,
  [p. 1](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=1)
  (invariant mass) and
  [§47.4.2](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=3),
  equations (47.16) and (47.17) (two-body rest-frame energy and momentum).
  [ref: ParticleDataGroup:2018ovx]

The two-body momentum vanishes at the production threshold. Here we apply the two-body
formulas separately to the incoming and outgoing pairs to obtain the exact range in any
positive spatial dimension.

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector

variable {d : ℕ} {c : SpeedOfLight} {m : Fin 4 → ℝ}

/-!

## A. The range in the direct channel

-/

/-- For positive masses the physical range of the Mandelstam variable `s` starts at the
larger of the incoming and outgoing thresholds (for the two-body momentum see
[ref: ParticleDataGroup:2018ovx], “Kinematics”, eq. (47.17)). -/
lemma image_mandelstam_physicalRegion_zero_one [NeZero d] (c : SpeedOfLight)
    (hm : ∀ k, 0 < m k) :
    (fun K : TwoToTwoKinematics (Vector d) => K.mandelstam 0 1) '' physicalRegion c m 0 1 =
      Set.Ici (max (((m 0 + m 1) * c.val) ^ 2) (((m 2 + m 3) * c.val) ^ 2)) := by
  ext s
  rw [Set.mem_Ici, max_le_iff]
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨sq_add_mul_le_mandelstam_of_mem_physicalRegion hK, ?_⟩
    dsimp only
    rw [mandelstam_zero_one_eq_mandelstam_two_three]
    exact sq_add_mul_le_mandelstam_of_mem_physicalRegion_of_ne hK (by decide) (by decide)
      (by decide) (by decide)
  · rintro ⟨hin, hout⟩
    refine ⟨centerOfMassScattering (0 : Fin d) 0 c m √s,
      centerOfMassScattering_mem_physicalRegion _ _ hm (Real.le_sqrt_of_sq_le hin)
        (Real.le_sqrt_of_sq_le hout), ?_⟩
    exact (centerOfMassScattering_mandelstam_zero_one _ _ _ _ _).trans
      (Real.sq_sqrt ((sq_nonneg _).trans hin))

/-!

## B. Relabelling the channels

-/

/-- Relabelling the particles and their masses preserves the range of the channel invariant. -/
lemma image_mandelstam_physicalRegion_perm_eq (c : SpeedOfLight) (m : Fin 4 → ℝ)
    (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (fun K : TwoToTwoKinematics (Vector d) => K.mandelstam (σ i) (σ j)) ''
      physicalRegion c m (σ i) (σ j) =
    (fun K : TwoToTwoKinematics (Vector d) => K.mandelstam i j) ''
      physicalRegion c (m ∘ σ) i j := by
  ext s
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨σ⁻¹ • K, (perm_smul_mem_physicalRegion_iff σ).mp (by simpa using hK), ?_⟩
    simpa using (perm_smul_mandelstam_apply (σ⁻¹ • K) σ i j).symm
  · rintro ⟨K, hK, rfl⟩
    exact ⟨σ • K, (perm_smul_mem_physicalRegion_iff σ).mpr hK,
      perm_smul_mandelstam_apply K σ i j⟩

/-- For positive masses each channel invariant takes every value from the larger of its two
thresholds upwards and no other values (for the two-body momentum see
[ref: ParticleDataGroup:2018ovx], “Kinematics”, eq. (47.17)). -/
lemma image_mandelstam_physicalRegion_perm [NeZero d] (c : SpeedOfLight)
    (hm : ∀ k, 0 < m k) (σ : Equiv.Perm (Fin 4)) :
    (fun K : TwoToTwoKinematics (Vector d) => K.mandelstam (σ 0) (σ 1)) ''
      physicalRegion c m (σ 0) (σ 1) =
      Set.Ici (max (((m (σ 0) + m (σ 1)) * c.val) ^ 2)
        (((m (σ 2) + m (σ 3)) * c.val) ^ 2)) := by
  rw [image_mandelstam_physicalRegion_perm_eq]
  exact image_mandelstam_physicalRegion_zero_one c (m := m ∘ σ) (fun k => hm (σ k))

end TwoToTwoKinematics
