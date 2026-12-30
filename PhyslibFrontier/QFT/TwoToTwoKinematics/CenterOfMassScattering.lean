/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.PhysicalRegion
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.CenterOfMassMomentum
/-!

# Two-particle scattering in the centre-of-mass frame

## i. Overview

Two back-to-back pairs with the same total energy give a conserved scattering configuration.
The incoming and outgoing axes can be chosen independently.

## ii. Key results

- `TwoToTwoKinematics.centerOfMassScattering_mem_physicalRegion` : the centre-of-mass
  construction realises physical scattering at and above both thresholds.
## iii. Table of contents

- A. Scattering in the centre-of-mass frame

## iv. References

* M. Tanabashi et al. (Particle Data Group), Review of Particle Physics (2018), “Kinematics”,
  [p. 1](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=1)
  (invariant mass and centre-of-mass energy) and
  [§47.4.2, Two-body decays](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=3),
  equations (47.16) and (47.17) (energy and momentum of each particle in the pair's rest frame).
  [ref: ParticleDataGroup:2018ovx]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.Vector

variable {d : ℕ} {c : SpeedOfLight} {m : Fin 4 → ℝ} {w : ℝ}

/-!

## A. Scattering in the centre-of-mass frame

-/

/-- Centre-of-mass scattering with incoming axis `i`, outgoing axis `j` and masses `m`.
The total energy divided by the speed of light `c` is `w`. Both pairs must be at or above
threshold for this construction to describe physical scattering.
Each pair uses the Particle Data Group's two-body decay formulas with the same total
rest-frame energy [ref: ParticleDataGroup:2018ovx]. -/
noncomputable def centerOfMassScattering (i j : Fin d) (c : SpeedOfLight) (m : Fin 4 → ℝ)
    (w : ℝ) : TwoToTwoKinematics (Vector d) :=
  let P : Vector d := w • basis (Sum.inl 0)
  let p := centerOfMassMomentum i c (m 0) (m 1) w
  let q := centerOfMassMomentum j c (m 2) (m 3) w
  ofIncomingOutgoing p (P - p) q (P - q) (by rw [add_sub_cancel, add_sub_cancel])

/-- The total incoming four-momentum in the centre-of-mass frame is purely temporal. -/
lemma centerOfMassScattering_momentum_zero_add_momentum_one (i j : Fin d) (c : SpeedOfLight)
    (m : Fin 4 → ℝ) (w : ℝ) :
    (centerOfMassScattering i j c m w).momentum 0 +
      (centerOfMassScattering i j c m w).momentum 1 = w • basis (Sum.inl 0) := by
  simp [centerOfMassScattering]

/-- The incoming Mandelstam invariant is the square of the centre-of-mass energy divided
by the square of the speed of light (Particle Data Group, “Kinematics”, p. 1,
[ref: ParticleDataGroup:2018ovx]). -/
lemma centerOfMassScattering_mandelstam_zero_one (i j : Fin d) (c : SpeedOfLight)
    (m : Fin 4 → ℝ) (w : ℝ) : (centerOfMassScattering i j c m w).mandelstam 0 1 = w ^ 2 := by
  rw [mandelstam_eq_minkowskiProduct, centerOfMassScattering_momentum_zero_add_momentum_one,
    minkowskiProduct_smul_self]
  simp

/-- For positive masses the centre-of-mass construction gives physical scattering whenever
both pairs are at or above threshold. -/
lemma centerOfMassScattering_mem_physicalRegion (i j : Fin d) (hm : ∀ k, 0 < m k)
    (hin : (m 0 + m 1) * c.val ≤ w) (hout : (m 2 + m 3) * c.val ≤ w) :
    centerOfMassScattering i j c m w ∈ physicalRegion c m 0 1 := by
  rw [centerOfMassScattering, ofIncomingOutgoing_mem_physicalRegion_iff]
  exact ⟨centerOfMassMomentum_mem_massShell i (hm 0) (hm 1) hin,
    sub_centerOfMassMomentum_mem_massShell i (hm 0) (hm 1) hin,
    centerOfMassMomentum_mem_massShell j (hm 2) (hm 3) hout,
    sub_centerOfMassMomentum_mem_massShell j (hm 2) (hm 3) hout⟩

end TwoToTwoKinematics
