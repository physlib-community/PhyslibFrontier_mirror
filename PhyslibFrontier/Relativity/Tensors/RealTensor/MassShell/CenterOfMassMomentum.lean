/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Basic
/-!

# Two particles in the centre-of-mass frame

## i. Overview

At fixed total energy the two energies are determined by the masses. The particles have
opposite spatial momenta. We construct the first four-momentum along a chosen axis and obtain
the second by subtraction from the total. This construction includes the production threshold,
where both particles are at rest. Energies throughout are divided by the speed of light.

## ii. Key results

- `Lorentz.Vector.centerOfMassMomentum_mem_massShell` : the first particle is on shell.
- `Lorentz.Vector.sub_centerOfMassMomentum_mem_massShell` : the remaining momentum is on shell.

## iii. Table of contents

- A. Centre-of-mass momentum and energy sharing
- B. Four-momenta on the two mass shells

## iv. References

* M. Tanabashi et al. (Particle Data Group),
  Review of Particle Physics (2018), “Kinematics”,
  [§47.4.2, Two-body decays](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=3),
  equations (47.16) and (47.17). [ref: ParticleDataGroup:2018ovx]

The rest frame of the decaying particle is the centre-of-mass frame of the pair.
In the Particle Data Group formulas with `c = 1`, the parent mass corresponds to `w`.
Here the time component is energy divided by `c`, so the daughter masses enter the
formulas as `m * c.val` and `n * c.val`.

-/

@[expose] public section

namespace Lorentz.Vector

noncomputable section

variable {d : ℕ} {c : SpeedOfLight} {m n w : ℝ}

/-!

## A. Centre-of-mass momentum and energy sharing

-/

/-- The time component of the first four-momentum for masses `m` and `n` and total
centre-of-mass energy `w * c.val`. This is the first daughter's energy in the Particle
Data Group two-body decay formula divided by the speed of light [ref: ParticleDataGroup:2018ovx]. -/
def centerOfMassTimeComponent (c : SpeedOfLight) (m n w : ℝ) : ℝ :=
  (w ^ 2 + (m * c.val) ^ 2 - (n * c.val) ^ 2) / (2 * w)

/-- The first four-momentum of a pair of masses `m` and `n` in their centre-of-mass frame,
with spatial momentum along axis `i`. The total energy divided by the speed of light `c` is
`w`. The physical domain is at or above the two-particle threshold.
The momentum magnitude follows the Particle Data Group two-body decay kinematics
[ref: ParticleDataGroup:2018ovx]. -/
def centerOfMassMomentum (i : Fin d) (c : SpeedOfLight) (m n w : ℝ) : Vector d :=
  centerOfMassTimeComponent c m n w • basis (Sum.inl 0) +
    √(centerOfMassTimeComponent c m n w ^ 2 - (m * c.val) ^ 2) • basis (Sum.inr i)

/-- The two particles share the total centre-of-mass energy. -/
lemma centerOfMassTimeComponent_add_of_ne_zero (c : SpeedOfLight) (m n : ℝ) (hw : w ≠ 0) :
    centerOfMassTimeComponent c m n w + centerOfMassTimeComponent c n m w = w := by
  simp only [centerOfMassTimeComponent]
  field_simp
  ring

/-- Two particles of the same mass share the total centre-of-mass energy equally. -/
lemma centerOfMassTimeComponent_self (c : SpeedOfLight) (m : ℝ) (hw : w ≠ 0) :
    centerOfMassTimeComponent c m m w = w / 2 := by
  simp only [centerOfMassTimeComponent]
  field_simp
  ring

/-- At or above threshold each particle has at least its rest energy. -/
lemma mul_le_centerOfMassTimeComponent (hm : 0 < m) (hn : 0 < n)
    (hw : (m + n) * c.val ≤ w) : m * c.val ≤ centerOfMassTimeComponent c m n w := by
  have hw' := (mul_pos (add_pos hm hn) c.pos).trans_le hw
  rw [centerOfMassTimeComponent, le_div_iff₀ (by positivity)]
  have h : n * c.val ≤ w - m * c.val := by linarith
  nlinarith [pow_le_pow_left₀ (mul_pos hn c.pos).le h 2]

/-- In the centre-of-mass frame the particles have equal squared spatial momenta
(Particle Data Group, “Two-body decays” [ref: ParticleDataGroup:2018ovx]). -/
lemma centerOfMassTimeComponent_sq_sub_eq (c : SpeedOfLight) (m n : ℝ) (hw : w ≠ 0) :
    centerOfMassTimeComponent c m n w ^ 2 - (m * c.val) ^ 2 =
      centerOfMassTimeComponent c n m w ^ 2 - (n * c.val) ^ 2 := by
  simp only [centerOfMassTimeComponent]
  field_simp
  ring

/-!

## B. Four-momenta on the two mass shells

-/

lemma timeComponent_centerOfMassMomentum (i : Fin d) (c : SpeedOfLight) (m n w : ℝ) :
    (centerOfMassMomentum i c m n w).timeComponent = centerOfMassTimeComponent c m n w := by
  simp [centerOfMassMomentum, timeComponent]

/-- In the centre-of-mass frame of two particles whose first momentum is chosen along the axis
`i`, the first particle's momentum along `i` is the magnitude given by the two-body decay
formula. -/
lemma centerOfMassMomentum_apply_inr_self (i : Fin d) (c : SpeedOfLight) (m n w : ℝ) :
    centerOfMassMomentum i c m n w (Sum.inr i) =
      √(centerOfMassTimeComponent c m n w ^ 2 - (m * c.val) ^ 2) := by
  simp [centerOfMassMomentum]

/-- In the centre-of-mass frame of two particles whose first momentum is chosen along the axis
`i`, the first particle has no momentum along any other axis. -/
lemma centerOfMassMomentum_apply_inr_of_ne {i j : Fin d} (h : i ≠ j) (c : SpeedOfLight)
    (m n w : ℝ) : centerOfMassMomentum i c m n w (Sum.inr j) = 0 := by
  simp [centerOfMassMomentum, h]

lemma minkowskiProduct_centerOfMassMomentum_self (i : Fin d) (hm : 0 < m) (hn : 0 < n)
    (hw : (m + n) * c.val ≤ w) :
    ⟪centerOfMassMomentum i c m n w, centerOfMassMomentum i c m n w⟫ₘ = (m * c.val) ^ 2 := by
  have h := pow_le_pow_left₀ (mul_pos hm c.pos).le (mul_le_centerOfMassTimeComponent hm hn hw) 2
  rw [centerOfMassMomentum, minkowskiProduct_add_self, minkowskiProduct_smul_self,
    minkowskiProduct_smul_self, Real.sq_sqrt (sub_nonneg.mpr h)]
  simp [map_smul, _root_.smul_apply]

/-- The first centre-of-mass momentum lies on the positive-energy mass shell from threshold
onwards. -/
lemma centerOfMassMomentum_mem_massShell (i : Fin d) (hm : 0 < m) (hn : 0 < n)
    (hw : (m + n) * c.val ≤ w) : centerOfMassMomentum i c m n w ∈ massShell c m := by
  refine ⟨minkowskiProduct_centerOfMassMomentum_self i hm hn hw, ?_⟩
  rw [timeComponent_centerOfMassMomentum]
  exact (mul_pos hm c.pos).trans_le (mul_le_centerOfMassTimeComponent hm hn hw)

/-- The total four-momentum minus the first particle's four-momentum lies on the second
particle's positive-energy mass shell from threshold onwards. -/
lemma sub_centerOfMassMomentum_mem_massShell (i : Fin d) (hm : 0 < m) (hn : 0 < n)
    (hw : (m + n) * c.val ≤ w) :
    w • basis (Sum.inl 0) - centerOfMassMomentum i c m n w ∈ massShell c n := by
  have hw' := (mul_pos (add_pos hm hn) c.pos).trans_le hw
  have he := centerOfMassTimeComponent_add_of_ne_zero c m n hw'.ne'
  have h := centerOfMassMomentum_mem_massShell i hn hm (by rwa [_root_.add_comm n m] :
    (n + m) * c.val ≤ w)
  rw [mem_massShell_iff, timeComponent_centerOfMassMomentum] at h
  rw [mem_massShell_iff, timeComponent_sub, timeComponent_centerOfMassMomentum]
  constructor
  · rw [centerOfMassMomentum, centerOfMassTimeComponent_sq_sub_eq c m n hw'.ne',
      ← sub_sub, ← sub_smul, show w - centerOfMassTimeComponent c m n w =
        centerOfMassTimeComponent c n m w by linarith]
    simpa [centerOfMassMomentum, _root_.sub_eq_add_neg, minkowskiProduct_add_self,
      map_smul, _root_.smul_apply, minkowskiProduct_basis_left] using h.1
  · simp [timeComponent]
    linarith [h.2]

end

end Lorentz.Vector
