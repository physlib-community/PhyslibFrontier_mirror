/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SpeedOfLight
public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
/-!

# The mass shell

## i. Overview

A free particle of mass `m` has a four-momentum `p`. Its time component is `E / c`, the energy
divided by the speed of light. Its spatial part is the momentum. Every observer measures the same
value `⟪p, p⟫ₘ = (m c)²`, and the energy is positive. These four-momenta form the mass shell, one
sheet of a hyperboloid in momentum space. For a massless particle the mass shell is the future
light cone without its tip.

Physlib's Minkowski product is mostly minus, so the mass shell has `⟪p, p⟫ₘ = (m c)²`. The
reference below uses the mostly plus metric, where the same condition reads `p² = -m²`.

The mass shells are the momentum orbits of Wigner's classification of the particles. They are the
first step towards the unitary representations of the Poincaré group. In this module we define the
mass shell and show that orthochronous Lorentz transformations map it to itself. For a positive
mass, the four-momenta on the mass shell are `m c` times the four-velocities. The file
`MassShell/RestMomentum.lean` shows that, for a positive mass, the mass shell is the orbit of the
four-momentum of the particle at rest.

## ii. Key results

- `Lorentz.Vector.massShell` : the four-momenta of a free particle of mass `m` with positive energy.
- `Lorentz.Vector.timeComponent_eq_sqrt_of_mem_massShell` : the energy-momentum relation.
- `Lorentz.Vector.eq_of_mem_massShell_of_spatialPart_eq` : a four-momentum on the mass shell is
  determined by its spatial part.
- `Lorentz.Vector.massShell_zero_eq_futureLightConeBoundary_diff` : the massless mass shell is the
  future light cone without its tip.
- `Lorentz.Vector.lorentzGroup_smul_mem_massShell_iff` : orthochronous Lorentz transformations map
  the mass shell to itself.
- `Lorentz.Vector.inv_smul_mem_velocity_of_mem_massShell` : for a positive mass, the four-momentum
  divided by `m c` is the four-velocity of the particle.

## iii. Table of contents

- A. The mass shell
- B. The energy-momentum relation
- C. Massless particles
- D. Lorentz transformations
- E. Four-velocities

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ} {p q : Vector d}

/-!

## A. The mass shell

-/

/-- The mass shell of a free particle of mass `m`: the four-momenta `p` with `⟪p, p⟫ₘ = (m c)²`
and positive energy. The time component of a four-momentum is the energy divided by the speed of
light `c`. Its spatial part is the momentum.

The mass `m` may be any real number. The set only depends on `(m c)²`, so the masses `m` and `-m`
give the same mass shell. The results on the particle at rest, in `MassShell/RestMomentum.lean`,
therefore assume `0 < m`. -/
def massShell (c : SpeedOfLight) (m : ℝ) : Set (Vector d) :=
  {p | ⟪p, p⟫ₘ = (m * c.val) ^ 2 ∧ 0 < p.timeComponent}

/-- A four-momentum is on the mass shell when `⟪p, p⟫ₘ = (m c)²` and its energy is positive. -/
lemma mem_massShell_iff :
    p ∈ massShell c m ↔ ⟪p, p⟫ₘ = (m * c.val) ^ 2 ∧ 0 < p.timeComponent :=
  Iff.rfl

/-- Every observer measures `(m c)²` for the Minkowski product of a four-momentum on the mass shell
with itself. -/
lemma minkowskiProduct_self_eq_of_mem_massShell (hp : p ∈ massShell c m) :
    ⟪p, p⟫ₘ = (m * c.val) ^ 2 := hp.1

/-- A four-momentum on the mass shell has positive energy. -/
lemma timeComponent_pos_of_mem_massShell (hp : p ∈ massShell c m) : 0 < p.timeComponent := hp.2

/-- A four-momentum on the mass shell is not zero. -/
lemma ne_zero_of_mem_massShell (hp : p ∈ massShell c m) : p ≠ 0 := by
  rintro rfl
  simpa using timeComponent_pos_of_mem_massShell hp

/-- A four-momentum on the mass shell is in the causal future of the origin. -/
lemma causallyFollows_zero_of_mem_massShell (hp : p ∈ massShell c m) : causallyFollows 0 p :=
  causallyFollows_zero_iff.mpr ⟨(minkowskiProduct_self_eq_of_mem_massShell hp).symm ▸ sq_nonneg _,
    (timeComponent_pos_of_mem_massShell hp).le⟩

/-!

## B. The energy-momentum relation

-/

/-- The energy-momentum relation: the time component `E / c` of a four-momentum `p` on the mass
shell is `√((m c)² + ‖p.spatialPart‖²)`. -/
lemma timeComponent_eq_sqrt_of_mem_massShell (hp : p ∈ massShell c m) :
    p.timeComponent = √((m * c.val) ^ 2 + ‖p.spatialPart‖ ^ 2) := by
  rw [← minkowskiProduct_self_eq_of_mem_massShell hp, minkowskiProduct_self_eq_sq_sub,
    sub_add_cancel, Real.sqrt_sq (timeComponent_pos_of_mem_massShell hp).le]

/-- A four-momentum on the mass shell is determined by its spatial part, the momentum. -/
lemma eq_of_mem_massShell_of_spatialPart_eq (hp : p ∈ massShell c m) (hq : q ∈ massShell c m)
    (h : p.spatialPart = q.spatialPart) : p = q := by
  refine sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ?_ ?_)
  · rw [timeComponent_sub, timeComponent_eq_sqrt_of_mem_massShell hp,
      timeComponent_eq_sqrt_of_mem_massShell hq, h, sub_self]
  · rw [spatialPart_sub, h, sub_self]

/-!

## C. Massless particles

-/

/-- The mass shell of a massless particle is the future light cone without its tip. -/
lemma massShell_zero_eq_futureLightConeBoundary_diff :
    massShell (d := d) c 0 = futureLightConeBoundary 0 \ {0} := by
  ext p
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_futureLightConeBoundary_zero_iff, mem_massShell_iff,
    zero_mul, zero_pow two_ne_zero]
  refine ⟨fun h => ⟨⟨h.1, h.2.le⟩, ne_zero_of_mem_massShell (m := 0) (c := c) (by
    rwa [mem_massShell_iff, zero_mul, zero_pow two_ne_zero])⟩, fun h => ⟨h.1.1, ?_⟩⟩
  exact timeComponent_pos_of_mem_futureLightConeBoundary
    (mem_futureLightConeBoundary_zero_iff.mpr h.1) h.2

/-!

## D. Lorentz transformations

-/

/-- An orthochronous Lorentz transformation maps the mass shell to itself: every inertial observer
whose clocks run forward sees a particle of the same mass with positive energy. -/
lemma lorentzGroup_smul_mem_massShell {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ)
    (hp : p ∈ massShell c m) : Λ • p ∈ massShell c m := by
  have h := causallyFollows_lorentzGroup_smul hΛ (causallyFollows_zero_of_mem_massShell hp)
  rw [smul_zero, causallyFollows_zero_iff] at h
  have hself : ⟪Λ • p, Λ • p⟫ₘ = (m * c.val) ^ 2 := by
    rw [minkowskiProduct_invariant, minkowskiProduct_self_eq_of_mem_massShell hp]
  refine ⟨hself, h.2.lt_of_ne' fun h0 => ne_zero_of_mem_massShell hp ?_⟩
  have hs : (Λ • p).spatialPart = 0 := by
    have hsq := sq_nonneg (m * c.val)
    rw [← hself, minkowskiProduct_self_eq_sq_sub, h0] at hsq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Λ • p).spatialPart])
  simpa [smul_zero] using congrArg (Λ⁻¹ • ·) (eq_zero_of_timeComponent_of_spatialPart h0 hs)

/-- An orthochronous Lorentz transformation maps a four-momentum to the mass shell if and only if
the four-momentum is on the mass shell. -/
lemma lorentzGroup_smul_mem_massShell_iff {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) : Λ • p ∈ massShell c m ↔ p ∈ massShell c m := by
  refine ⟨fun h => ?_, lorentzGroup_smul_mem_massShell hΛ⟩
  simpa using lorentzGroup_smul_mem_massShell (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ) h

/-!

## E. Four-velocities

-/

/-- A particle of positive mass moving with the four-velocity `u` has four-momentum `m c u` on the
mass shell. -/
lemma smul_velocity_mem_massShell (hm : 0 < m) (u : Velocity d) :
    (m * c.val) • u.1 ∈ massShell c m := by
  refine ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self, Velocity.minkowskiProduct_self_eq_one, mul_one]
  · rw [timeComponent_smul]
    exact mul_pos (mul_pos hm c.pos) (Velocity.timeComponent_pos u)

/-- For a positive mass, the four-momentum divided by `m c` is the four-velocity of the particle. -/
lemma inv_smul_mem_velocity_of_mem_massShell (hm : 0 < m) (hp : p ∈ massShell c m) :
    (m * c.val)⁻¹ • p ∈ Velocity d := by
  have hmc : 0 < m * c.val := mul_pos hm c.pos
  refine ⟨?_, ?_⟩
  · rw [minkowskiProduct_smul_self, minkowskiProduct_self_eq_of_mem_massShell hp, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hmc.ne')]
  · rw [timeComponent_smul]
    exact mul_pos (inv_pos.mpr hmc) (timeComponent_pos_of_mem_massShell hp)

end Vector

end Lorentz
