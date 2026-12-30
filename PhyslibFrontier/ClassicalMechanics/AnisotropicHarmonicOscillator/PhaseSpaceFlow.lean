/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.Basic
public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.NormalCoordinates
public import PhyslibFrontier.SpaceAndTime.Space.FreeEvolution
/-!

# The phase-space flow of the anisotropic harmonic oscillator

## i. Overview

The motion of an anisotropic harmonic oscillator in `d` dimensions carries each point of phase space
along an ellipse in each position-momentum plane. The motion is linear, so the flow after a time `t`
is a linear map of phase space.

We write a phase-space vector as `ξ = (a, b)` in `Space d × Space d`. The point with momentum `p`
and position `q` is `ξ = (p, -q)`. With this convention the value at that point of the linear
observable `⟪x.1, q⟫ + ⟪x.2, p⟫` is `Π(ξ, x)`, where `Π` is `Space.symplecticForm`.

Let `m` be the mass of the particle and `k_i` the spring constant of the axis `i`, which has the
angular frequency `ω_i = √(k_i/m)`. Along this axis the flow is
- `a_i ↦ cos(ω_i t) a_i + m ω_i sin(ω_i t) b_i`,
- `b_i ↦ cos(ω_i t) b_i - sin(ω_i t) a_i / (m ω_i)`.

On each axis it is Physlib's solution of the one-dimensional oscillator with the same initial
position and momentum. The flow preserves the symplectic form. In normal coordinates it is a
rotation on each axis.

The quantum oscillator with the same mass and springs is studied in
`PhyslibFrontier/QuantumMechanics/HarmonicOscillator/QuantumEvolution.lean`.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.phaseSpaceFlow` : the flow after a time `t`.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.phaseSpaceFlow_add` : flowing for a time `t`
  and then for a time `s` is flowing for the time `s + t`.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.symplecticForm_phaseSpaceFlow` : the flow
  preserves the symplectic form.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.neg_phaseSpaceFlow_snd_apply_eq_trajectory` :
  the positions of the flow are Physlib's trajectories.
- `ClassicalMechanics.AnisotropicHarmonicOscillator`
  `.phaseSpaceFlow_fst_apply_eq_mul_trajectory_deriv` : the momenta of the flow are the mass times
  the velocities of these trajectories.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.normalCoordinates_phaseSpaceFlow` : in normal
  coordinates the flow is the rotation `Space.freeEvolution`.

## iii. Table of contents

- A. The flow
- B. The symplectic form
- C. The trajectories
- D. Normal coordinates

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., section 38 (the phase flow of
  a Hamiltonian system preserves the symplectic structure) and section 23 (linear oscillations).
  [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open Real Space Time

variable {d : ℕ} (S : AnisotropicHarmonicOscillator (Fin d))

/-!

## A. The flow

-/

/-- The flow of the anisotropic harmonic oscillator on phase space after a time `t`. It carries the
vector `(p, -q)` of the initial momentum `p` and position `q` to the vector of the momentum and
position at the time `t`. -/
noncomputable def phaseSpaceFlow (t : Time) : (Space d × Space d) ≃ₗ[ℝ] (Space d × Space d) where
  toFun ξ :=
    (⟨fun i => cos ((S.axisOscillator i).ω * t.val) * ξ.1 i +
        S.m * (S.axisOscillator i).ω * sin ((S.axisOscillator i).ω * t.val) * ξ.2 i⟩,
      ⟨fun i => cos ((S.axisOscillator i).ω * t.val) * ξ.2 i -
        sin ((S.axisOscillator i).ω * t.val) * ξ.1 i / (S.m * (S.axisOscillator i).ω)⟩)
  invFun ξ :=
    (⟨fun i => cos ((S.axisOscillator i).ω * t.val) * ξ.1 i -
        S.m * (S.axisOscillator i).ω * sin ((S.axisOscillator i).ω * t.val) * ξ.2 i⟩,
      ⟨fun i => cos ((S.axisOscillator i).ω * t.val) * ξ.2 i +
        sin ((S.axisOscillator i).ω * t.val) * ξ.1 i / (S.m * (S.axisOscillator i).ω)⟩)
  map_add' ξ ζ := by
    ext i <;> simp [Space.add_apply] <;> ring
  map_smul' c ξ := by
    ext i <;> simp [Space.smul_apply] <;> ring
  left_inv ξ := by
    have hm := S.m_ne_zero
    ext i <;> have hω := (S.axisOscillator i).ω_ne_zero <;> simp only <;> field_simp
    · linear_combination ξ.1 i * sin_sq_add_cos_sq ((S.axisOscillator i).ω * t.val)
    · linear_combination ξ.2 i * S.m * (S.axisOscillator i).ω *
        sin_sq_add_cos_sq ((S.axisOscillator i).ω * t.val)
  right_inv ξ := by
    have hm := S.m_ne_zero
    ext i <;> have hω := (S.axisOscillator i).ω_ne_zero <;> simp only <;> field_simp
    · linear_combination ξ.1 i * sin_sq_add_cos_sq ((S.axisOscillator i).ω * t.val)
    · linear_combination ξ.2 i * S.m * (S.axisOscillator i).ω *
        sin_sq_add_cos_sq ((S.axisOscillator i).ω * t.val)

/-- The first component of the flow along the axis `i`, the momentum of that axis. -/
lemma phaseSpaceFlow_apply_fst (t : Time) (ξ : Space d × Space d) (i : Fin d) :
    (S.phaseSpaceFlow t ξ).1 i = cos ((S.axisOscillator i).ω * t.val) * ξ.1 i +
      S.m * (S.axisOscillator i).ω * sin ((S.axisOscillator i).ω * t.val) * ξ.2 i := rfl

/-- The second component of the flow along the axis `i`, minus the position of that axis. -/
lemma phaseSpaceFlow_apply_snd (t : Time) (ξ : Space d × Space d) (i : Fin d) :
    (S.phaseSpaceFlow t ξ).2 i = cos ((S.axisOscillator i).ω * t.val) * ξ.2 i -
      sin ((S.axisOscillator i).ω * t.val) * ξ.1 i / (S.m * (S.axisOscillator i).ω) := rfl

/-- Flowing for no time leaves every phase-space point where it is. -/
@[simp]
lemma phaseSpaceFlow_zero (ξ : Space d × Space d) : S.phaseSpaceFlow 0 ξ = ξ := by
  ext i <;> simp [phaseSpaceFlow_apply_fst, phaseSpaceFlow_apply_snd, Time.zero_val]

/-- Flowing for a time `t` and then for a time `s` is the same as flowing for the time `s + t`. -/
lemma phaseSpaceFlow_add (s t : Time) (ξ : Space d × Space d) :
    S.phaseSpaceFlow (s + t) ξ = S.phaseSpaceFlow s (S.phaseSpaceFlow t ξ) := by
  have hm := S.m_ne_zero
  ext i <;> have hω := (S.axisOscillator i).ω_ne_zero <;>
    simp only [phaseSpaceFlow_apply_fst, phaseSpaceFlow_apply_snd, Time.add_val, mul_add, cos_add,
      sin_add] <;>
    field_simp <;> ring

/-!

## B. The symplectic form

-/

/-- The flow of the oscillator preserves the symplectic form of phase space. -/
lemma symplecticForm_phaseSpaceFlow (t : Time) (ξ ζ : Space d × Space d) :
    symplecticForm d (S.phaseSpaceFlow t ξ) (S.phaseSpaceFlow t ζ) = symplecticForm d ξ ζ := by
  have hm := S.m_ne_zero
  simp only [symplecticForm_apply, Space.inner_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hω := (S.axisOscillator i).ω_ne_zero
  simp only [phaseSpaceFlow_apply_fst, phaseSpaceFlow_apply_snd]
  field_simp
  linear_combination (ξ.1 i * ζ.2 i - ξ.2 i * ζ.1 i) * S.m * (S.axisOscillator i).ω *
    sin_sq_add_cos_sq ((S.axisOscillator i).ω * t.val)

/-- Moving the oscillator's phase-space point forward in a symplectic pairing is equivalent
to moving the observable's label backward. -/
lemma symplecticForm_phaseSpaceFlow_right (t : Time) (ξ x : Space d × Space d) :
    Space.symplecticForm d ξ (S.phaseSpaceFlow (-t) x) =
      Space.symplecticForm d (S.phaseSpaceFlow t ξ) x := by
  rw [← S.symplecticForm_phaseSpaceFlow t ξ (S.phaseSpaceFlow (-t) x),
    ← S.phaseSpaceFlow_add, add_neg_cancel, S.phaseSpaceFlow_zero]

/-!

## C. The trajectories

-/

/-- Let `p` and `q` be the initial momentum and position, and `S.m` the mass. Along the axis `i`,
minus the second component of the flow of `(p, -q)` is the position of Physlib's one-dimensional
trajectory with initial position `q i` and initial velocity `p i / S.m`. -/
lemma neg_phaseSpaceFlow_snd_apply_eq_trajectory (p q : Space d) (t : Time) (i : Fin d) :
    -(S.phaseSpaceFlow t (p, -q)).2 i =
      (⟨EuclideanSpace.single 0 (q i), EuclideanSpace.single 0 (p i / S.m)⟩ :
        HarmonicOscillator.InitialConditions).trajectory (S.axisOscillator i) t 0 := by
  have hm := S.m_ne_zero
  have hω := (S.axisOscillator i).ω_ne_zero
  simp [phaseSpaceFlow_apply_snd, HarmonicOscillator.InitialConditions.trajectory_eq]
  field_simp
  ring

/-- Let `p` and `q` be the initial momentum and position. Along the axis `i`, the momentum in the
flow of `(p, -q)` is the mass `S.m` times the velocity of Physlib's one-dimensional trajectory with
initial position `q i` and initial velocity `p i / S.m`. -/
lemma phaseSpaceFlow_fst_apply_eq_mul_trajectory_deriv (p q : Space d) (t : Time) (i : Fin d) :
    (S.phaseSpaceFlow t (p, -q)).1 i =
      S.m * ∂ₜ ((⟨EuclideanSpace.single 0 (q i), EuclideanSpace.single 0 (p i / S.m)⟩ :
        HarmonicOscillator.InitialConditions).trajectory (S.axisOscillator i)) t 0 := by
  have hm := S.m_ne_zero
  simp [phaseSpaceFlow_apply_fst, HarmonicOscillator.InitialConditions.trajectory_velocity]
  field_simp
  ring

/-!

## D. Normal coordinates

-/

/-- In normal coordinates the classical flow for the time `t` is the free evolution of phase-space
vectors for the time `-t`, with the angular frequencies of the axes. The time is reversed because a
phase-space vector here is a point moved by the flow, not the label of an observable evolved in the
Heisenberg picture. -/
lemma normalCoordinates_phaseSpaceFlow (t : Time) (x : Space d × Space d) :
    S.normalCoordinates (S.phaseSpaceFlow t x) =
      freeEvolution (fun i => (S.axisOscillator i).ω) (-t.val) (S.normalCoordinates x) := by
  have hm := S.m_ne_zero
  ext i <;> have hω := (S.axisOscillator i).ω_ne_zero <;>
    have h0 := S.sqrt_m_mul_axisOscillator_ω_ne_zero i <;>
    simp only [normalCoordinates_apply_fst, normalCoordinates_apply_snd, freeEvolution_apply_fst,
      freeEvolution_apply_snd, phaseSpaceFlow_apply_fst, phaseSpaceFlow_apply_snd, neg_mul,
      mul_neg, cos_neg, sin_neg] <;>
    field_simp
  · rw [sq_sqrt (mul_pos (S.axisOscillator i).ω_pos S.m_pos).le]
    ring
  · rw [sq_sqrt (mul_pos S.m_pos (S.axisOscillator i).ω_pos).le]
    ring

/-- Each phase-space point follows a continuous trajectory under the oscillator flow. -/
lemma continuous_phaseSpaceFlow (x : Space d × Space d) :
    Continuous fun t => S.phaseSpaceFlow t x := by
  have ht : Continuous Time.val := Time.toRealCLM.continuous
  refine (S.normalCoordinates.symm.toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_freeEvolution (fun i => (S.axisOscillator i).ω) (S.normalCoordinates x)).comp
      ht.neg)).congr fun t => ?_
  simp only [Function.comp_apply, Pi.neg_apply, LinearEquiv.coe_toLinearMap,
    ← S.normalCoordinates_phaseSpaceFlow, LinearEquiv.symm_apply_apply]

end ClassicalMechanics.AnisotropicHarmonicOscillator
