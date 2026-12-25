/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.Basic
/-!

# The helicity phase of the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number
(`Lorentz.Vector.mem_comap_stabilizer_masslessMomentum_iff_exists_eq`). This is the double cover
of the Euclidean group `ISO(2)` of the plane. The diagonal matrices with `w = exp(i θ / 2)` lift
the rotations by the angle `θ` about the direction of motion. The matrices with `w = 1` lift the
null rotations. These play the role of the translations of the plane.

In this module we define the helicity phase, the map sending a little-group element to its phase
`w`. It is a group homomorphism onto the unit circle, and its kernel is the null rotations. So
every little-group element is a lifted rotation about the direction of motion combined with a
null rotation, and only the rotation part changes the phase `w`.

This is the first step of Wigner's classification of massless particles. In a unitary
irreducible representation of the little group, either the null rotations act trivially, or they
do not. In the first case the representation depends only on the helicity phase. For a
continuous representation it is then a character `w ↦ w ^ n` of the circle, for an integer `n`.
A rotation by the angle `θ` about the direction of motion multiplies the state by
`exp(i n θ / 2)`. A state of helicity `λ` picks up `exp(-i λ θ)`, so this is a particle of
helicity `-n / 2`, such as the photon with `n = ± 2`. A rotation by `2 π` gives `w = -1`, so
half-integer helicities need the double cover. The second case gives the continuous-spin
particles, also called infinite-spin particles.

## ii. Key results

- `Lorentz.Vector.helicityPhase` : the phase of a little-group element, as a group homomorphism
  to the unit circle.
- `Lorentz.Vector.conj_helicityPhase_mul_helicityPhase` : the helicity phase has unit modulus.
- `Lorentz.Vector.helicityPhase_eq_one_iff` : its kernel is the null rotations.
- `Lorentz.Vector.helicityPhase_surjective` : every phase comes from a lifted rotation about the
  direction of motion.
- `Lorentz.Vector.continuous_helicityPhase` : the helicity phase depends continuously on the
  little-group element.

## iii. Table of contents

- A. The helicity phase
- B. Independence of units

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the massless little group as the Euclidean group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The helicity phase

-/

/-- The helicity phase of an element of the massless little group in `SL(2, ℂ)`. The momentum is
that of a massless particle of nonzero energy `E` along the z axis, with `c` the speed of light.
The little-group element is `!![star w, 0; z, w]`, with `‖w‖ = 1` and `z` any complex number.
Its helicity phase is `w`, the bottom-right entry. It is a group homomorphism to the unit
circle. Massless particles of definite helicity are the representations of the little group
that depend only on this phase. -/
noncomputable def helicityPhase (c : SpeedOfLight) (hE : E ≠ 0) :
    (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup →* Circle where
  toFun A := ⟨A.1.1 1 1, mem_sphere_zero_iff_norm.2
    ((mem_comap_stabilizer_masslessMomentum_iff hE A.1).mp A.2).2⟩
  map_one' := Circle.ext (by simp)
  map_mul' A B := Circle.ext
    (mul_apply_one_one_of_mem_comap_stabilizer_masslessMomentum hE A.1 B.2)

/-- The helicity phase is the bottom-right entry of the little-group element. -/
@[simp]
lemma helicityPhase_apply (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    (helicityPhase c hE A : ℂ) = A.1.1 1 1 := rfl

/-- The helicity phase has unit modulus: its complex conjugate times itself is one. So the
diagonal matrix `!![star w, 0; 0, w]` of a helicity phase `w` has determinant one. -/
lemma conj_helicityPhase_mul_helicityPhase (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    starRingEnd ℂ (helicityPhase c hE A : ℂ) * (helicityPhase c hE A : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- The helicity phase depends continuously on the little-group element. -/
lemma continuous_helicityPhase (hE : E ≠ 0) : Continuous (helicityPhase c hE) := by
  have h : Continuous fun A : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup =>
      (helicityPhase c hE A : ℂ) := by
    simp only [helicityPhase_apply]
    fun_prop
  exact continuous_induced_rng.2 h

/-- The little-group elements with trivial helicity phase are exactly the null rotations
`!![1, 0; z, 1]`, for a complex number `z`. They play the role of the translations of the
Euclidean group `ISO(2)`. For a particle of definite helicity they act trivially. -/
lemma helicityPhase_eq_one_iff (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    helicityPhase c hE A = 1 ↔ ∃ z : ℂ, A.1.1 = !![1, 0; z, 1] := by
  obtain ⟨w, z, hw, h⟩ := (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A.1).mp A.2
  rw [← Circle.coe_eq_one, helicityPhase_apply, h]
  constructor
  · intro h1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    exact ⟨z, by simp [h1]⟩
  · rintro ⟨z', hz'⟩
    simpa using congrFun (congrFun hz' 1) 1

/-- Every phase `w` on the unit circle is the helicity phase of a little-group element, the
diagonal matrix `!![star w, 0; 0, w]`. For `w = exp(i θ / 2)` this lifts the rotation by the
angle `θ` about the direction of motion. -/
lemma helicityPhase_surjective (hE : E ≠ 0) : Function.Surjective (helicityPhase c hE) := by
  intro w
  have hdet : (!![star (w : ℂ), 0; 0, (w : ℂ)]).det = 1 := by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, RCLike.star_def, mul_comm, Complex.mul_conj,
      Circle.normSq_coe, Complex.ofReal_one]
  let D : SL(2, ℂ) := ⟨!![star (w : ℂ), 0; 0, (w : ℂ)], hdet⟩
  have hD : D ∈ (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup :=
    (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE D).mpr
      ⟨w, 0, Circle.norm_coe w, rfl⟩
  exact ⟨⟨D, hD⟩, Circle.ext (by simp [D])⟩

/-!

## B. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The helicity phase is the bottom-right entry of the little-group element in any units of
energy and velocity. -/
lemma helicityPhase_apply_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        (helicityPhase c hE A : ℂ) = A.1.1 1 1) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => helicityPhase_apply hE A, fun _ hE A => helicityPhase_apply hE A⟩

/-- The helicity phase has unit modulus in any units of energy and velocity. -/
lemma conj_helicityPhase_mul_helicityPhase_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        starRingEnd ℂ (helicityPhase c hE A : ℂ) * (helicityPhase c hE A : ℂ) = 1) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => conj_helicityPhase_mul_helicityPhase hE A,
    fun _ hE A => conj_helicityPhase_mul_helicityPhase hE A⟩

/-- The helicity phase depends continuously on the little-group element in any units of energy
and velocity. -/
lemma continuous_helicityPhase_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, Continuous (helicityPhase c hE)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => continuous_helicityPhase hE, fun _ hE => continuous_helicityPhase hE⟩

/-- The null rotations are the kernel of the helicity phase in any units of energy and
velocity. -/
lemma helicityPhase_eq_one_iff_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        helicityPhase c hE A = 1 ↔ ∃ z : ℂ, A.1.1 = !![1, 0; z, 1]) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => helicityPhase_eq_one_iff hE A,
    fun _ hE A => helicityPhase_eq_one_iff hE A⟩

/-- Every phase is a helicity phase in any units of energy and velocity. -/
lemma helicityPhase_surjective_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, Function.Surjective (helicityPhase c hE)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => helicityPhase_surjective hE, fun _ hE => helicityPhase_surjective hE⟩

end Vector

end Lorentz
