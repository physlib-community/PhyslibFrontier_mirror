/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.LittleGroupEquiv
/-!

# The helicity representations of the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number. The phase `w` is
the helicity phase (`Lorentz.Vector.helicityPhase`). The matrices with `w = 1` are the null
rotations, and the diagonal matrices are the axial rotations, which lift the rotations about the
direction of motion.

In this module we define the helicity representations. For an integer `n`, the little group acts
on the complex numbers by multiplication with `w ^ n`. The null rotations act trivially. The axial
rotation of the phase `exp(i θ / 2)` lifts the rotation by the angle `θ` about the direction of
motion, and acts by `exp(i n θ / 2)`. So the representation describes a massless particle of
helicity `n / 2`. The photon has `n = ± 2`, the two helicities `± 1`. A neutrino of definite
helicity has `n = ± 1`, and the graviton `n = ± 4`.

These representations are one-dimensional, continuous, unitary and irreducible. Different integers
give different representations. The rotation by `2 π` lifts to the matrix `-1`, which acts by
`(-1) ^ n`. So half-integer helicities, odd `n`, are only representations of the double cover
`SL(2, ℂ)`, not of the Lorentz group.

Every representation on which the null rotations act trivially depends only on the helicity
phase (`Lorentz.Vector.representation_apply_eq_representation_axialRotation_helicityPhase`). The
helicity representations are the one-dimensional ones of this kind built from powers of the phase.
Inducing a helicity representation to the Poincaré cover, with
`Lorentz.ISL2C.inducedRepresentation`, gives the one-particle states of a massless particle of
definite helicity.

## ii. Key results

- `Lorentz.Vector.helicityRepresentation` : the helicity representation of the lifted massless
  little group for the integer `n`, multiplication by the `n`-th power of the helicity phase.
- `Lorentz.Vector.helicityRepresentation_nullRotation` : the null rotations act trivially.
- `Lorentz.Vector.helicityRepresentation_axialRotation_circleExp` : the lifted rotation by the
  angle `θ` about the direction of motion acts by `exp(i n θ / 2)`, so the helicity is `n / 2`.
- `Lorentz.Vector.helicityRepresentation_axialRotation_neg_one` : the lifted rotation by `2 π` acts
  by `(-1) ^ n`.
- `Lorentz.Vector.norm_helicityRepresentation_apply` : the helicity representations are unitary.
- `Lorentz.Vector.helicityRepresentation_injective` : different integers give different
  representations.
- `Lorentz.Vector.isIrreducible_helicityRepresentation` : the helicity representations are
  irreducible.

## iii. Table of contents

- A. The helicity representations
- B. The null rotations and the axial rotations
- C. Continuity, unitarity, irreducibility and distinct helicities

## iv. References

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

## A. The helicity representations

-/

/-- The helicity representation of the lifted little group of a massless particle with nonzero
energy `E` moving along the z axis, with `c` the speed of light. For an integer `n`, a
little-group element acts on the complex numbers by multiplication with the `n`-th power of its
helicity phase. This describes a massless particle of helicity `n / 2`. -/
noncomputable def helicityRepresentation (c : SpeedOfLight) (hE : E ≠ 0) (n : ℤ) :
    Representation ℂ ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    (Circle.coeHom.comp ((zpowGroupHom n).comp (helicityPhase c hE)))

/-- A little-group element acts in the helicity representation for `n` by multiplication with the
`n`-th power of its helicity phase. -/
@[simp]
lemma helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    helicityRepresentation c hE n A v = (helicityPhase c hE A : ℂ) ^ n * v :=
  rfl

/-- The helicity representation for `n = 0` is the trivial representation, a massless particle of
helicity zero. -/
lemma helicityRepresentation_zero (hE : E ≠ 0) :
    helicityRepresentation c hE 0 = Representation.trivial ℂ _ ℂ := by
  ext A
  simp [Representation.trivial_apply]

/-!

## B. The null rotations and the axial rotations

-/

/-- The null rotations act trivially in every helicity representation. These representations are
those of the massless particles of definite helicity, not of the continuous-spin particles. -/
@[simp]
lemma helicityRepresentation_nullRotation (hE : E ≠ 0) (n : ℤ) (z : ℂ) :
    helicityRepresentation c hE n (nullRotation c hE z) = 1 := by
  ext
  simp

/-- The axial rotation of the phase `w` acts in the helicity representation for `n` by
multiplication with `w ^ n`. -/
lemma helicityRepresentation_axialRotation (hE : E ≠ 0) (n : ℤ) (w : Circle) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE w) v = (w : ℂ) ^ n * v := by
  simp

/-- A little-group element `x` of the semidirect product acts in the helicity representation for
`n` by multiplication with `x.right ^ n`. The null-rotation part `x.left` plays no role. -/
lemma helicityRepresentation_masslessLittleGroupEquiv (hE : E ≠ 0) (n : ℤ)
    (x : Multiplicative ℂ ⋊[axialRotationAction] Circle) (v : ℂ) :
    helicityRepresentation c hE n (masslessLittleGroupEquiv c hE x) v =
      (x.right : ℂ) ^ n * v := by
  rw [helicityRepresentation_apply, helicityPhase_masslessLittleGroupEquiv]

/-- The lifted rotation by the angle `θ` about the direction of motion, the axial rotation of the
phase `exp(i θ / 2)`, acts in the helicity representation for `n` by the phase
`exp(i n θ / 2)`. So the particle has helicity `n / 2`, the angular momentum along its direction
of motion in units of the reduced Planck constant. -/
lemma helicityRepresentation_axialRotation_circleExp (hE : E ≠ 0) (n : ℤ) (θ : ℝ) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE (Circle.exp (θ / 2))) v =
      Complex.exp ((n / 2 * θ : ℝ) * Complex.I) * v := by
  rw [helicityRepresentation_axialRotation, ← Circle.coe_zpow, ← Circle.exp_intCast_mul,
    Circle.coe_exp]
  congr 3
  push_cast
  ring

/-- The lifted rotation by `2 π` about the direction of motion, the matrix `-1`
(`Lorentz.Vector.axialRotation_neg_one`), acts in the helicity representation for `n` by
`(-1) ^ n`. For odd `n`, a half-integer helicity, it reverses the sign of the state. Such
representations need the double cover `SL(2, ℂ)` of the Lorentz group. -/
lemma helicityRepresentation_axialRotation_neg_one (hE : E ≠ 0) (n : ℤ) (v : ℂ) :
    helicityRepresentation c hE n (axialRotation c hE (-1)) v = (-1) ^ n * v := by
  rw [helicityRepresentation_axialRotation, Circle.coe_neg, Circle.coe_one]

/-!

## C. Continuity, unitarity, irreducibility and distinct helicities

-/

/-- The transformed amplitude varies continuously with both the little-group element and the
initial amplitude. This lets the helicity representation act on measurable wave functions. -/
lemma continuous_helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ) :
    Continuous fun x : (MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup × ℂ =>
      helicityRepresentation c hE n x.1 x.2 := by
  simp only [helicityRepresentation_apply]
  refine Continuous.mul (Continuous.zpow₀ ?_ n (fun _ => .inl (Circle.coe_ne_zero _)))
    continuous_snd
  simp only [helicityPhase_apply]
  fun_prop

/-- The helicity representations are unitary: they keep the modulus of the state. -/
lemma norm_helicityRepresentation_apply (hE : E ≠ 0) (n : ℤ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    ‖helicityRepresentation c hE n A v‖ = ‖v‖ := by
  rw [helicityRepresentation_apply, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

/-- Different integers give different helicity representations. So the helicity `n / 2` is
determined by the representation. -/
lemma helicityRepresentation_injective (hE : E ≠ 0) :
    Function.Injective (helicityRepresentation c hE) := by
  intro n m h
  by_contra hnm
  have hk : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hnm)
  set w := Circle.exp (Real.pi / (n - m : ℤ))
  have h1 := congrArg (fun D => D (axialRotation c hE w) 1) h
  simp only [helicityRepresentation_axialRotation, mul_one] at h1
  have h2 : w ^ (n - m) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]
    exact Circle.ext (by rw [Circle.coe_zpow, Circle.coe_zpow, h1])
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hk] at h2
  exact Circle.exp_pi_ne_one h2

/-- The helicity representations are irreducible: the only subspaces of the one-dimensional
state space are zero and everything. -/
lemma isIrreducible_helicityRepresentation (hE : E ≠ 0) (n : ℤ) :
    (helicityRepresentation c hE n).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    rcases IsSimpleOrder.eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

end Vector

end Lorentz
