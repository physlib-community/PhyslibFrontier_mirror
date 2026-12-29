/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
public import PhyslibFrontier.Relativity.LorentzAlgebra.LeftHandedWeylRepresentation
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.CayleyKlein
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
/-!

# Spin rotations about an arbitrary axis

## i. Overview

A rotation of space is fixed by a unit vector `u`, its axis, and an angle `θ`. This is the
axis–angle description of rotations. In this module we lift the rotation by `θ` about `u` to
`SL(2, ℂ)`, the double cover of the restricted Lorentz group. We call the lift
`Lorentz.SL2C.axisAngleRotation u hu θ`. Here `hu` says that `u` is a unit vector. As for the
rotations about the coordinate axes, `Lorentz.SL2C.rotationAxis`, we pick the lift that is the
identity at `θ = 0` and depends continuously on `θ`. With `I` the imaginary unit it is

  `cos (θ / 2) - I sin (θ / 2) (u⃗·σ⃗)`.

Here `u⃗·σ⃗` is the Pauli vector `PauliMatrix.vectorMatrix u` of the axis. This is the rotation
matrix of a spin one-half particle. For the unit vector along a coordinate axis it is the lifted
rotation about that axis.

We define it as Physlib's Cayley–Klein element `Lorentz.SL2C.cayleyKlein`, so it lies in `SU(2)`.
The angles of rotations about a fixed axis add. The rotation by `2 π` lifts to `-1`, as for every
axis. Turning the axis around reverses the sense of rotation.

The lift is the exponential of the spin one-half matrix of `θ` times the rotation generator
`∑ i, u i • lorentzAlgebra.rotation i` about the axis. Its Lorentz transformation is therefore the
exponential of this generator, the rotation by `θ` about `u`. This rotation leaves the axis and
the time direction unchanged. Its matrix on space is Rodrigues' rotation matrix
`cos θ • 1 + sin θ • crossProductMatrix u + (1 - cos θ) • vecMulVec u u`. Here Physlib's
`Matrix.crossProductMatrix u` takes the cross product with `u`. The outer product `vecMulVec u u`
projects onto the axis. So a spatial vector `w` turns into
`cos θ • w + sin θ • (u ⨯₃ w) + ((1 - cos θ) * (u ⬝ᵥ w)) • u`. This is Rodrigues' rotation
formula.

A spin rotation `A` in `SU(2)` turns the axis `u` by its rotation. Conjugating the lift about `u`
by `A` gives the lift about the turned axis. Every unit vector is the image of the z axis under a
spin rotation. So every lifted rotation about an axis is conjugate to a lifted rotation about the
z axis. This is how the spin of a particle of any spin is turned about any axis, see
`Lorentz.Vector.spinRepresentation_axisAngleRotation`.

## ii. Key results

- `Lorentz.SL2C.axisAngleRotation` : the lift of the rotation by `θ` about the unit vector `u`.
- `Lorentz.SL2C.coe_axisAngleRotation` : the lift as `cos (θ / 2) - I sin (θ / 2) (u⃗·σ⃗)`.
- `Lorentz.SL2C.axisAngleRotation_mem_specialUnitaryGroup` : the lift lies in `SU(2)`.
- `Lorentz.SL2C.axisAngleRotation_single` : about a coordinate axis it is `rotationAxis`.
- `Lorentz.SL2C.axisAngleRotation_add` : the angles of rotations about a fixed axis add.
- `Lorentz.SL2C.axisAngleRotation_two_pi` : the rotation by `2 π` lifts to `-1`.
- `Lorentz.SL2C.coe_axisAngleRotation_eq_exp` : the lift is the exponential of the spin one-half
  rotation generator about the axis.
- `Lorentz.SL2C.toLorentzGroup_axisAngleRotation` : its Lorentz transformation is the exponential
  of the rotation generator about the axis.
- `Lorentz.SL2C.toLorentzGroup_axisAngleRotation_eq_fromBlocks` : its matrix is Rodrigues'
  rotation matrix.
- `Lorentz.SL2C.spatialPart_toLorentzGroup_axisAngleRotation_smul` : Rodrigues' rotation formula
  for the spatial part of a four-vector.
- `Lorentz.SL2C.toLorentzGroup_axisAngleRotation_smul_of_apply_inr_eq` : this rotation leaves the
  axis and the time direction unchanged.
- `Lorentz.SL2C.mul_axisAngleRotation_mul_inv` : a spin rotation conjugates the lift about an axis
  into the lift about the turned axis.
- `Lorentz.SL2C.exists_mul_rotationAxis_two_mul_inv_eq` : every lifted rotation about an axis is
  conjugate to a lifted rotation about the z axis.

## iii. Table of contents

- A. The lifted rotation about an axis
- B. The one-parameter group and the rotation by `2 π`
- C. The rotation in the Lorentz group
- D. Turning the axis of rotation

## iv. References

* Wikipedia contributors, Axis–angle representation, section Rotation vector (a rotation of space
  given by its axis, a unit vector, and its angle).
  <https://en.wikipedia.org/wiki/Axis%E2%80%93angle_representation#Rotation_vector>.
  [ref: wikipedia_axis_angle_representation]
* Wikipedia contributors, Rodrigues' rotation formula, section Matrix notation (the rotation
  matrix `I + sin θ K + (1 - cos θ) K²` with `K` the cross product matrix of the axis, and its
  entries `cos θ δ_ij + (1 - cos θ) k_i k_j - sin θ ε_ijl k_l`).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Matrix_notation>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia contributors, Rodrigues' rotation formula, section Statement (the rotated vector
  `v cos θ + (k × v) sin θ + k (k · v) (1 - cos θ)`).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Statement>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia contributors, Pauli matrices, subsection Exponential of a Pauli vector (for a unit
  vector the exponential is `cos + I sin (u⃗·σ⃗)`, an element of `SU(2)`), and its subsection
  Adjoint action (conjugating a Pauli vector by such an exponential rotates its vector).
  <https://en.wikipedia.org/wiki/Pauli_matrices#Exponential_of_a_Pauli_vector>.
  [ref: wikipedia_pauli_matrices]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups Complex PauliMatrix Matrix

/-!

## A. The lifted rotation about an axis

-/

/-- The lift to `SL(2, ℂ)` of the rotation by the angle `θ` about the unit vector `u`. It is the
Cayley–Klein element with parameters `cos (θ / 2) - I sin (θ / 2) u 2` and
`sin (θ / 2) u 1 - I sin (θ / 2) u 0`, with `I` the imaginary unit. Its matrix is
`cos (θ / 2) - I sin (θ / 2) (u⃗·σ⃗)`, see `coe_axisAngleRotation`. -/
noncomputable def axisAngleRotation (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    SL(2, ℂ) :=
  cayleyKlein ((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) * u 2 : ℝ) * I)
    ((Real.sin (θ / 2) * u 1 : ℝ) - (Real.sin (θ / 2) * u 0 : ℝ) * I) (by
      rw [Fin.sum_univ_three] at hu
      simp only [normSq_apply, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, mul_im]
      linear_combination Real.sin (θ / 2) ^ 2 * hu + Real.sin_sq_add_cos_sq (θ / 2))

/-- The lifted rotation by `θ` about the unit vector `u` is `cos (θ / 2) - I sin (θ / 2) (u⃗·σ⃗)`.
Here `u⃗·σ⃗` is the Pauli vector of `u`. `I` is the imaginary unit. -/
lemma coe_axisAngleRotation (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    (axisAngleRotation u hu θ).1 = (Real.cos (θ / 2) : ℂ) • 1 -
      ((Real.sin (θ / 2) : ℂ) * I) • vectorMatrix u := by
  rw [axisAngleRotation, coe_cayleyKlein, vectorMatrix_eq_sum, Fin.sum_univ_three,
    pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [-ofReal_cos, -ofReal_sin]
  · ring
  · linear_combination -((Real.sin (θ / 2) : ℂ) * u 1) * I_sq
  · linear_combination ((Real.sin (θ / 2) : ℂ) * u 1) * I_sq
  · ring

/-- The lifted rotations about an axis lie in `SU(2)`, so they are spin rotations. -/
lemma axisAngleRotation_mem_specialUnitaryGroup (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) : (axisAngleRotation u hu θ).1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [axisAngleRotation]
  exact cayleyKlein_mem_specialUnitaryGroup _ _ _

/-- The lifted rotation depends only on the axis and the angle, not on the proof that the axis is
a unit vector. Two equal axes give the same lifted rotation. -/
lemma axisAngleRotation_congr {u v : Fin 3 → ℝ} (h : u = v) (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) (θ : ℝ) : axisAngleRotation u hu θ = axisAngleRotation v hv θ := by
  subst h
  rfl

/-- About the unit vector along the coordinate axis `i`, the lifted rotation by `θ` is the lifted
rotation `rotationAxis i θ` about that axis. -/
lemma axisAngleRotation_single (i : Fin 3) (h : ∑ j, (Pi.single i 1 : Fin 3 → ℝ) j ^ 2 = 1)
    (θ : ℝ) : axisAngleRotation (Pi.single i 1) h θ = rotationAxis i θ :=
  Subtype.ext (by rw [coe_axisAngleRotation, vectorMatrix_single,
    coe_rotationAxis_eq_smul_one_sub_smul_pauliMatrix])

/-- Turning the axis `u` around reverses the sense of rotation. The lifted rotation by `θ` about
`-u` is the lifted rotation by `-θ` about `u`. -/
lemma axisAngleRotation_neg_axis (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (h : ∑ i, (-u) i ^ 2 = 1) (θ : ℝ) :
    axisAngleRotation (-u) h θ = axisAngleRotation u hu (-θ) := by
  refine Subtype.ext ?_
  rw [coe_axisAngleRotation, coe_axisAngleRotation, neg_div, Real.cos_neg, Real.sin_neg,
    show -u = (-1 : ℝ) • u by rw [neg_one_smul], vectorMatrix_smul, smul_smul]
  push_cast
  ring_nf

/-!

## B. The one-parameter group and the rotation by `2 π`

-/

/-- Rotating about a fixed axis first by `φ` and then by `θ` is the rotation by `θ + φ`, also for
the lifts to `SL(2, ℂ)`. So the lifted rotations about each axis form a one-parameter group. -/
lemma axisAngleRotation_add (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ φ : ℝ) :
    axisAngleRotation u hu (θ + φ) = axisAngleRotation u hu θ * axisAngleRotation u hu φ := by
  have hN : vectorMatrix u * vectorMatrix u = 1 := by rw [vectorMatrix_sq, hu, one_smul]
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, coe_axisAngleRotation, coe_axisAngleRotation,
    coe_axisAngleRotation, add_div, Real.cos_add, Real.sin_add]
  simp only [sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hN]
  push_cast
  match_scalars
  · linear_combination -(sin (θ / 2 : ℂ) * sin (φ / 2 : ℂ)) * I_sq
  · ring

/-- The rotation by the angle zero about any axis lifts to the identity. -/
@[simp]
lemma axisAngleRotation_zero_angle (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    axisAngleRotation u hu 0 = 1 :=
  Subtype.ext (by simp [coe_axisAngleRotation])

/-- The rotation by `-θ` about an axis lifts to the inverse of the lift of the rotation by `θ`. -/
lemma axisAngleRotation_neg (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    axisAngleRotation u hu (-θ) = (axisAngleRotation u hu θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← axisAngleRotation_add, neg_add_cancel, axisAngleRotation_zero_angle]

/-- The rotation by the full turn `2 π` about any axis lifts to the matrix `-1`, not to the
identity. -/
lemma axisAngleRotation_two_pi (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    axisAngleRotation u hu (2 * Real.pi) = -1 := by
  have h : 2 * Real.pi / 2 = Real.pi := by ring
  refine Subtype.ext ?_
  rw [coe_axisAngleRotation, SpecialLinearGroup.coe_neg, h]
  simp

/-- Adding a full turn `2 π` to the angle changes the sign of the lifted rotation. -/
lemma axisAngleRotation_add_two_pi (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    axisAngleRotation u hu (θ + 2 * Real.pi) = -axisAngleRotation u hu θ := by
  rw [axisAngleRotation_add, axisAngleRotation_two_pi, mul_neg, mul_one]

/-!

## C. The rotation in the Lorentz group

-/

/-- The lifted rotation by `θ` about the unit vector `u` is the exponential of the spin one-half
matrix of `θ` times the rotation generator `∑ i, u i • rotation i` about `u`. -/
lemma coe_axisAngleRotation_eq_exp (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    (axisAngleRotation u hu θ).1 = NormedSpace.exp (lorentzAlgebra.leftHandedWeylRepresentation
      (θ • ∑ i, u i • lorentzAlgebra.rotation i)) := by
  have hN : vectorMatrix u * vectorMatrix u = 1 := by rw [vectorMatrix_sq, hu, one_smul]
  have hb : lorentzAlgebra.boostCoordinates (∑ i, u i • lorentzAlgebra.rotation i) = 0 := by
    simp [lorentzAlgebra.boostCoordinates_rotation]
  have hr : lorentzAlgebra.rotationCoordinates (∑ i, u i • lorentzAlgebra.rotation i) = u := by
    ext j
    simp [lorentzAlgebra.rotationCoordinates_rotation, Pi.single_apply]
  have h : lorentzAlgebra.leftHandedWeylRepresentation (θ • ∑ i, u i • lorentzAlgebra.rotation i) =
      (-(θ / 2)) • (I • vectorMatrix u) := by
    rw [map_smul, lorentzAlgebra.leftHandedWeylRepresentation_apply, hb, hr, vectorMatrix_zero,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_zero, zero_add, smul_smul]
    push_cast
    module
  have hA : (I • vectorMatrix u) ^ 3 = -(I • vectorMatrix u) := by
    rw [smul_pow, I_pow_three, pow_succ, sq, hN, one_mul, neg_smul]
  rw [h, NormedSpace.exp_smul_of_pow_three_eq_neg hA, smul_pow, sq (vectorMatrix u), hN, I_sq,
    Real.sin_neg, Real.cos_neg, coe_axisAngleRotation, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul]
  match_scalars <;> ring

/-- The Lorentz transformation of the lifted rotation by `θ` about the unit vector `u` is the
exponential of `θ` times the rotation generator `∑ i, u i • rotation i` about `u`. This is the
rotation by `θ` about `u`. -/
lemma toLorentzGroup_axisAngleRotation (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    (toLorentzGroup (axisAngleRotation u hu θ)).1 =
      NormedSpace.exp (θ • ∑ i, u i • lorentzAlgebra.rotation i).1 := by
  have h : axisAngleRotation u hu θ = SpecialLinearGroup.mk
      (NormedSpace.exp (lorentzAlgebra.leftHandedWeylRepresentation
        (θ • ∑ i, u i • lorentzAlgebra.rotation i)))
      (lorentzAlgebra.det_exp_leftHandedWeylRepresentation _) :=
    Subtype.ext (coe_axisAngleRotation_eq_exp u hu θ)
  rw [h, lorentzAlgebra.toLorentzGroup_exp_leftHandedWeylRepresentation]

/-- The Lorentz transformation of a lifted rotation about an axis is a spatial rotation. -/
lemma toLorentzGroup_axisAngleRotation_mem_rotations (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) : toLorentzGroup (axisAngleRotation u hu θ) ∈ LorentzGroup.Rotations 3 :=
  toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup
    (axisAngleRotation_mem_specialUnitaryGroup u hu θ)

/-- The Lorentz transformation of the lifted rotation by `θ` about the unit vector `u` is
Rodrigues' rotation matrix. It keeps the time direction. On space it is
`cos θ • 1 + sin θ • crossProductMatrix u + (1 - cos θ) • vecMulVec u u`. -/
lemma toLorentzGroup_axisAngleRotation_eq_fromBlocks (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) : (toLorentzGroup (axisAngleRotation u hu θ)).1 = fromBlocks 1 0 0
      (Real.cos θ • 1 + Real.sin θ • crossProductMatrix u + (1 - Real.cos θ) • vecMulVec u u) := by
  have h : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu
  rw [toLorentzGroup_axisAngleRotation, lorentzAlgebra.exp_smul_sum_smul_rotation hu,
    lorentzAlgebra.sum_smul_rotation_val, sq, fromBlocks_multiply, crossProductMatrix_mul_self, h,
    ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add, fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero, zero_add]
  congr 1
  module

/-- Rodrigues' rotation formula. The rotation by `θ` about the unit vector `u` turns the spatial
part `w` of a four-vector `v` into `cos θ • w + sin θ • (u ⨯₃ w) + ((1 - cos θ) * (u ⬝ᵥ w)) • u`. -/
lemma spatialPart_toLorentzGroup_axisAngleRotation_smul (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) (v : Lorentz.Vector 3) : (toLorentzGroup (axisAngleRotation u hu θ) • v).spatialPart =
      WithLp.toLp 2 (Real.cos θ • v.spatialPart.ofLp + Real.sin θ • (u ⨯₃ v.spatialPart.ofLp) +
        ((1 - Real.cos θ) * (u ⬝ᵥ v.spatialPart.ofLp)) • u) := by
  ext i
  rw [LorentzGroup.spatialPart_rotation_smul
    ⟨_, toLorentzGroup_axisAngleRotation_mem_rotations u hu θ⟩]
  have h : (Real.cos θ • 1 + Real.sin θ • crossProductMatrix u +
      (1 - Real.cos θ) • vecMulVec u u) *ᵥ v.spatialPart.ofLp =
      Real.cos θ • v.spatialPart.ofLp + Real.sin θ • (u ⨯₃ v.spatialPart.ofLp) +
        ((1 - Real.cos θ) * (u ⬝ᵥ v.spatialPart.ofLp)) • u := by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      crossProductMatrix_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  have h' := congrFun h i
  rw [mulVec, dotProduct] at h'
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h'.trans rfl)
  rw [show (toLorentzGroup (axisAngleRotation u hu θ)).1 (Sum.inr i) (Sum.inr j) = _ from
    congrFun (congrFun (toLorentzGroup_axisAngleRotation_eq_fromBlocks u hu θ) _) _,
    fromBlocks_apply₂₂]

/-- The rotation by `θ` about the unit vector `u` leaves every four-vector `v` with spatial part
along the axis unchanged. Here the spatial part of `v` is a real number `r` times `u`. -/
lemma toLorentzGroup_axisAngleRotation_smul_of_apply_inr_eq (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) {v : Lorentz.Vector 3} {r : ℝ}
    (hv : ∀ i, v (Sum.inr i) = r * u i) :
    toLorentzGroup (axisAngleRotation u hu θ) • v = v := by
  refine Vector.toHermitianMatrix_injective ?_
  have hv' : (fun i => v (Sum.inr i)) = r • u := funext fun i => by simp [hv]
  have hU : (axisAngleRotation u hu θ).1 * (axisAngleRotation u hu θ).1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp (axisAngleRotation_mem_specialUnitaryGroup u hu θ)).1
  have hN : Commute (axisAngleRotation u hu θ).1 (vectorMatrix u) := by
    rw [coe_axisAngleRotation]
    exact ((Commute.one_left _).smul_left _).sub_left ((Commute.refl _).smul_left _)
  have hV : Commute (axisAngleRotation u hu θ).1
      (v (Sum.inl 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (r : ℂ) • vectorMatrix u) :=
    ((Commute.one_right _).smul_right _).sub_right (hN.smul_right _)
  rw [← mul_toHermitianMatrix_mul_conjTranspose,
    Vector.toHermitianMatrix_eq_smul_one_sub_vectorMatrix, hv', vectorMatrix_smul, hV.eq,
    mul_assoc, hU, mul_one]

/-!

## D. Turning the axis of rotation

-/

/-- A spin rotation `A` in `SU(2)` conjugates the lifted rotation by `θ` about the unit vector `u`
into the lifted rotation by `θ` about the turned axis. The turned axis is `u` turned by the
spatial block of the rotation of `A`. -/
lemma mul_axisAngleRotation_mul_inv {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) :
    A * axisAngleRotation u hu θ * A⁻¹ = axisAngleRotation
      (fun i => ∑ j, (toLorentzGroup A).1 (Sum.inr i) (Sum.inr j) * u j)
      ((LorentzGroup.sum_sq_sum_rotation_val_mul
        ⟨_, toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup hA⟩ u).trans hu) θ := by
  have hU : A.1 * A.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_inv_of_mem_specialUnitaryGroup hA,
    coe_axisAngleRotation, coe_axisAngleRotation, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hU, Matrix.mul_smul, Matrix.smul_mul,
    mul_vectorMatrix_mul_conjTranspose_of_mem_rotations
      (toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup hA)]

/-- Every lifted rotation about an axis is conjugate to a lifted rotation about the z axis. For
each unit vector `u` there is a spin rotation `A` in `SU(2)` whose rotation turns the z axis into
`u`. Conjugating the lifted rotation by `θ` about the z axis by `A` gives the lifted rotation by
`θ` about `u`. -/
lemma exists_mul_rotationAxis_two_mul_inv_eq (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) :
    ∃ A : SL(2, ℂ), A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∀ i, (toLorentzGroup A).1 (Sum.inr i) (Sum.inr 2) = u i) ∧
      A * rotationAxis 2 θ * A⁻¹ = axisAngleRotation u hu θ := by
  obtain ⟨a, b, h, hab⟩ := exists_cayleyKleinRotation_apply_two u
    (by rwa [Fin.sum_univ_three] at hu)
  refine ⟨cayleyKlein a b h, cayleyKlein_mem_specialUnitaryGroup a b h, hab, ?_⟩
  rw [← axisAngleRotation_single 2 (by simp [Pi.single_apply]) θ,
    mul_axisAngleRotation_mul_inv (cayleyKlein_mem_specialUnitaryGroup a b h)]
  exact axisAngleRotation_congr (funext fun i => by
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact hab i) _ _ θ

end SL2C

end Lorentz
