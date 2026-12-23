/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.NullRotation
/-!

# The rotations about the direction of motion in the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number. This is the
double cover of the Euclidean group `ISO(2)` of the plane transverse to the motion.

In this module we define the axial rotations, the diagonal little-group elements
`!![star w, 0; 0, w]` for `w` on the unit circle. They form a copy of the circle inside the little
group, and their helicity phase (`Lorentz.Vector.helicityPhase`) is `w`. So every phase is the
helicity phase of exactly one axial rotation.

Their name comes from their image in the Lorentz group. For `w = exp(i θ / 2)` the axial rotation
lifts the rotation by the angle `θ` about the z axis, the direction of motion. Going once around
the axis, `θ = 2 π`, gives `w = -1`, the matrix `-1` of `SL(2, ℂ)`. Only going around twice gives
back the identity. This sign is why half-integer helicities need the double cover. As a Lorentz
matrix, this rotation is the exponential `exp(θ J₂)` of Physlib's rotation generator
`lorentzAlgebra.rotation 2` about the z axis.

The axial rotations act on the null rotations (`Lorentz.Vector.nullRotation`) as rotations act
on the translations of the plane: conjugation by the axial rotation of phase `w` turns the null
rotation by `z` into the one by `w ^ 2 * z`. Every little-group element is a null rotation times
the axial rotation of its helicity phase, with a unique null rotation. So the little group is the
semidirect product of the null rotations and the axial rotations. In a representation where the
null rotations act trivially, every element therefore acts as the axial rotation of its helicity
phase. These are the representations of definite helicity.

A photon's polarizations are the four-vectors satisfying the Lorenz condition, counted the same
when they differ by a multiple of the momentum (`Lorentz.Vector.PolarizationSpace`). The axial
rotation of phase `w` turns the transverse unit vectors along x and y by the angle of `w ^ 2`.
Null rotations do not change a photon's polarizations. So the action of the little group on these
polarizations depends only on the helicity phase.

## ii. Key results

- `Lorentz.Vector.axialRotation` : the axial rotation of a phase on the unit circle, as a group
  homomorphism into the lifted massless little group.
- `Lorentz.Vector.helicityPhase_axialRotation` : the helicity phase of the axial rotation of a
  phase is that phase.
- `Lorentz.Vector.continuous_axialRotation` : the axial rotation depends continuously on its
  phase.
- `Lorentz.Vector.axialRotation_eq_cayleyKlein` : the axial rotation of the phase `w` is Physlib's
  Cayley–Klein element with parameters `star w` and `0`.
- `Lorentz.Vector.axialRotation_mul_nullRotation_mul_inv` : conjugation by the axial rotation of
  phase `w` multiplies the parameter of a null rotation by `w ^ 2`.
- `Lorentz.Vector.axialRotationAction` : this conjugation as an action of the phases on the
  null-rotation parameters, `z ↦ w ^ 2 * z`.
- `Lorentz.Vector.existsUnique_eq_nullRotation_mul_axialRotation` : every little-group element is
  a unique null rotation times the axial rotation of its helicity phase.
- `Lorentz.Vector.axialRotation_neg_one` : the axial rotation of the phase `-1`, the lifted
  rotation by `2 π`, is the matrix `-1`.
- `Lorentz.Vector.representation_apply_eq_representation_axialRotation_helicityPhase` : a
  representation on which the null rotations act trivially depends only on the helicity phase.
- `Lorentz.Vector.littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase` : in
  particular, the action on the polarizations of a photon depends only on the helicity phase.
- `Lorentz.Vector.toLorentzGroup_axialRotation_smul_basis_inr_zero` and
  `Lorentz.Vector.toLorentzGroup_axialRotation_smul_basis_inr_one` : the axial rotation of the
  phase `w` turns the unit vectors along x and y by the angle of `w ^ 2`.
- `Lorentz.Vector.exists_toLorentzGroup_smul_eq_axialRotation_helicityPhase_smul_add` :
  on a polarization satisfying the Lorenz condition, a little-group element acts as the axial
  rotation of its helicity phase, up to a multiple of the four-momentum.
- `Lorentz.Vector.exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq` and
  `Lorentz.Vector.exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_one_eq` : in particular,
  a little-group element rotates the unit vectors along x and y by the angle of the square of its
  helicity phase, up to a multiple of the four-momentum.
- `Lorentz.Vector.toLorentzGroup_axialRotation_circleExp_inr_inr` : the axial rotation of the
  phase `exp(i θ / 2)` lifts the rotation by the angle `θ` about the z axis.
- `Lorentz.Vector.axialRotation_circleExp_eq_rotationAxis` : this axial rotation is the spin
  rotation `Lorentz.SL2C.rotationAxis 2 θ` about the z axis.
- `Lorentz.Vector.toLorentzGroup_axialRotation_circleExp` : this lifted rotation is the
  exponential of `θ` times the rotation generator about the z axis.

## iii. Table of contents

- A. The axial rotations
- B. Axial rotations and null rotations
- C. The axial rotations in the Lorentz group
- D. Independence of units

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

## A. The axial rotations

-/

/-- The axial rotation of a phase `w` on the unit circle, the diagonal matrix
`!![star w, 0; 0, w]`. It is an element of the little group in `SL(2, ℂ)` of a massless particle
of nonzero energy `E` moving along the z axis, with `c` the speed of light. For
`w = exp(i θ / 2)` it lifts the rotation by the angle `θ` about the direction of motion. Phases
multiply when the rotations are composed, so this is a group homomorphism from the circle. -/
noncomputable def axialRotation (c : SpeedOfLight) (hE : E ≠ 0) :
    Circle →* (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup where
  toFun w := ⟨⟨!![star (w : ℂ), 0; 0, (w : ℂ)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, RCLike.star_def, mul_comm, Complex.mul_conj,
      Circle.normSq_coe, Complex.ofReal_one]⟩,
    (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE _).mpr
      ⟨w, 0, Circle.norm_coe w, rfl⟩⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' w₁ w₂ := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp

/-- The axial rotation of the phase `w` is the matrix `!![star w, 0; 0, w]`. -/
@[simp]
lemma axialRotation_val (hE : E ≠ 0) (w : Circle) :
    (axialRotation c hE w).1.1 = !![star (w : ℂ), 0; 0, (w : ℂ)] := rfl

/-- The axial rotation of the phase `w` is the `SL(2, ℂ)` element with the Cayley–Klein parameters
`star w` and `0`. These are allowed parameters, since `‖star w‖² + ‖0‖² = 1`. This links the
axial rotations to Physlib's `Lorentz.SL2C.cayleyKlein`, whose images are rotations. -/
lemma axialRotation_eq_cayleyKlein (hE : E ≠ 0) (w : Circle) :
    (axialRotation c hE w).1 = cayleyKlein (star (w : ℂ)) 0 (by simp) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayleyKlein]

/-- The helicity phase of the axial rotation of a phase `w` is `w`. So the axial rotations pick
out, for each helicity phase, one little-group element with that phase. -/
@[simp]
lemma helicityPhase_axialRotation (hE : E ≠ 0) (w : Circle) :
    helicityPhase c hE (axialRotation c hE w) = w :=
  Circle.ext (by simp)

/-- Different phases give different axial rotations. -/
lemma axialRotation_injective (hE : E ≠ 0) : Function.Injective (axialRotation c hE) :=
  Function.LeftInverse.injective (helicityPhase_axialRotation hE)

/-- The axial rotation depends continuously on its phase. So a continuous representation of the
little group restricts to a continuous representation of the rotations about the direction of
motion. -/
lemma continuous_axialRotation (hE : E ≠ 0) : Continuous (axialRotation c hE) := by
  have h : Continuous fun w : Circle => (axialRotation c hE w).1.1 := by
    simp only [axialRotation_val]
    fun_prop
  exact continuous_induced_rng.2 (continuous_induced_rng.2 h)

/-- The axial rotation of the phase `-1` is the matrix `-1` of `SL(2, ℂ)`. It lifts the rotation
by `2 π` about the direction of motion, which is the identity Lorentz transformation. A state of
half-integer helicity changes sign under it. -/
lemma axialRotation_neg_one (hE : E ≠ 0) : (axialRotation c hE (-1)).1 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-!

## B. Axial rotations and null rotations

-/

/-- Conjugating the null rotation by `z` with the axial rotation of phase `w` gives the null
rotation by `w ^ 2 * z`. For `w = exp(i θ / 2)` this rotates `z` by the angle `θ`, as a rotation
of the plane acts on its translations. -/
lemma axialRotation_mul_nullRotation_mul_inv (hE : E ≠ 0) (w : Circle) (z : ℂ) :
    axialRotation c hE w * nullRotation c hE z * (axialRotation c hE w)⁻¹ =
      nullRotation c hE ((w : ℂ) ^ 2 * z) := by
  rw [mul_nullRotation_mul_inv, helicityPhase_axialRotation]

/-- The action of a unit-circle phase `w` on the null-rotation parameters: multiplication by
`w ^ 2`. This is the conjugation of `Lorentz.Vector.axialRotation_mul_nullRotation_mul_inv`,
read on the parameters. They add when null rotations are composed, so they are written
multiplicatively, as `Multiplicative ℂ`, to fit Mathlib's semidirect products of groups. -/
noncomputable def axialRotationAction : Circle →* MulAut (Multiplicative ℂ) where
  toFun w :=
    { toFun z := .ofAdd ((w : ℂ) ^ 2 * z.toAdd)
      invFun z := .ofAdd (((w⁻¹ : Circle) : ℂ) ^ 2 * z.toAdd)
      left_inv z := by simp
      right_inv z := by simp
      map_mul' z₁ z₂ := by simp [mul_add] }
  map_one' := by
    ext z
    simp
  map_mul' w₁ w₂ := by
    ext z
    simp [mul_pow, mul_assoc]

/-- The phase `w` sends the null-rotation parameter `z` to `w ^ 2 * z`. -/
@[simp]
lemma axialRotationAction_apply (w : Circle) (z : Multiplicative ℂ) :
    axialRotationAction w z = .ofAdd ((w : ℂ) ^ 2 * z.toAdd) := rfl

/-- The null rotation by `z` after the axial rotation of phase `w` is the matrix
`!![star w, 0; z * star w, w]`. Every little-group element has this form. -/
lemma nullRotation_mul_axialRotation_val (hE : E ≠ 0) (z : ℂ) (w : Circle) :
    (nullRotation c hE z * axialRotation c hE w).1.1 =
      !![star (w : ℂ), 0; z * star (w : ℂ), (w : ℂ)] := by
  rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, nullRotation_val, axialRotation_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every element of the lifted massless little group is a null rotation times the axial rotation
of its helicity phase, and the null rotation is unique. Acting on a vector, the axial rotation
comes first. So the little group is the semidirect product of the null rotations and the axial
rotations, as the Euclidean group of the plane is that of its translations and rotations. -/
lemma existsUnique_eq_nullRotation_mul_axialRotation (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    ∃! z : ℂ, A = nullRotation c hE z * axialRotation c hE (helicityPhase c hE A) := by
  obtain ⟨z, hz⟩ := exists_eq_nullRotation_mul hE A
  refine ⟨z, Subtype.ext (Subtype.ext hz), fun y hy => nullRotation_injective (c := c) hE ?_⟩
  rw [← mul_left_inj (axialRotation c hE (helicityPhase c hE A))]
  exact hy.symm.trans (Subtype.ext (Subtype.ext hz))

/-- In a representation of the lifted massless little group on which every null rotation acts
trivially, each little-group element acts as the axial rotation of its helicity phase. So such a
representation depends only on the helicity phase. These are the representations of massless
particles of definite helicity. The scalars may be real or complex, so this also applies to the
real representation on the polarizations of a photon. -/
lemma representation_apply_eq_representation_axialRotation_helicityPhase {𝕜 V : Type*}
    [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V] (hE : E ≠ 0)
    (D : Representation 𝕜 ((MulAction.stabilizer (restricted 3)
      (masslessMomentum c E (2 : Fin 3))).comap toRestrictedLorentzGroup) V)
    (hD : ∀ z : ℂ, D (nullRotation c hE z) = 1)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    D A = D (axialRotation c hE (helicityPhase c hE A)) := by
  obtain ⟨z, hz, -⟩ := existsUnique_eq_nullRotation_mul_axialRotation hE A
  conv_lhs => rw [hz, map_mul, hD, one_mul]

/-- The action of a little-group element on the polarizations of a photon of nonzero energy moving
along the z axis is that of the axial rotation of its helicity phase. So it depends only on the
helicity phase, as for a particle of definite helicity. -/
lemma littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    PolarizationSpace.littleGroupRep (masslessMomentum c E (2 : Fin 3)) A =
      PolarizationSpace.littleGroupRep (masslessMomentum c E (2 : Fin 3))
        (axialRotation c hE (helicityPhase c hE A)) :=
  representation_apply_eq_representation_axialRotation_helicityPhase hE _
    (littleGroupRep_nullRotation hE) A

/-!

## C. The axial rotations in the Lorentz group

-/

/-- The image of an axial rotation in the Lorentz group is a rotation, since the axial rotation
is a Cayley–Klein element of `SL(2, ℂ)`. -/
lemma toLorentzGroup_axialRotation_mem_rotations (hE : E ≠ 0) (w : Circle) :
    toLorentzGroup (axialRotation c hE w).1 ∈ Rotations 3 := by
  rw [axialRotation_eq_cayleyKlein]
  exact toLorentzGroup_cayleyKlein_mem_rotations _ _ _

/-- The spatial part of the Lorentz transformation lifted by the axial rotation of the phase `w`.
It rotates the x–y plane, transverse to the motion, by the angle of `w ^ 2`. Its x–y block has
the columns `((w ^ 2).re, (w ^ 2).im)` and `(-(w ^ 2).im, (w ^ 2).re)`. It fixes the z axis, the
direction of motion. -/
lemma toLorentzGroup_axialRotation_inr_inr (hE : E ≠ 0) (w : Circle) (i j : Fin 3) :
    (toLorentzGroup (axialRotation c hE w).1).1 (Sum.inr i) (Sum.inr j) =
      !![((w : ℂ) ^ 2).re, -((w : ℂ) ^ 2).im, 0;
        ((w : ℂ) ^ 2).im, ((w : ℂ) ^ 2).re, 0;
        0, 0, 1] i j := by
  rw [axialRotation_eq_cayleyKlein]
  refine (cayleyKleinRotation_inr_inr _ _ _ i j).trans ?_
  have hn : Complex.normSq (w : ℂ) = 1 := Circle.normSq_coe w
  fin_cases i <;> fin_cases j <;> simp [hn, ← map_pow, Complex.conj_re, Complex.conj_im]

/-- The Lorentz transformation lifted by the axial rotation of the phase `w` turns the unit vector
along the x axis by the angle of `w ^ 2` in the x–y plane. It becomes
`(w ^ 2).re` times the unit vector along x plus `(w ^ 2).im` times the unit vector along y. -/
lemma toLorentzGroup_axialRotation_smul_basis_inr_zero (hE : E ≠ 0) (w : Circle) :
    toLorentzGroup (axialRotation c hE w).1 • (basis (Sum.inr 0) : Vector) =
      ((w : ℂ) ^ 2).re • basis (Sum.inr 0) + ((w : ℂ) ^ 2).im • basis (Sum.inr 1) := by
  ext μ
  rw [smul_eq_sum]
  rcases μ with μ | μ
  · have h := rotation_val_inl_inr
      ⟨_, toLorentzGroup_axialRotation_mem_rotations (c := c) hE w⟩ (0 : Fin 3)
    fin_cases μ
    simpa [basis_apply] using h
  · have h := toLorentzGroup_axialRotation_inr_inr (c := c) hE w μ 0
    fin_cases μ <;> simpa [basis_apply] using h

/-- The Lorentz transformation lifted by the axial rotation of the phase `w` turns the unit vector
along the y axis by the angle of `w ^ 2` in the x–y plane. It becomes
`-(w ^ 2).im` times the unit vector along x plus `(w ^ 2).re` times the unit vector along y. -/
lemma toLorentzGroup_axialRotation_smul_basis_inr_one (hE : E ≠ 0) (w : Circle) :
    toLorentzGroup (axialRotation c hE w).1 • (basis (Sum.inr 1) : Vector) =
      (-((w : ℂ) ^ 2).im) • basis (Sum.inr 0) + ((w : ℂ) ^ 2).re • basis (Sum.inr 1) := by
  ext μ
  rw [smul_eq_sum]
  rcases μ with μ | μ
  · have h := rotation_val_inl_inr
      ⟨_, toLorentzGroup_axialRotation_mem_rotations (c := c) hE w⟩ (1 : Fin 3)
    fin_cases μ
    simpa [basis_apply] using h
  · have h := toLorentzGroup_axialRotation_inr_inr (c := c) hE w μ 1
    fin_cases μ <;> simpa [basis_apply] using h

/-- A little-group element `A` acts on a polarization `ε` satisfying the Lorenz condition as the
axial rotation of its helicity phase, up to a multiple of the four-momentum
`masslessMomentum c E 2`. Here `c` is the speed of light and `E` the nonzero energy. The element
is a null rotation times this axial rotation. The null rotation only adds a multiple of the
four-momentum. This is the four-vector form of
`Lorentz.Vector.littleGroupRep_apply_eq_littleGroupRep_axialRotation_helicityPhase`. -/
lemma exists_toLorentzGroup_smul_eq_axialRotation_helicityPhase_smul_add
    (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) {ε : Vector}
    (hε : ⟪masslessMomentum c E (2 : Fin 3), ε⟫ₘ = 0) :
    ∃ b : ℝ, toLorentzGroup A.1 • ε =
      toLorentzGroup (axialRotation c hE (helicityPhase c hE A)).1 • ε +
        b • masslessMomentum c E (2 : Fin 3) := by
  obtain ⟨z, hz, -⟩ := existsUnique_eq_nullRotation_mul_axialRotation hE A
  set R := axialRotation c hE (helicityPhase c hE A)
  have hRε : ⟪masslessMomentum c E (2 : Fin 3), toLorentzGroup R.1 • ε⟫ₘ = 0 :=
    (minkowskiProduct_toLorentzGroup_smul_of_mem_comap_stabilizer R.2 ε).trans hε
  refine ⟨-(z.re * (toLorentzGroup R.1 • ε) (Sum.inr 0) +
    z.im * (toLorentzGroup R.1 • ε) (Sum.inr 1)) / (E / c.val), ?_⟩
  have hq (b : ℝ) : b • (basis (Sum.inl 0) + basis (Sum.inr 2)) =
      (b / (E / c.val)) • masslessMomentum c E (2 : Fin 3) := by
    rw [masslessMomentum_eq_smul, smul_smul, div_mul_cancel₀ _ (div_ne_zero hE c.val_ne_zero)]
  conv_lhs =>
    rw [hz, Subgroup.coe_mul, map_mul, mul_smul, toLorentzGroup_nullRotation_smul hE z hRε]
  exact congrArg _ (hq _)

/-- A little-group element `A` rotates the unit vector `e_x` along the x axis by the angle of the
square of its helicity phase, up to a multiple of the four-momentum `masslessMomentum c E 2`. Here
`c` is the speed of light and `E` the nonzero energy. Write `e_y` for the unit vector along the
y axis and `w` for the helicity phase of `A`. Then `A` sends `e_x` to
`(w ^ 2).re e_x + (w ^ 2).im e_y` plus a multiple of the four-momentum. The lemma states this after
a further Lorentz transformation `Λ`. It carries the polarization from the reference momentum to
another momentum, as a standard Lorentz transformation does. -/
lemma exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq (hE : E ≠ 0)
    (Λ : LorentzGroup 3)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    ∃ b : ℝ, Λ • toLorentzGroup A.1 • (basis (Sum.inr 0) : Vector) =
      ((helicityPhase c hE A : ℂ) ^ 2).re • Λ • basis (Sum.inr 0) +
        ((helicityPhase c hE A : ℂ) ^ 2).im • Λ • basis (Sum.inr 1) +
        b • Λ • masslessMomentum c E (2 : Fin 3) := by
  obtain ⟨b, hb⟩ := exists_toLorentzGroup_smul_eq_axialRotation_helicityPhase_smul_add hE A
    (ε := basis (Sum.inr 0)) (minkowskiProduct_masslessMomentum_basis_inr_of_ne (by decide))
  refine ⟨b, ?_⟩
  rw [hb, toLorentzGroup_axialRotation_smul_basis_inr_zero, _root_.smul_add, _root_.smul_add,
    smul_comm Λ _ (basis (Sum.inr 0)), smul_comm Λ _ (basis (Sum.inr 1)), smul_comm Λ b]

/-- A little-group element `A` rotates the unit vector `e_y` along the y axis by the angle of the
square of its helicity phase, up to a multiple of the four-momentum `masslessMomentum c E 2`. Here
`c` is the speed of light and `E` the nonzero energy. Write `e_x` for the unit vector along the
x axis and `w` for the helicity phase of `A`. Then `A` sends `e_y` to
`-(w ^ 2).im e_x + (w ^ 2).re e_y` plus a multiple of the four-momentum. The lemma states this
after a further Lorentz transformation `Λ`, as in
`exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq`. -/
lemma exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_one_eq (hE : E ≠ 0)
    (Λ : LorentzGroup 3)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    ∃ b : ℝ, Λ • toLorentzGroup A.1 • (basis (Sum.inr 1) : Vector) =
      (-((helicityPhase c hE A : ℂ) ^ 2).im) • Λ • basis (Sum.inr 0) +
        ((helicityPhase c hE A : ℂ) ^ 2).re • Λ • basis (Sum.inr 1) +
        b • Λ • masslessMomentum c E (2 : Fin 3) := by
  obtain ⟨b, hb⟩ := exists_toLorentzGroup_smul_eq_axialRotation_helicityPhase_smul_add hE A
    (ε := basis (Sum.inr 1)) (minkowskiProduct_masslessMomentum_basis_inr_of_ne (by decide))
  refine ⟨b, ?_⟩
  rw [hb, toLorentzGroup_axialRotation_smul_basis_inr_one, _root_.smul_add, _root_.smul_add,
    smul_comm Λ _ (basis (Sum.inr 0)), smul_comm Λ _ (basis (Sum.inr 1)), smul_comm Λ b]

/-- The axial rotation of the phase `exp(i θ / 2)` lifts the rotation by the angle `θ` about the
z axis, the direction of motion. Its spatial part is the familiar rotation matrix. The angle `θ`
and `θ + 2 π` give phases of opposite sign: the axial rotations distinguish a rotation by `2 π`
from the identity, which is what half-integer helicities need. -/
lemma toLorentzGroup_axialRotation_circleExp_inr_inr (hE : E ≠ 0) (θ : ℝ) (i j : Fin 3) :
    (toLorentzGroup (axialRotation c hE (Circle.exp (θ / 2))).1).1 (Sum.inr i) (Sum.inr j) =
      !![Real.cos θ, -Real.sin θ, 0;
        Real.sin θ, Real.cos θ, 0;
        0, 0, 1] i j := by
  have hw : ((Circle.exp (θ / 2) : ℂ)) ^ 2 = Complex.exp (θ * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [toLorentzGroup_axialRotation_inr_inr, hw, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The axial rotation of the phase `exp(i θ / 2)` is the lift `Lorentz.SL2C.rotationAxis 2 θ` of
the rotation by the angle `θ` about the z axis. So the axial rotations are the spin rotations about
the direction of motion. -/
lemma axialRotation_circleExp_eq_rotationAxis (hE : E ≠ 0) (θ : ℝ) :
    (axialRotation c hE (Circle.exp (θ / 2))).1 = rotationAxis 2 θ := by
  ext i j
  rw [axialRotation_val, coe_rotationAxis_two, Circle.coe_exp]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The axial rotation of the phase `exp(i θ / 2)` lifts the exponential `exp(θ J₂)` of the
rotation generator about the z axis, Physlib's `lorentzAlgebra.rotation 2`. So the axial rotations
are the lifts of the rotations generated by the angular momentum along the direction of motion,
whose eigenvalues are the helicities. -/
lemma toLorentzGroup_axialRotation_circleExp (hE : E ≠ 0) (θ : ℝ) :
    (toLorentzGroup (axialRotation c hE (Circle.exp (θ / 2))).1).1 =
      NormedSpace.exp (θ • lorentzAlgebra.rotation 2).1 := by
  rw [axialRotation_circleExp_eq_rotationAxis, toLorentzGroup_rotationAxis]

/-!

## D. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The axial rotation of the phase `w` is the matrix `!![star w, 0; 0, w]` in any units of
energy and velocity. -/
lemma axialRotation_val_isDimensionallyCorrect (w : Circle) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, (axialRotation c hE w).1.1 = !![star (w : ℂ), 0; 0, (w : ℂ)]) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => axialRotation_val hE w, fun _ hE => axialRotation_val hE w⟩

/-- The axial rotation of the phase `w` is the Cayley–Klein element with parameters `star w` and
`0`, in any units of energy and velocity. -/
lemma axialRotation_eq_cayleyKlein_isDimensionallyCorrect (w : Circle) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, (axialRotation c hE w).1 = cayleyKlein (star (w : ℂ)) 0 (by simp)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => axialRotation_eq_cayleyKlein hE w,
    fun _ hE => axialRotation_eq_cayleyKlein hE w⟩

/-- The helicity phase of the axial rotation of a phase is that phase, in any units of energy and
velocity. -/
lemma helicityPhase_axialRotation_isDimensionallyCorrect (w : Circle) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, helicityPhase c hE (axialRotation c hE w) = w) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => helicityPhase_axialRotation hE w,
    fun _ hE => helicityPhase_axialRotation hE w⟩

/-- Different phases give different axial rotations, in any units of energy and velocity. -/
lemma axialRotation_injective_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, Function.Injective (axialRotation c hE)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => axialRotation_injective hE, fun _ hE => axialRotation_injective hE⟩

/-- The axial rotation depends continuously on its phase, in any units of energy and velocity. -/
lemma continuous_axialRotation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, Continuous (axialRotation c hE)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => continuous_axialRotation hE, fun _ hE => continuous_axialRotation hE⟩

/-- Conjugation by the axial rotation of phase `w` multiplies the parameter of a null rotation by
`w ^ 2`, in any units of energy and velocity. -/
lemma axialRotation_mul_nullRotation_mul_inv_isDimensionallyCorrect (w : Circle) (z : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0,
        axialRotation c hE w * nullRotation c hE z * (axialRotation c hE w)⁻¹ =
          nullRotation c hE ((w : ℂ) ^ 2 * z)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => axialRotation_mul_nullRotation_mul_inv hE w z,
    fun _ hE => axialRotation_mul_nullRotation_mul_inv hE w z⟩

/-- Every little-group element is a unique null rotation times the axial rotation of its helicity
phase, in any units of energy and velocity. -/
lemma existsUnique_eq_nullRotation_mul_axialRotation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        ∃! z : ℂ, A = nullRotation c hE z * axialRotation c hE (helicityPhase c hE A)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => existsUnique_eq_nullRotation_mul_axialRotation hE A,
    fun _ hE A => existsUnique_eq_nullRotation_mul_axialRotation hE A⟩

/-- The axial rotations lift rotations, in any units of energy and velocity. -/
lemma toLorentzGroup_axialRotation_mem_rotations_isDimensionallyCorrect (w : Circle) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, toLorentzGroup (axialRotation c hE w).1 ∈ Rotations 3) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => toLorentzGroup_axialRotation_mem_rotations hE w,
    fun _ hE => toLorentzGroup_axialRotation_mem_rotations hE w⟩

/-- The spatial part of the Lorentz transformation lifted by an axial rotation, in any units of
energy and velocity. -/
lemma toLorentzGroup_axialRotation_inr_inr_isDimensionallyCorrect (w : Circle) (i j : Fin 3) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0,
        (toLorentzGroup (axialRotation c hE w).1).1 (Sum.inr i) (Sum.inr j) =
          !![((w : ℂ) ^ 2).re, -((w : ℂ) ^ 2).im, 0;
            ((w : ℂ) ^ 2).im, ((w : ℂ) ^ 2).re, 0;
            0, 0, 1] i j) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => toLorentzGroup_axialRotation_inr_inr hE w i j,
    fun _ hE => toLorentzGroup_axialRotation_inr_inr hE w i j⟩

/-- The axial rotation of the phase `exp(i θ / 2)` lifts the rotation by the angle `θ` about the
z axis, in any units of energy and velocity. -/
lemma toLorentzGroup_axialRotation_circleExp_inr_inr_isDimensionallyCorrect (θ : ℝ)
    (i j : Fin 3) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0,
        (toLorentzGroup (axialRotation c hE (Circle.exp (θ / 2))).1).1 (Sum.inr i) (Sum.inr j) =
          !![Real.cos θ, -Real.sin θ, 0;
            Real.sin θ, Real.cos θ, 0;
            0, 0, 1] i j) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => toLorentzGroup_axialRotation_circleExp_inr_inr hE θ i j,
    fun _ hE => toLorentzGroup_axialRotation_circleExp_inr_inr hE θ i j⟩

end Vector

end Lorentz
