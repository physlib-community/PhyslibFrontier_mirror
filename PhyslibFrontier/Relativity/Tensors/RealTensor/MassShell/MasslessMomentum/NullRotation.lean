/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityPhase
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.LittleGroupRep
/-!

# The null rotations of the massless little group

## i. Overview

A massless particle of nonzero energy `E` moving along the z axis has the four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. Its little group in `SL(2, ℂ)` consists
of the matrices `!![star w, 0; z, w]` with `‖w‖ = 1` and `z` any complex number. This is the
double cover of the Euclidean group `ISO(2)` of the plane transverse to the motion.

In this module we define the null rotations, the little-group elements `!![1, 0; z, 1]`. They lift
Lorentz transformations that fix the null momentum. Each combines a boost along a transverse
direction with a rotation about a transverse axis. They play the role of the translations of the
plane, with the complex number `z` as the translation vector. Like translations, they add: the
null rotation by `z₁ + z₂` is the product of those by `z₁` and by `z₂`. They are exactly the
little-group elements of trivial helicity phase (`Lorentz.Vector.helicityPhase`).

In the Lorentz group, the null rotation by `z` keeps the combination `p⁰ - p³` of a four-vector
`p`. It shifts the transverse components `(p¹, p²)` by `-(p⁰ - p³) (z.re, z.im)`. For the
momentum along the z axis, `p⁰ - p³ = 0` and `p¹ = p² = 0`, so this momentum is fixed. A
polarization `ε` satisfying the Lorenz condition has `ε⁰ = ε³`. So a null rotation only adds a
multiple of the momentum to it. This is a gauge mode, so the photon's polarization is unchanged.

A little-group element of helicity phase `w` acts on the null rotations by conjugation. It turns
the null rotation by `z` into the one by `w ^ 2 * z`. The lift of the rotation by the angle `θ`
about the direction of motion has helicity phase `w = exp(i θ / 2)`. Conjugating by it rotates `z`
by the angle `θ`. This is how rotations act on translations in the Euclidean group. Every
little-group element is a null rotation times the diagonal matrix `!![star w, 0; 0, w]` of its
helicity phase `w`. Acting on a vector, the diagonal matrix comes first. So the lifted little
group is the semidirect product of the null rotations and the circle.

This matters for Wigner's classification. In a unitary representation, the null rotations act by
commuting unitary operators. Either they act trivially, which gives the particles of definite
helicity, or they do not, which gives the continuous-spin particles. In the second case the null
rotations act by phases fixed by a nonzero transverse vector. Since rotations act on them by
`z ↦ w ^ 2 * z`, this vector can point in any direction on a circle of fixed length.

## ii. Key results

- `Lorentz.Vector.nullRotation` : the null rotation by a complex number, as an element of the
  lifted massless little group.
- `Lorentz.Vector.nullRotation_add` : null rotations compose like translations of the plane.
- `Lorentz.Vector.helicityPhase_eq_one_iff_exists_nullRotation` : the elements of trivial helicity
  phase are exactly the null rotations.
- `Lorentz.Vector.mul_nullRotation_mul_inv` : conjugation by a little-group element of helicity
  phase `w` multiplies the parameter of a null rotation by `w ^ 2`.
- `Lorentz.Vector.exists_eq_nullRotation_mul` : every little-group element is a null rotation
  times the diagonal matrix of its helicity phase, in that order.
- `Lorentz.Vector.toLorentzGroup_nullRotation` : the explicit Lorentz matrix lifted by a null
  rotation.
- `Lorentz.Vector.toLorentzGroup_nullRotation_smul` : a null rotation changes a polarization
  satisfying the Lorenz condition only by a multiple of the null momentum, a gauge mode.
- `Lorentz.Vector.littleGroupRep_nullRotation` : so the null rotations act trivially on the
  polarizations of a photon.

## iii. Table of contents

- A. The null rotations
- B. Null rotations and the helicity phase
- C. The null rotations in the Lorentz group
- D. Independence of units

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the massless little group as the Euclidean group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the gauge equivalence `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The null rotations

-/

/-- The null rotation by a complex number `z`, the matrix `!![1, 0; z, 1]`. It is an element of
the little group in `SL(2, ℂ)` of a massless particle of nonzero energy `E` moving along the
z axis, with `c` the speed of light. In the little group, the double cover of the Euclidean group
`ISO(2)`, it plays the role of the translation of the plane by `z`. -/
noncomputable def nullRotation (c : SpeedOfLight) (hE : E ≠ 0) (z : ℂ) :
    (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup :=
  ⟨⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two_of]⟩,
    (mem_comap_stabilizer_masslessMomentum_iff hE _).mpr ⟨rfl, by simp⟩⟩

/-- The null rotation by `z` is the matrix `!![1, 0; z, 1]`. -/
@[simp]
lemma nullRotation_val (hE : E ≠ 0) (z : ℂ) :
    (nullRotation c hE z).1.1 = !![1, 0; z, 1] := rfl

/-- The null rotation by zero is the identity. -/
@[simp]
lemma nullRotation_zero (hE : E ≠ 0) : nullRotation c hE 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Null rotations compose like translations of the plane: the null rotation by `z₁ + z₂` is the
product of those by `z₁` and by `z₂`. -/
lemma nullRotation_add (hE : E ≠ 0) (z₁ z₂ : ℂ) :
    nullRotation c hE (z₁ + z₂) = nullRotation c hE z₁ * nullRotation c hE z₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The inverse of the null rotation by `z` is the null rotation by `-z`. -/
lemma nullRotation_neg (hE : E ≠ 0) (z : ℂ) :
    nullRotation c hE (-z) = (nullRotation c hE z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← nullRotation_add, neg_add_cancel, nullRotation_zero]

/-- Different complex numbers give different null rotations. -/
lemma nullRotation_injective (hE : E ≠ 0) : Function.Injective (nullRotation c hE) := by
  intro z₁ z₂ h
  simpa using congrFun (congrFun (congrArg (fun A => A.1.1) h) 1) 0

/-!

## B. Null rotations and the helicity phase

-/

/-- The little-group elements with trivial helicity phase are exactly the null rotations. So the
null rotations form the kernel of the helicity phase. They act trivially on a particle of
definite helicity. -/
lemma helicityPhase_eq_one_iff_exists_nullRotation (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    helicityPhase c hE A = 1 ↔ ∃ z : ℂ, nullRotation c hE z = A := by
  rw [helicityPhase_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext (Subtype.ext hz.symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

/-- Every null rotation has trivial helicity phase. -/
@[simp]
lemma helicityPhase_nullRotation (hE : E ≠ 0) (z : ℂ) :
    helicityPhase c hE (nullRotation c hE z) = 1 :=
  (helicityPhase_eq_one_iff_exists_nullRotation hE _).mpr ⟨z, rfl⟩

/-- Conjugating the null rotation by `z` with a little-group element of helicity phase `w` gives
the null rotation by `w ^ 2 * z`. The lift of the rotation by the angle `θ` about the direction of
motion has helicity phase `w = exp(i θ / 2)`. Conjugating by it rotates `z` by the angle `θ`. So
the rotations act on the null rotations as they act on the translations of the plane in the
Euclidean group `ISO(2)`. -/
lemma mul_nullRotation_mul_inv (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (z : ℂ) :
    A * nullRotation c hE z * A⁻¹ =
      nullRotation c hE ((helicityPhase c hE A : ℂ) ^ 2 * z) := by
  obtain ⟨w, y, -, h⟩ := (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A.1).mp A.2
  have hww : starRingEnd ℂ w * w = 1 := by
    simpa [h] using conj_helicityPhase_mul_helicityPhase hE A
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Subtype.ext ?_)
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, nullRotation_val,
    helicityPhase_apply, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(w * z)) * hww

/-- Every element of the lifted massless little group is the product of a null rotation and the
diagonal matrix `!![star w, 0; 0, w]` of its helicity phase `w`. Acting on a vector, the
diagonal matrix comes first, and lifts a rotation about the direction of motion. The null
rotation comes second. The null rotation is unique, by
`nullRotation_injective`. So the little group is the semidirect product of the null rotations
and the circle of helicity phases. -/
lemma exists_eq_nullRotation_mul (hE : E ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) :
    ∃ z : ℂ, A.1.1 = (nullRotation c hE z).1.1 *
      !![star (helicityPhase c hE A : ℂ), 0; 0, (helicityPhase c hE A : ℂ)] := by
  obtain ⟨w, y, -, h⟩ := (mem_comap_stabilizer_masslessMomentum_iff_exists_eq hE A.1).mp A.2
  have hww : starRingEnd ℂ w * w = 1 := by
    simpa [h] using conj_helicityPhase_mul_helicityPhase hE A
  refine ⟨y * w, ?_⟩
  rw [helicityPhase_apply, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-y) * hww

/-!

## C. The null rotations in the Lorentz group

-/

/-- The Lorentz transformation lifted by the null rotation by `z`. It sends a four-vector with
components `(p⁰, p¹, p², p³)` to the one with components
- `p⁰ + ‖z‖ ^ 2 / 2 * (p⁰ - p³) - (z.re * p¹ + z.im * p²)`,
- `p¹ - z.re * (p⁰ - p³)`,
- `p² - z.im * (p⁰ - p³)`,
- `p³ + ‖z‖ ^ 2 / 2 * (p⁰ - p³) - (z.re * p¹ + z.im * p²)`.

It keeps the light-cone combination `p⁰ - p³`, and so fixes the momentum along the z axis. It
shifts the transverse components `(p¹, p²)` by `-(p⁰ - p³) (z.re, z.im)`. This is how the null
rotations act as translations of the transverse plane. The matrix is written in blocks:
time–time, time–space, space–time and space–space. -/
lemma toLorentzGroup_nullRotation (hE : E ≠ 0) (z : ℂ) :
    (toLorentzGroup (nullRotation c hE z).1).1 = Matrix.fromBlocks
      !![1 + ‖z‖ ^ 2 / 2] !![-z.re, -z.im, -(‖z‖ ^ 2 / 2)]
      !![-z.re; -z.im; ‖z‖ ^ 2 / 2]
      !![1, 0, z.re; 0, 1, z.im; -z.re, -z.im, 1 - ‖z‖ ^ 2 / 2] := by
  ext μ ν
  apply Complex.ofReal_injective
  rw [toLorentzGroup_eq_trace, PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply] <;>
    ring

/-- The null rotation by `z` acting on a four-vector `ε` with `⟪masslessMomentum c E 2, ε⟫ₘ = 0`,
such as a polarization satisfying the Lorenz condition. It adds to `ε` a multiple of the null
vector `basis (Sum.inl 0) + basis (Sum.inr 2)` along the momentum, with the coefficient
`-(z.re * ε (Sum.inr 0) + z.im * ε (Sum.inr 1))`. So a null rotation changes a polarization only
by a gauge transformation. -/
lemma toLorentzGroup_nullRotation_smul (hE : E ≠ 0) (z : ℂ) {ε : Vector}
    (hε : ⟪masslessMomentum c E (2 : Fin 3), ε⟫ₘ = 0) :
    toLorentzGroup (nullRotation c hE z).1 • ε = ε +
      (-(z.re * ε (Sum.inr 0) + z.im * ε (Sum.inr 1))) •
        (basis (Sum.inl 0) + basis (Sum.inr 2)) := by
  have hε' : ε (Sum.inl 0) = ε (Sum.inr 2) := by
    rw [minkowskiProduct_masslessMomentum] at hε
    exact sub_eq_zero.mp ((mul_eq_zero.mp hε).resolve_left (div_ne_zero hE c.val_ne_zero))
  ext μ
  rw [smul_eq_sum, Fintype.sum_sum_type, toLorentzGroup_nullRotation]
  rcases μ with μ | μ <;> fin_cases μ <;>
    simp [Fin.sum_univ_three, basis_apply, hε'] <;> ring

/-- The null rotations act trivially on the polarizations of a photon of nonzero energy moving
along the z axis. A null rotation adds a multiple of the four-momentum to a polarization
satisfying the Lorenz condition (`Lorentz.Vector.toLorentzGroup_nullRotation_smul`). This is a
gauge transformation, so the class of the polarization does not change. -/
lemma littleGroupRep_nullRotation (hE : E ≠ 0) (z : ℂ) :
    PolarizationSpace.littleGroupRep (masslessMomentum c E (2 : Fin 3)) (nullRotation c hE z) =
      1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨ε, hε, rfl⟩ := PolarizationSpace.exists_mk_eq x
  rw [PolarizationSpace.littleGroupRep_mk, one_apply_eq_self, PolarizationSpace.mk_eq_mk_iff hε]
  refine ⟨-(z.re * ε (Sum.inr 0) + z.im * ε (Sum.inr 1)) / (E / c.val), ?_⟩
  rw [toLorentzGroup_nullRotation_smul hE z hε, masslessMomentum_eq_smul, smul_smul,
    div_mul_cancel₀ _ (div_ne_zero hE c.val_ne_zero)]

/-!

## D. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The null rotation by `z` is the matrix `!![1, 0; z, 1]` in any units of energy and
velocity. -/
lemma nullRotation_val_isDimensionallyCorrect (z : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, (nullRotation c hE z).1.1 = !![1, 0; z, 1]) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => nullRotation_val hE z, fun _ hE => nullRotation_val hE z⟩

/-- The null rotation by zero is the identity in any units of energy and velocity. -/
lemma nullRotation_zero_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, nullRotation c hE 0 = 1) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => nullRotation_zero hE, fun _ hE => nullRotation_zero hE⟩

/-- Null rotations compose like translations of the plane in any units of energy and
velocity. -/
lemma nullRotation_add_isDimensionallyCorrect (z₁ z₂ : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0,
        nullRotation c hE (z₁ + z₂) = nullRotation c hE z₁ * nullRotation c hE z₂) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => nullRotation_add hE z₁ z₂, fun _ hE => nullRotation_add hE z₁ z₂⟩

/-- The inverse of a null rotation is the null rotation by the opposite number, in any units of
energy and velocity. -/
lemma nullRotation_neg_isDimensionallyCorrect (z : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, nullRotation c hE (-z) = (nullRotation c hE z)⁻¹) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => nullRotation_neg hE z, fun _ hE => nullRotation_neg hE z⟩

/-- Different complex numbers give different null rotations, in any units of energy and
velocity. -/
lemma nullRotation_injective_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, Function.Injective (nullRotation c hE)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => nullRotation_injective hE, fun _ hE => nullRotation_injective hE⟩

/-- The elements of trivial helicity phase are the null rotations, in any units of energy and
velocity. -/
lemma helicityPhase_eq_one_iff_exists_nullRotation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        helicityPhase c hE A = 1 ↔ ∃ z : ℂ, nullRotation c hE z = A) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => helicityPhase_eq_one_iff_exists_nullRotation hE A,
    fun _ hE A => helicityPhase_eq_one_iff_exists_nullRotation hE A⟩

/-- Every null rotation has trivial helicity phase in any units of energy and velocity. -/
lemma helicityPhase_nullRotation_isDimensionallyCorrect (z : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ hE : E.val ≠ 0, helicityPhase c hE (nullRotation c hE z) = 1) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE => helicityPhase_nullRotation hE z,
    fun _ hE => helicityPhase_nullRotation hE z⟩

/-- Conjugation by a little-group element of helicity phase `w` multiplies the parameter of a
null rotation by `w ^ 2`, in any units of energy and velocity. -/
lemma mul_nullRotation_mul_inv_isDimensionallyCorrect (z : ℂ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        A * nullRotation c hE z * A⁻¹ =
          nullRotation c hE ((helicityPhase c hE A : ℂ) ^ 2 * z)) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => mul_nullRotation_mul_inv hE A z,
    fun _ hE A => mul_nullRotation_mul_inv hE A z⟩

/-- Every little-group element is a null rotation times the diagonal matrix of its helicity
phase, in that order, in any units of energy and velocity. -/
lemma exists_eq_nullRotation_mul_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (E : WithDim
      (M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹)) ℝ) =>
      ∀ (hE : E.val ≠ 0) (A : (MulAction.stabilizer (restricted 3)
        (masslessMomentum c E.val (2 : Fin 3))).comap toRestrictedLorentzGroup),
        ∃ z : ℂ, A.1.1 = (nullRotation c hE z).1.1 *
          !![star (helicityPhase c hE A : ℂ), 0; 0, (helicityPhase c hE A : ℂ)]) := by
  intro u v
  funext c E
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hE A => exists_eq_nullRotation_mul hE A,
    fun _ hE A => exists_eq_nullRotation_mul hE A⟩

end Vector

end Lorentz
