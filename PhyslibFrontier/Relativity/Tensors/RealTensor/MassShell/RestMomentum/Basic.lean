/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Generalized
public import Physlib.Relativity.LorentzGroup.Rotations
public import Physlib.Relativity.SL2C.Cover
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PauliMatrix
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.Basic
/-!

# The four-momentum at rest

## i. Overview

A particle of mass `m` at rest has four-momentum `(m c, 0)`. Its energy is `m c²` and it has no
momentum. This is the standard momentum of the massive momentum orbit in Wigner's classification
of the particles. The Lorentz transformations that fix it form the little group of a massive
particle.

In this module we define the four-momentum at rest and show that, for a positive mass, it lies on
the mass shell. Its Minkowski product with a four-vector is `m c` times the time component of
that four-vector. So for a nonzero mass, a polarization satisfies the Lorenz condition at rest
exactly when it has no time component. The rest momentum does not satisfy its own Lorenz
condition, so no two polarizations at rest are gauge equivalent. A real polarization at rest is
therefore the same as a real spatial vector.

A boost from rest gives the four-momentum of a particle moving with any given four-velocity. So
every four-momentum on the mass shell is obtained from the four-momentum at rest by a boost. The
mass shell is therefore the orbit of the four-momentum at rest under the restricted Lorentz group.

For a four-momentum `p` on the mass shell, the sum `p + restMomentum c m` is timelike, with
Minkowski square `2 m c (p⁰ + m c)`. In 3+1 dimensions this gives the boost from rest to `p` as
an explicit `SL(2, ℂ)` matrix. Write `P` for the matrix `p⁰ - p⃗·σ⃗` of `p`. At rest this matrix
is `m c` times the identity. So the matrix `X` of `p + restMomentum c m` is `P` plus `m c` times
the identity. On the mass shell it obeys `X * X = 2 (p⁰ + m c) P`. Dividing `X` by the square root
of the Minkowski square of `p + restMomentum c m` therefore gives a square root of `P / (m c)`.
This matrix is the boost from rest to `p`.

For nonzero mass, the spatial rotations are exactly the transformations in the restricted
Lorentz group that leave the four-momentum at rest unchanged. They form the massive little group.
In 3+1 dimensions, the double cover of the restricted Lorentz group is `SL(2, ℂ)`.
The preimage of the rotation group is `SU(2)`, whose representations describe massive spin.
It contains the lifted rotations about the coordinate axes, `Lorentz.SL2C.rotationAxis`.
Sending each lifted little-group matrix to its Lorentz transformation is a group homomorphism
into the rotation group, `Lorentz.Vector.littleGroupToRotations`. The spatial block of that
transformation is a real orthogonal matrix, which acts on the spin states of a massive particle
of spin one. Conjugating the matrix `w⃗·σ⃗` of a spatial vector by a lifted little-group matrix
rotates `w⃗` by this orthogonal matrix.

For positive mass, the negative-energy massive shell is the orbit of `-restMomentum c m`.

## ii. Key results

- `Lorentz.Vector.restMomentum` : the four-momentum of the particle at rest.
- `Lorentz.Vector.minkowskiProduct_restMomentum_self` : the Minkowski square of the four-momentum
  at rest is the square of the product of the mass and the speed of light, for every mass.
- `Lorentz.Vector.minkowskiProduct_restMomentum_eq_zero_iff` : for a nonzero mass, a four-vector
  satisfies the Lorenz condition at rest exactly when it has no time component.
- `Lorentz.Vector.bijective_lift_spatialCLM_restMomentum` : for a nonzero mass, a real polarization
  at rest is determined by its spatial part, and every real spatial vector occurs.
- `Lorentz.Vector.restMomentum_mem_massShell` : for a positive mass, the four-momentum at rest is
  on the mass shell.
- `Lorentz.Vector.generalizedBoost_smul_restMomentum` : a boost from rest gives the four-momentum of
  a particle moving with any given four-velocity.
- `Lorentz.Vector.massShell_eq_orbit_restMomentum` : for a positive mass, the mass shell is the
  orbit of the four-momentum at rest under the restricted Lorentz group.
- `Lorentz.Vector.minkowskiProduct_add_restMomentum_self` : the Minkowski square of a four-momentum
  on the mass shell plus the rest momentum.
- `Lorentz.Vector.sum_restMomentum_smul_pauliSelfAdjoint'` : at rest the matrix of the
  four-momentum is `m c` times the identity.
- `Lorentz.Vector.sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self` : the square of the
  matrix of a four-momentum `p` on the mass shell plus the rest momentum.
- `Lorentz.Vector.inv_sqrt_smul_sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self` : that
  matrix, normalized, is a square root of `(p⁰ - p⃗·σ⃗) / (m c)`, the boost from rest to `p`.
- `Lorentz.Vector.stabilizer_restMomentum` : the massive little group consists of rotations.
- `Lorentz.Vector.mem_comap_stabilizer_restMomentum_iff` : the lifted little group is `SU(2)`.
- `Lorentz.Vector.rotationAxis_mem_comap_stabilizer_restMomentum` : the lifted rotations about the
  coordinate axes lie in the lifted little group.
- `Lorentz.Vector.littleGroupToRotations` : the group homomorphism sending a lifted little-group
  matrix to its Lorentz transformation, a rotation.
- `Lorentz.Vector.of_toLorentzGroup_inr_inr_eq_map` : the spatial block of that Lorentz
  transformation is the rotation matrix given by `LorentzGroup.ofSpecialOrthogonal`.
- `Lorentz.Vector.of_toLorentzGroup_inr_inr_mem_unitaryGroup` : that spatial block, read as a
  complex matrix, is unitary.
- `Lorentz.Vector.mul_sum_pauliMatrix_mul_conjTranspose` : conjugating `w⃗·σ⃗` by a lifted
  little-group matrix rotates the vector `w⃗` by that spatial block.
- `Lorentz.Vector.orbit_neg_restMomentum` : for `0 < m`, the orbit of `-restMomentum c m` is
  the negative-energy shell `-(massShell c m)`.

## iii. Table of contents

- A. The four-momentum at rest
- B. Boosts
- C. The matrix of the boost from rest
- D. The massive little group
- E. The negative-energy massive orbit

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Proca action, section Equation, the Lorenz condition of a massive vector field as a
  consequence of its field equations. <https://en.wikipedia.org/wiki/Proca_action#Equation>.
  [ref: wikipedia_proca_action]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ} {p : Vector d}

/-!

## A. The four-momentum at rest

-/

/-- The four-momentum `(m c, 0)` of a particle of mass `m` at rest: its energy is `m c²` and it has
no momentum. -/
noncomputable def restMomentum (c : SpeedOfLight) (m : ℝ) : Vector d :=
  (m * c.val) • basis (Sum.inl 0)

/-- At rest the four-momentum points along the time axis, with coefficient `m c`. -/
lemma restMomentum_eq_smul_basis :
    (restMomentum c m : Vector d) = (m * c.val) • basis (Sum.inl 0) := rfl

open Dimension UnitDependent LTMCTUnitChoices

/-- The rest four-momentum scales as mass times velocity under a change of units. -/
lemma restMomentum_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (⟨restMomentum c m.val⟩ : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d))) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  apply WithDim.ext
  simp only [scaleUnit_apply_fun, WithDim.scaleUnit_val, restMomentum_eq_smul_basis,
    SpeedOfLight.scaleUnit_val, NNReal.smul_def, smul_eq_mul, smul_smul]
  rw [mul_mul_mul_comm, ← NNReal.coe_mul, ← map_mul, ← mul_assoc, ← NNReal.coe_mul,
    dimScale_mul_symm, NNReal.coe_one, one_mul]

/-- The time component of the four-momentum at rest is `m c`: the particle's energy is `m c²`. -/
@[simp]
lemma timeComponent_restMomentum : (restMomentum c m : Vector d).timeComponent = m * c.val := by
  rw [restMomentum_eq_smul_basis, timeComponent_smul, timeComponent_basis_sum_inl, mul_one]

/-- A particle at rest has no momentum. -/
@[simp]
lemma spatialPart_restMomentum : (restMomentum c m : Vector d).spatialPart = 0 := by
  rw [restMomentum_eq_smul_basis, spatialPart_smul, spatialPart_basis_inl, _root_.smul_zero]

/-- The Minkowski square of the four-momentum at rest is the square of the product of the mass and
the speed of light `c`, for every mass `m`. -/
lemma minkowskiProduct_restMomentum_self :
    ⟪(restMomentum c m : Vector d), restMomentum c m⟫ₘ = (m * c.val) ^ 2 := by
  rw [minkowskiProduct_self_eq_sq_sub, timeComponent_restMomentum, spatialPart_restMomentum,
    norm_zero, zero_pow two_ne_zero, sub_zero]

/-- The Minkowski square of the four-momentum at rest is the square of the product of the mass and
the speed of light in any units of mass and velocity. -/
lemma minkowskiProduct_restMomentum_self_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      ⟪(restMomentum c m.val : Vector d), restMomentum c m.val⟫ₘ = (m.val * c.val) ^ 2) := by
  intro u v
  funext c m
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, minkowskiProduct_restMomentum_self]

/-- The Minkowski product of the four-momentum at rest with a four-vector `v` is the mass `m` times
the speed of light `c` times the time component of `v`. -/
lemma minkowskiProduct_restMomentum_left (v : Vector d) :
    ⟪(restMomentum c m : Vector d), v⟫ₘ = m * c.val * v.timeComponent := by
  rw [restMomentum_eq_smul_basis, minkowskiProduct_smul_left, minkowskiProduct_basis_inl_left]

/-- The Minkowski product of the four-momentum at rest with a four-vector `v` is the mass times the
speed of light times the time component of `v`, in any units of mass and velocity. -/
lemma minkowskiProduct_restMomentum_left_isDimensionallyCorrect (d : ℕ) (v : Vector d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      ⟪(restMomentum c m.val : Vector d), v⟫ₘ = m.val * c.val * v.timeComponent) := by
  intro u u'
  funext c m
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, minkowskiProduct_restMomentum_left]

/-- For a particle of nonzero mass `m` at rest, a four-vector `v` satisfies the Lorenz condition
`⟪restMomentum c m, v⟫ₘ = 0` exactly when its time component vanishes. Here `c` is the speed of
light. -/
lemma minkowskiProduct_restMomentum_eq_zero_iff (hm : m ≠ 0) (v : Vector d) :
    ⟪(restMomentum c m : Vector d), v⟫ₘ = 0 ↔ v.timeComponent = 0 := by
  rw [minkowskiProduct_restMomentum_left, mul_eq_zero,
    or_iff_right (mul_ne_zero hm c.val_ne_zero)]

/-- For a nonzero mass, a four-vector satisfies the Lorenz condition at rest exactly when its time
component vanishes, in any units of mass and velocity. -/
lemma minkowskiProduct_restMomentum_eq_zero_iff_isDimensionallyCorrect (d : ℕ) (v : Vector d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (m.val ≠ 0 → (⟪(restMomentum c m.val : Vector d), v⟫ₘ = 0 ↔ v.timeComponent = 0))) := by
  intro u u'
  funext c m
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ hm => minkowskiProduct_restMomentum_eq_zero_iff hm v,
    fun _ hm => minkowskiProduct_restMomentum_eq_zero_iff hm v⟩

open PolarizationSpace in
/-- For a particle of nonzero mass at rest, a real polarization is determined by its spatial part,
and every real spatial vector is the spatial part of some polarization. -/
lemma bijective_lift_spatialCLM_restMomentum (hm : m ≠ 0) :
    Function.Bijective (lift (k := (restMomentum c m : Vector 3)) (spatialCLM 3).toLinearMap
      (by exact spatialPart_restMomentum)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
    rw [PolarizationSpace.lift_mk, ContinuousLinearMap.coe_coe] at hx
    have h0 : ε = 0 := eq_zero_of_timeComponent_of_spatialPart
      ((minkowskiProduct_restMomentum_eq_zero_iff hm ε).1 hε) hx
    exact (PolarizationSpace.mk_eq_zero_iff hε).2 ⟨0, by rw [h0, zero_smul]⟩
  · refine ⟨PolarizationSpace.mk _ (⟨Sum.elim 0 x⟩ : Vector 3)
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (by rfl)), ?_⟩
    rw [PolarizationSpace.lift_mk]
    ext i
    rfl

/-- For a positive mass, the four-momentum at rest is on the mass shell. -/
lemma restMomentum_mem_massShell (hm : 0 < m) : (restMomentum c m : Vector d) ∈ massShell c m :=
  ⟨minkowskiProduct_restMomentum_self, by simpa using mul_pos hm c.pos⟩

/-!

## B. Boosts

-/

/-- The four-momentum at rest is `m c` times the four-velocity of the particle at rest. -/
lemma restMomentum_eq_smul_velocity_zero :
    (restMomentum c m : Vector d) = (m * c.val) • (0 : Velocity d).1 := rfl

/-- Boosting a particle at rest to the four-velocity `u` gives the four-momentum `m c u`. -/
lemma generalizedBoost_smul_restMomentum (u : Velocity d) :
    LorentzGroup.generalizedBoost 0 u • restMomentum c m = (m * c.val) • u.1 := by
  rw [restMomentum_eq_smul_velocity_zero, ← actionCLM_apply, map_smul, actionCLM_apply,
    LorentzGroup.generalizedBoost_apply_fst]

/-- For a positive mass, every four-momentum on the mass shell is obtained from the four-momentum at
rest by a boost. -/
lemma exists_generalizedBoost_smul_restMomentum_eq (hm : 0 < m) (hp : p ∈ massShell c m) :
    ∃ u : Velocity d, LorentzGroup.generalizedBoost 0 u • restMomentum c m = p := by
  refine ⟨⟨_, inv_smul_mem_velocity_of_mem_massShell hm hp⟩, ?_⟩
  rw [generalizedBoost_smul_restMomentum, smul_inv_smul₀ (mul_pos hm c.pos).ne']

/-- For a positive mass, the mass shell is the orbit of the four-momentum at rest under the
restricted Lorentz group, the proper orthochronous Lorentz transformations. -/
lemma massShell_eq_orbit_restMomentum (hm : 0 < m) :
    (massShell c m : Set (Vector d)) =
      MulAction.orbit (LorentzGroup.restricted d) (restMomentum c m) := by
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_generalizedBoost_smul_restMomentum_eq hm hp
    exact ⟨⟨_, LorentzGroup.generalizedBoost_mem_restricted 0 u⟩, hu⟩
  · rintro ⟨Λ, rfl⟩
    exact lorentzGroup_smul_mem_massShell (LorentzGroup.isOrthochronous_of_restricted Λ)
      (restMomentum_mem_massShell hm)

/-- For a four-momentum `p` on the positive-energy mass shell of mass `m`, the sum of `p` and the
rest momentum has Minkowski square `2 m c (p⁰ + m c)`, with `c` the speed of light. This fixes
the normalization of the standard boost from rest to `p`, `Lorentz.ISL2C.standardBoost`. -/
lemma minkowskiProduct_add_restMomentum_self (hp : p ∈ massShell c m) :
    ⟪p + restMomentum c m, p + restMomentum c m⟫ₘ =
      2 * (m * c.val) * (p.timeComponent + m * c.val) := by
  rw [minkowskiProduct_add_self, minkowskiProduct_self_eq_of_mem_massShell hp,
    restMomentum_eq_smul_basis, minkowskiProduct_smul_self, map_smul,
    minkowskiProduct_basis_right, minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0]
  simp only [one_mul, smul_eq_mul, basis_apply, ↓reduceIte, mul_one,
    timeComponent_eq_apply_inl_zero]
  ring

/-- For a positive mass `m`, the sum of a four-momentum on the positive-energy mass shell and the
rest momentum is timelike: its Minkowski square is positive. -/
lemma minkowskiProduct_add_restMomentum_self_pos (hm : 0 < m) (hp : p ∈ massShell c m) :
    0 < ⟪p + restMomentum c m, p + restMomentum c m⟫ₘ := by
  rw [minkowskiProduct_add_restMomentum_self hp]
  have := timeComponent_pos_of_mem_massShell hp
  have := c.pos
  positivity

/-!

## C. The matrix of the boost from rest

-/

open PauliMatrix SL2C

/-- The matrix `q⁰ - q⃗·σ⃗` of the rest momentum `q = (m c, 0)` is `m c` times the identity, where
`m` is the mass and `c` the speed of light. So the action `P ↦ A P Aᴴ` of a unitary `SL(2, ℂ)`
matrix `A` leaves it unchanged. -/
lemma sum_restMomentum_smul_pauliSelfAdjoint' :
    ∑ μ, (restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1 = (m * c.val) • 1 := by
  have hspace : (fun i => (restMomentum c m : Vector 3) (Sum.inr i)) = 0 := by
    funext i
    simp [restMomentum_eq_smul_basis, basis_apply]
  rw [sum_pauliSelfAdjoint'_eq_smul_one_sub_vectorMatrix, hspace, vectorMatrix_zero, sub_zero,
    ← timeComponent_eq_apply_inl_zero, timeComponent_restMomentum]

/-- Adding the rest momentum to a four-momentum `p` adds the identity, times the product of the
mass `m` and the speed of light `c`, to the matrix `p⁰ - p⃗·σ⃗` of `p`. -/
lemma sum_add_restMomentum_smul_pauliSelfAdjoint' (p : Vector 3) :
    ∑ μ, (p + restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1 =
      ∑ μ, p μ • (pauliSelfAdjoint' μ).1 + (m * c.val) • 1 := by
  rw [← sum_restMomentum_smul_pauliSelfAdjoint', ← Finset.sum_add_distrib]
  simp only [apply_add, add_smul]

/-- Let `p` be a four-momentum on the positive-energy mass shell of mass `m`, with `c` the speed
of light. Write `P` for its matrix `p⁰ - p⃗·σ⃗`. Write `X = P + m c` for the matrix of `p` plus the
rest momentum. Then `X * X = 2 (p⁰ + m c) P`. The factor `2 (p⁰ + m c)` is the Minkowski square
of `p` plus the rest momentum, divided by `m c`. -/
lemma sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self {p : Vector 3}
    (hp : p ∈ massShell c m) :
    (∑ μ, (p + restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1) *
        ∑ μ, (p + restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1 =
      (2 * (p.timeComponent + m * c.val)) • ∑ μ, p μ • (pauliSelfAdjoint' μ).1 := by
  rw [sum_pauliSelfAdjoint'_mul_self, minkowskiProduct_add_restMomentum_self hp,
    sum_add_restMomentum_smul_pauliSelfAdjoint', timeComponent_add, timeComponent_restMomentum]
  module

/-- Let `p` be a four-momentum on the positive-energy mass shell of a positive mass `m`, with `c`
the speed of light. Write `P` for its matrix `p⁰ - p⃗·σ⃗`. Let `q` be the rest momentum. Let `X`
be the matrix of `p + q`. Then `B = X / √⟪p + q, p + q⟫ₘ` squares to `P / (m c)`. So `B` is a
square root of `P / (m c)`. It is the boost from rest to `p`, `Lorentz.ISL2C.standardBoost`. -/
lemma inv_sqrt_smul_sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self (hm : 0 < m)
    {p : Vector 3} (hp : p ∈ massShell c m) :
    ((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
        ∑ μ, (p + restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1) *
      ((((√⟪p + restMomentum c m, p + restMomentum c m⟫ₘ : ℝ) : ℂ)⁻¹) •
        ∑ μ, (p + restMomentum c m : Vector 3) μ • (pauliSelfAdjoint' μ).1) =
      (m * c.val)⁻¹ • ∑ μ, p μ • (pauliSelfAdjoint' μ).1 := by
  rw [smul_mul_smul_comm, sum_add_restMomentum_smul_pauliSelfAdjoint'_mul_self hp]
  have hpos := minkowskiProduct_add_restMomentum_self_pos hm hp
  rw [minkowskiProduct_add_restMomentum_self hp] at hpos ⊢
  have hsq := Real.sq_sqrt hpos.le
  generalize √(2 * (m * c.val) * (p.timeComponent + m * c.val)) = r at hsq ⊢
  have hr : (r : ℂ) ≠ 0 := by
    rintro h
    rw [Complex.ofReal_eq_zero.mp h, zero_pow two_ne_zero] at hsq
    exact hpos.ne hsq
  have hsqC : (r : ℂ) ^ 2 = 2 * (m * c.val) * (p.timeComponent + m * c.val) := by
    exact_mod_cast hsq
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc0 : (c.val : ℂ) ≠ 0 := by exact_mod_cast c.pos.ne'
  match_scalars
  simp only [Complex.coe_algebraMap]
  field_simp
  linear_combination -hsqC

/-!

## D. The massive little group

-/

open LorentzGroup

/-- A proper orthochronous Lorentz transformation fixes the four-momentum of a massive particle
at rest precisely when it is a spatial rotation. The nonzero mass lets us cancel the factor
`m c` and test whether the transformation fixes the time direction. -/
lemma smul_restMomentum_eq_self_iff (hm : m ≠ 0) (Λ : restricted d) :
    Λ • (restMomentum c m : Vector d) = restMomentum c m ↔ Λ.1 ∈ Rotations d := by
  rw [Subgroup.smul_def, restMomentum_eq_smul_basis, ← actionCLM_apply, map_smul, actionCLM_apply,
    (smul_right_injective (Vector d) (mul_ne_zero hm c.pos.ne')).eq_iff, mem_rotations_iff,
    and_iff_left Λ.2.1]
  exact toVector_eq_basis_iff_timeComponent_eq_one Λ.1

/-- The massive little group in the restricted Lorentz group consists of all spatial rotations. -/
lemma stabilizer_restMomentum (hm : m ≠ 0) (c : SpeedOfLight) :
    MulAction.stabilizer (restricted d) (restMomentum c m : Vector d) =
      (Rotations d).comap (restricted d).subtype := by
  ext Λ
  exact smul_restMomentum_eq_self_iff hm Λ

/-- Changing the units of mass and velocity leaves the little group unchanged. -/
lemma stabilizer_restMomentum_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      MulAction.stabilizer (restricted d) (restMomentum c m.val : Vector d)) := by
  rw [isDimensionallyCorrect_fun_iff]
  intro u v c
  funext m
  rw [scaleUnit_apply_fun_left, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
  by_cases hm : m.val = 0
  · simp [hm, restMomentum_eq_smul_basis]
  rw [stabilizer_restMomentum hm, stabilizer_restMomentum
    (mul_ne_zero (NNReal.coe_ne_zero.mpr (dimScale_pos v u M𝓭).ne') hm)]

open MatrixGroups

/-- For a particle of nonzero mass, the `SL(2, ℂ)` matrices that leave its rest momentum
unchanged form `SU(2)`. Its irreducible representations label the possible spins. -/
lemma mem_comap_stabilizer_restMomentum_iff (hm : m ≠ 0) (A : SL(2, ℂ)) :
    A ∈ (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup ↔ A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, smul_restMomentum_eq_self_iff hm,
    Matrix.mem_specialUnitaryGroup_iff, and_iff_left A.2]
  constructor
  · intro h
    obtain ⟨B, hB, he⟩ := exists_unitary_toLorentzGroup_eq ⟨toLorentzGroup A, h⟩
    have hk : toLorentzGroup (A * B⁻¹) = 1 := by
      rw [map_mul, map_inv, he, mul_inv_cancel]
    have ha : A.1 = (A * B⁻¹).1 * B.1 :=
      congrArg Subtype.val (inv_mul_cancel_right A B).symm
    rw [ha]
    apply Submonoid.mul_mem _ _ hB
    rcases (toLorentzGroup_eq_one_iff _).mp hk with h | h <;>
      simp [h, Matrix.mem_unitaryGroup_iff]
  · intro h
    refine ⟨?_, toLorentzGroup_det_one A⟩
    have row (i : Fin 2) : ‖A.1 i 0‖ ^ 2 + ‖A.1 i 1‖ ^ 2 = 1 := by
      have hi := congrArg (fun M => (M i i).re) (Matrix.mem_unitaryGroup_iff.mp h)
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Complex.sq_norm, Complex.mul_conj] using hi
    refine (toLorentzGroup_inl_inl A).trans ?_
    linarith [row 0, row 1]

/-- For a particle of nonzero mass, the lifted rotations by any angle about the coordinate axes,
`Lorentz.SL2C.rotationAxis`, lie in the lifted little group of its rest momentum. They are the
spin rotations of the particle at rest. -/
lemma rotationAxis_mem_comap_stabilizer_restMomentum (hm : m ≠ 0) (i : Fin 3) (θ : ℝ) :
    rotationAxis i θ ∈ (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup :=
  (mem_comap_stabilizer_restMomentum_iff hm _).mpr (rotationAxis_mem_specialUnitaryGroup i θ)

/-- The familiar covering homomorphism from `SU(2)` to the rotation group `SO(3)`, restricted to
the lifted little group of the rest momentum. The particle has nonzero mass `m`. `c` is the speed
of light. The lifted little group is then the group `SU(2)` of spin rotations
(`mem_comap_stabilizer_restMomentum_iff`). The map sends each matrix `A` of this group to its
Lorentz transformation `toLorentzGroup A`, which is a spatial rotation.

This definition is needed for the spin-one representation `spinOneRepresentation` on
polarization vectors at rest. That representation acts by the rotation matrix, obtained from this
homomorphism through `LorentzGroup.ofSpecialOrthogonal.symm`. Its compatibility with the identity
and with products then comes from `map_one` and `map_mul` of this homomorphism. -/
noncomputable def littleGroupToRotations (c : SpeedOfLight) (hm : m ≠ 0) :
    (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup →* Rotations 3 where
  toFun A := ⟨toLorentzGroup A.1, (smul_restMomentum_eq_self_iff hm _).mp A.2⟩
  map_one' := Subtype.ext (map_one toLorentzGroup)
  map_mul' A B := Subtype.ext (map_mul toLorentzGroup A.1 B.1)

/-- The rotation of a lifted little-group matrix `A` is its Lorentz transformation
`toLorentzGroup A`. -/
lemma coe_littleGroupToRotations (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) :
    (littleGroupToRotations c hm A : LorentzGroup 3) = toLorentzGroup A.1 :=
  rfl

/-- For a particle of nonzero mass, take the Lorentz transformation `toLorentzGroup A` of a lifted
little-group matrix `A`. Its spatial block, read as a complex matrix, is the rotation matrix of
`A`. This is the real orthogonal matrix that `LorentzGroup.ofSpecialOrthogonal` sends to the
rotation that `littleGroupToRotations` assigns to `A`. -/
lemma of_toLorentzGroup_inr_inr_eq_map (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) :
    (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ)) =
      (ofSpecialOrthogonal.symm (littleGroupToRotations c hm A)).1.map Complex.ofRealHom :=
  rfl

/-- For a particle of nonzero mass, take the Lorentz transformation `toLorentzGroup A` of a lifted
little-group matrix `A`. Its spatial block, read as a complex matrix, is unitary. This is because
it is the real orthogonal matrix of a spatial rotation. -/
lemma of_toLorentzGroup_inr_inr_mem_unitaryGroup (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) :
    (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ)) ∈
      Matrix.unitaryGroup (Fin 3) ℂ := by
  set R := ofSpecialOrthogonal.symm (littleGroupToRotations c hm A)
  have hR : star R.1 * R.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  rw [of_toLorentzGroup_inr_inr_eq_map hm, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_map Complex.ofRealHom fun x => by simp,
    ← Matrix.map_mul, ← Matrix.star_eq_conjTranspose, hR, Matrix.map_one _ (map_zero _) (map_one _)]

open scoped Matrix in
/-- Conjugating the matrix `∑ i, w i • σ (Sum.inr i)` of a complex spatial vector `w` by a lifted
little-group matrix `A.1.1` of a massive particle rotates `w` by the spatial block of
`toLorentzGroup A`. -/
lemma mul_sum_pauliMatrix_mul_conjTranspose (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (w : Fin 3 → ℂ) :
    A.1.1 * (∑ i, w i • σ (Sum.inr i)) * A.1.1ᴴ = ∑ i, Matrix.mulVec
      (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ)) w i •
        σ (Sum.inr i) := by
  have hj (j : Fin 3) : A.1.1 * σ (Sum.inr j) * A.1.1ᴴ =
      ∑ i, ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ) • σ (Sum.inr i) := by
    have h := mul_sum_pauliSelfAdjoint'_mul_conjTranspose A.1 (basis (Sum.inr j))
    have h0 := rotation_val_inl_inr (littleGroupToRotations c hm A) j
    rw [coe_littleGroupToRotations] at h0
    simp only [smul_eq_sum, basis_apply, mul_ite, mul_one, mul_zero, ↓reduceIte,
      Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, zero_smul, zero_add,
      pauliSelfAdjoint'_inr_val, ite_smul, Finset.sum_ite_eq, Finset.mem_univ,
      Fin.default_eq_zero, h0, Matrix.mul_neg, Matrix.neg_mul, one_smul] at h
    refine neg_injective (h.trans ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_neg, Complex.coe_smul]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hj,
    Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- Whether an `SL(2, ℂ)` matrix preserves the rest momentum is independent of units. -/
lemma mem_comap_stabilizer_restMomentum_isDimensionallyCorrect (A : SL(2, ℂ)) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      A ∈ (MulAction.stabilizer (restricted 3) (restMomentum c m.val : Vector 3)).comap
        toRestrictedLorentzGroup) := by
  intro u v
  funext c m
  have h := congrFun (congrFun (stabilizer_restMomentum_isDimensionallyCorrect 3 u v) c) m
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left] at h ⊢
  rw [h]

/-!
## E. The negative-energy massive orbit
-/

open scoped Pointwise

/-- The negative-energy massive shell is the orbit of the negative rest momentum. -/
lemma orbit_neg_restMomentum (hm : 0 < m) :
    MulAction.orbit (LorentzGroup.restricted d) (-restMomentum (d := d) c m) =
      -(massShell c m) :=
  orbit_neg_eq_of_massShell_eq_orbit (massShell_eq_orbit_restMomentum hm)

/-- Membership in the negative-energy massive orbit is independent of units. -/
lemma mem_orbit_neg_restMomentum_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      0 < m.val ∧ p.val ∈ MulAction.orbit (LorentzGroup.restricted d)
        (-restMomentum c m.val)) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  have h := NNReal.coe_pos.mpr (dimScale_pos v u M𝓭)
  apply propext
  rw [mul_pos_iff_of_pos_left h]
  refine and_congr_right fun hp => ?_
  rw [orbit_neg_restMomentum (mul_pos h hp), orbit_neg_restMomentum hp]
  apply smul_mem_neg_massShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  rw [SpeedOfLight.scaleUnit_val, mul_mul_mul_comm _ m.val, ← NNReal.coe_mul, ← map_mul]

end Vector

end Lorentz
