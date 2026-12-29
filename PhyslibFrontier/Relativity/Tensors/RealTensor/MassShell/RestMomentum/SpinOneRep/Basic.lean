/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.Relativity.LorentzAlgebra.SpinOneMatrix
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
public import PhyslibFrontier.Relativity.SL2C.AxisAngleRotation
public import PhyslibFrontier.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.SL2C.RotationAxis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# The spin-one representation of the massive little group

## i. Overview

A particle of nonzero mass `m` at rest has the four-momentum `restMomentum c m`, where `c` is the
speed of light. The `SL(2, ℂ)` matrices whose Lorentz transformations leave it unchanged are the
lifted rotations, and these Lorentz transformations are spatial rotations
(`Lorentz.Vector.littleGroupToRotations`).

A massive particle of spin one, such as the `W` and `Z` bosons, has a polarization vector. At rest
this is a complex spatial vector, an element of the Hilbert space `ℂ³`, here
`EuclideanSpace ℂ (Fin 3)`. A little-group matrix acts on it by the spatial rotation of its
Lorentz transformation. This is the spin-one representation `spinOneRepresentation`. The
representation sends a little-group matrix `A` to the spatial block of the Lorentz transformation
`toLorentzGroup A`. This block is the rotation matrix that Physlib's
`LorentzGroup.ofSpecialOrthogonal` sends to the Lorentz transformation
(`Lorentz.Vector.of_toLorentzGroup_inr_inr_eq_map`). On a real polarization
vector the action is the Lorentz transformation of the four-vector with that spatial part. The
rotation matrix is real and orthogonal, so the action keeps the inner product. It is also
continuous. These are the two conditions for inducing it to a unitary
representation of the Poincaré cover with `Lorentz.ISL2C.inducedUnitaryRepresentation`.

The z axis `EuclideanSpace.single 2 1` is unchanged by rotations about the z axis. So it has spin
component `J_z = 0`. The circular vectors `![1, s I, 0]`, with the sign `s = ± 1`, pick up the
phase `exp(-s I θ)` under the rotation by the angle `θ`. So they have `J_z = s`, writing the
rotation as `exp(-I θ J_z)`. Up to normalization and sign these are the spherical basis vectors.
The lifted rotation by the angle `θ` about a unit vector `u`, `Lorentz.SL2C.axisAngleRotation`,
acts by the exponential of `-(θ * I)` times the spin along `u`. The spin along `u` is
`∑ i, u i • lorentzAlgebra.spinOneMatrix i`, built from the spin-one matrices in the Cartesian
basis. So these matrices generate the rotations of polarization vectors. Written out, the
lifted rotation turns a polarization vector `v` by Rodrigues' formula. The new vector is
`cos θ • v + sin θ • (u ⨯₃ v) + ((1 - cos θ) * (u ⬝ᵥ v)) • u`. It is the same formula as for real
spatial vectors, applied to complex ones.
Unlike spin one-half, a rotation by `2 π` leaves every polarization vector unchanged. Its lift is
`-1` in `SL(2, ℂ)`, whose Lorentz transformation is the identity.

The representation is defined for nonzero mass only. For zero mass the rest momentum is the zero
four-vector, and its little group is the whole of `SL(2, ℂ)`.

Spin one is also the case `n = 2` of `Lorentz.Vector.spinRepresentation`. It acts on
`EuclideanSpace ℂ (Fin 3)` in the basis of spin states `Lorentz.SL2C.spinStateBasis` of
degree-two polynomials. The two representations are equivalent by a unitary change to the
spherical basis, `Lorentz.Vector.spinOneEquiv` in the module `RestMomentum.SpinOneEquiv`.
Through it the spin-one representation is irreducible
(`Lorentz.Vector.isIrreducible_spinOneRepresentation` in the module
`RestMomentum.SpinOneRep.Irreducible`).

The same little group also acts on the complex polarizations of a massive vector field at rest,
by `Lorentz.Vector.PolarizationSpace.complexLittleGroupRep (restMomentum c m)`. There the
polarizations are four-vectors orthogonal to the rest momentum, which are spatial vectors. The
physical action is the same rotation. Here it acts on `EuclideanSpace ℂ (Fin 3)`, which carries
the inner product of a Hilbert space, so the representation can be induced. The two
representations are equivalent, by `Lorentz.Vector.polarizationEquiv` in the module
`RestMomentum.PolarizationEquiv`.

## ii. Key results

- `Lorentz.Vector.spinOneRepresentation` : the spin-one representation of the lifted little group
  of the rest momentum on polarization vectors.
- `Lorentz.Vector.spinOneRepresentation_toLp_ofReal_spatialPart` : on real polarization vectors it
  is the Lorentz transformation of four-vectors.
- `Lorentz.Vector.continuous_spinOneRepresentation_apply` : it is continuous.
- `Lorentz.Vector.norm_spinOneRepresentation_apply` and
  `Lorentz.Vector.inner_spinOneRepresentation_apply` : it is unitary.
- `Lorentz.Vector.spinOneRepresentation_rotationAxis_two_single_two` : the z axis has `J_z = 0`.
- `Lorentz.Vector.spinOneRepresentation_rotationAxis_two_toLp` : the circular vectors have
  `J_z = ± 1`.
- `Lorentz.Vector.spinOneRepresentation_rotationAxis_two_pi` : a rotation by `2 π` acts
  trivially.
- `Lorentz.Vector.spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM` : the spin along
  any axis generates the rotations about it.
- `Lorentz.Vector.spinOneRepresentation_rotationAxis` : the spin-one matrix along each coordinate
  axis generates the rotations about it.
- `Lorentz.Vector.spinOneRepresentation_axisAngleRotation` : a rotation about any axis turns a
  polarization vector by Rodrigues' formula.

## iii. Table of contents

- A. The spin-one representation
- B. Continuity and unitarity
- C. Spin rotations

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (the spin-one representation of the massive little group
  of spatial rotations).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Rodrigues' rotation formula, section Statement (the rotated vector
  `cos θ v + sin θ (u × v) + (1 - cos θ) (u · v) u`).
  <https://en.wikipedia.org/wiki/Rodrigues%27_rotation_formula#Statement>.
  [ref: wikipedia_rodrigues_rotation_formula]
* Wikipedia, Spherical basis, section "Basis definition", the spherical basis vectors.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Complex

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The spin-one representation

-/

/-- The spin-one representation of the lifted little group of the rest momentum of a particle of
nonzero mass `m`, with `c` the speed of light. The polarization vectors are the vectors of the
Hilbert space `ℂ³`. A little-group matrix `A` acts on them by the spatial rotation of its Lorentz
transformation. This is the rotation matrix that `LorentzGroup.ofSpecialOrthogonal` sends to
`toLorentzGroup A`. -/
def spinOneRepresentation (c : SpeedOfLight) (hm : m ≠ 0) :
    Representation ℂ ((MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (EuclideanSpace ℂ (Fin 3)) where
  toFun A := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
    (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ)) :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  map_one' := by
    rw [of_toLorentzGroup_inr_inr_eq_map hm, map_one, map_one, Submonoid.coe_one,
      Matrix.map_one _ (map_zero _) (map_one _), map_one]
    rfl
  map_mul' A B := by
    rw [of_toLorentzGroup_inr_inr_eq_map hm, of_toLorentzGroup_inr_inr_eq_map hm A,
      of_toLorentzGroup_inr_inr_eq_map hm B, map_mul, map_mul, Submonoid.coe_mul, Matrix.map_mul,
      map_mul]
    rfl

/-- A little-group matrix `A` acts on a polarization vector through the matrix of the spatial
block of its Lorentz transformation `toLorentzGroup A`. -/
lemma spinOneRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm A v = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ)) v := rfl

/-- The components of the new polarization vector are the spatial block of the Lorentz
transformation `toLorentzGroup A` of the little-group matrix `A`, times the components of the old
one. -/
lemma ofLp_spinOneRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 3)) :
    (spinOneRepresentation c hm A v).ofLp =
      Matrix.mulVec (Matrix.of fun i j => ((toLorentzGroup A.1).1 (Sum.inr i) (Sum.inr j) : ℂ))
        v.ofLp :=
  rfl

/-- On a real polarization vector, the spin-one representation is the Lorentz transformation of
four-vectors. Take any four-vector `v`, and the polarization vector with the spatial part of `v`
as components. A little-group matrix `A` sends it to the polarization vector with the spatial part
of `toLorentzGroup A • v`. The time component of `v` plays no role, since a rotation does not mix
time and space. -/
lemma spinOneRepresentation_toLp_ofReal_spatialPart (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (v : Vector 3) :
    spinOneRepresentation c hm A (WithLp.toLp 2 fun i => (v.spatialPart i : ℂ)) =
      WithLp.toLp 2 fun i => ((toLorentzGroup A.1 • v).spatialPart i : ℂ) := by
  ext i
  simp only [ofLp_spinOneRepresentation_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact_mod_cast (spatialPart_rotation_smul (littleGroupToRotations c hm A) v i).symm

/-!

## B. Continuity and unitarity

-/

/-- The action of the little group on polarization vectors depends continuously on both the
little-group matrix and the polarization vector. -/
lemma continuous_spinOneRepresentation_apply (hm : m ≠ 0) :
    Continuous fun x : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin 3) =>
      spinOneRepresentation c hm x.1 x.2 := by
  have h : Continuous fun x : Matrix (Fin 3) (Fin 3) ℂ × EuclideanSpace ℂ (Fin 3) =>
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) x.1 x.2 :=
    Matrix.continuous_uncurry_toEuclideanCLM
  have hΛ : Continuous fun A : (MulAction.stabilizer (restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup => (toLorentzGroup A.1).1 :=
    continuous_subtypeVal.comp (continuous_toLorentzGroup.comp continuous_subtypeVal)
  have h' : Continuous fun x : (MulAction.stabilizer (restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin 3) =>
      ((fun i j => ((toLorentzGroup x.1.1).1 (Sum.inr i) (Sum.inr j) : ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ), x.2) :=
    (continuous_pi fun i => continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply_apply _ _).comp (hΛ.comp continuous_fst))).prodMk continuous_snd
  exact (h.comp h').congr fun x => (spinOneRepresentation_apply hm x.1 x.2).symm

/-- For a particle of nonzero mass, the little group keeps the length of every polarization
vector, since its matrices are rotations. -/
lemma norm_spinOneRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖spinOneRepresentation c hm A v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ))
      (of_toLorentzGroup_inr_inr_mem_unitaryGroup hm A)) v

/-- For a particle of nonzero mass, the little group keeps the inner product of any two
polarization vectors. So the spin-one representation is unitary. -/
lemma inner_spinOneRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer
    (restricted 3) (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v w : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (spinOneRepresentation c hm A v) (spinOneRepresentation c hm A w) = inner ℂ v w :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ))
      (of_toLorentzGroup_inr_inr_mem_unitaryGroup hm A)) v w

/-!

## C. Spin rotations

-/

/-- The lifted rotation by the angle `θ` about the z axis leaves the polarization vector along the
z axis unchanged. So it has spin component `J_z = 0`. The mass is nonzero. -/
lemma spinOneRepresentation_rotationAxis_two_single_two (hm : m ≠ 0) (θ : ℝ) :
    spinOneRepresentation c hm ⟨rotationAxis 2 θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm 2 θ⟩ (EuclideanSpace.single 2 1) =
      EuclideanSpace.single 2 1 := by
  ext j
  rw [ofLp_spinOneRepresentation_apply]
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, toLorentzGroup_rotationAxis_inr_inr]

/-- The lifted rotation by the angle `θ` about the z axis multiplies the circular polarization
vector `![1, s I, 0]`, with the sign `s = ± 1`, by the phase `exp(-s I θ)`. So it has spin
component `J_z = s`. Here `I` is the imaginary unit. The mass is nonzero. -/
lemma spinOneRepresentation_rotationAxis_two_toLp (hm : m ≠ 0) (θ : ℝ) (s : ℤˣ) :
    spinOneRepresentation c hm ⟨rotationAxis 2 θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm 2 θ⟩ (WithLp.toLp 2 ![1, s * I, 0]) =
      exp (-(s * θ : ℝ) * I) • WithLp.toLp 2 ![1, s * I, 0] := by
  ext j
  rw [ofLp_spinOneRepresentation_apply, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, toLorentzGroup_rotationAxis_inr_inr,
      Fin.sum_univ_three] <;> apply Complex.ext <;> simp

/-- A rotation by `2 π` about any coordinate axis leaves every polarization vector unchanged.
Its lift is `-1` in `SL(2, ℂ)`, whose Lorentz transformation is the identity. So a particle of
spin one, unlike one of spin one-half, comes back to itself after a full turn. The mass is
nonzero. -/
lemma spinOneRepresentation_rotationAxis_two_pi (hm : m ≠ 0) (i : Fin 3)
    (v : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm ⟨rotationAxis i (2 * Real.pi),
      rotationAxis_mem_comap_stabilizer_restMomentum hm i _⟩ v = v := by
  ext j
  simp [ofLp_spinOneRepresentation_apply, toLorentzGroup_rotationAxis_two_pi, Matrix.mulVec,
    dotProduct, Matrix.one_apply, apply_ite Complex.ofReal]

open Matrix in
/-- The spin along any axis generates the rotations of polarization vectors about this axis. Let
`u` be a unit vector. The lifted rotation by the angle `θ` about `u` acts on a polarization vector
by the exponential of `-(θ * I)` times `∑ i, u i • lorentzAlgebra.spinOneMatrix i`, with `I` the
imaginary unit. The mass is nonzero. -/
lemma spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM (hm : m ≠ 0) (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm ⟨axisAngleRotation u hu θ,
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu θ)⟩ v =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • lorentzAlgebra.spinOneMatrix i)) v := by
  rw [spinOneRepresentation_apply, lorentzAlgebra.exp_neg_mul_I_smul_sum_smul_spinOneMatrix hu]
  congr 2
  ext i j
  rw [Matrix.of_apply, toLorentzGroup_axisAngleRotation_eq_fromBlocks, fromBlocks_apply₂₂]
  simp [vecMulVec_apply, Matrix.one_apply, apply_ite Complex.ofReal]

/-- The spin along each coordinate axis generates the rotations of polarization vectors about this
axis. The lifted rotation by the angle `θ` about the axis `i` acts on a polarization vector by the
exponential of `-(θ * I)` times `lorentzAlgebra.spinOneMatrix i`, with `I` the imaginary unit. The
mass is nonzero. -/
lemma spinOneRepresentation_rotationAxis (hm : m ≠ 0) (i : Fin 3) (θ : ℝ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm ⟨rotationAxis i θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm i θ⟩ v =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • lorentzAlgebra.spinOneMatrix i)) v := by
  have hu : ∑ j, (Pi.single i 1 : Fin 3 → ℝ) j ^ 2 = 1 := by simp [Pi.single_apply]
  have h : (⟨rotationAxis i θ, rotationAxis_mem_comap_stabilizer_restMomentum hm i θ⟩ :
      (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
        toRestrictedLorentzGroup) = ⟨axisAngleRotation (Pi.single i 1) hu θ,
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup _ hu θ)⟩ :=
    Subtype.ext (axisAngleRotation_single i hu θ).symm
  rw [h, spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM,
    Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, ofReal_zero, zero_smul])
      (by simp), Pi.single_eq_same, ofReal_one, one_smul]

open Matrix in
/-- Rodrigues' rotation formula for polarization vectors. Let `u` be a unit vector, and `u'` the
same vector with complex components. The lifted rotation by the angle `θ` about `u` turns the
polarization vector `v` into `cos θ • v + sin θ • (u' ⨯₃ v) + ((1 - cos θ) * (u' ⬝ᵥ v)) • u'`.
The mass is nonzero. -/
lemma spinOneRepresentation_axisAngleRotation (hm : m ≠ 0) (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (θ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    spinOneRepresentation c hm ⟨axisAngleRotation u hu θ,
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu θ)⟩ v =
      WithLp.toLp 2 ((Real.cos θ : ℂ) • v.ofLp +
        (Real.sin θ : ℂ) • ((fun i => (u i : ℂ)) ⨯₃ v.ofLp) +
        (((1 - Real.cos θ : ℝ) : ℂ) * ((fun i => (u i : ℂ)) ⬝ᵥ v.ofLp)) • fun i => (u i : ℂ)) := by
  ext i
  rw [spinOneRepresentation_axisAngleRotation_eq_toEuclideanCLM, ofLp_toEuclideanCLM,
    lorentzAlgebra.exp_neg_mul_I_smul_sum_smul_spinOneMatrix hu, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, crossProductMatrix_map_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rfl

end Vector

end Lorentz
