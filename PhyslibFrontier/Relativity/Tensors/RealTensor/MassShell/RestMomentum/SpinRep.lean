/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
public import PhyslibFrontier.Relativity.LorentzAlgebra.HomogeneousPolynomialRepresentation.SpinMatrix
public import PhyslibFrontier.Relativity.SL2C.AxisAngleRotation
public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.SpinStateBasis
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneHalfRep
/-!

# The spin `j` representation of the massive little group

## i. Overview

A particle of nonzero mass `m` at rest has the four-momentum `restMomentum c m`, where `c` is the
speed of light. The `SL(2, ℂ)` matrices that leave it unchanged form `SU(2)`
(`Lorentz.Vector.mem_comap_stabilizer_restMomentum_iff`), the lifted rotations. For a particle of
spin `j = n / 2` they act on its `2 j + 1 = n + 1` spin states at rest.

In this module the spin states are the vectors of the Hilbert space `ℂⁿ⁺¹`, which is
`EuclideanSpace ℂ (Fin (n + 1))` with its usual inner product. The basis vector with index `k` is
the state `|j, n / 2 - k⟩` of spin component `n / 2 - k` along the z axis. A little-group matrix
`A` acts on a spin state by the matrix of the spin `n / 2` representation
`Lorentz.SL2C.homogeneousPolynomialRepresentation n` in the orthonormal basis of spin states
`Lorentz.SL2C.spinStateBasis n`. A spin state stands for the homogeneous polynomial whose
coordinates in that basis are its components (`Lorentz.Vector.spinRepresentation_toLp_equivFun`).

The action is continuous in the little-group matrix and the state together. Its matrices are
unitary, so it keeps the inner product of spin states. These are the two conditions for inducing
it to a unitary representation of the Poincaré cover with
`Lorentz.ISL2C.inducedUnitaryRepresentation`. The induced representation describes a free massive
particle of spin `j`.

The lifted rotation by the angle `θ` about the z axis multiplies the basis vector with index `k` by
the phase `exp(((2 k - n) θ / 2) I)`, with `I` the imaginary unit. More generally, the lifted
rotation by `θ` about the axis `i` acts by the exponential
`exp (-(θ * I) • lorentzAlgebra.spinMatrix n i)` of the spin matrix along this axis. The same
holds about any axis. Let `u` be a unit vector and `Lorentz.SL2C.axisAngleRotation u hu θ` the
lifted rotation by `θ` about `u`. It acts by the exponential of `-(θ * I)` times the spin matrix
`∑ i, u i • lorentzAlgebra.spinMatrix n i` along `u`. The spin operators, the spin matrices acting
on `ℂⁿ⁺¹`, transform as a vector under the little group. A rotation by `2 π` about any axis
multiplies every state by `(-1) ^ n`. So states of half-integer spin change sign. No subspace
other than zero and all of `ℂⁿ⁺¹` is kept by all rotations, so the representation is
irreducible. For `n = 1` this is the spin one-half representation
`Lorentz.Vector.spinOneHalfRepresentation`. For `n = 0` there is a single spin state, which no
rotation changes. For `n = 2` it is equivalent to the rotation of polarization vectors,
`Lorentz.Vector.spinOneRepresentation`, by `Lorentz.Vector.spinOneEquiv` in the module
`RestMomentum.SpinOneEquiv`.

## ii. Key results

- `Lorentz.Vector.spinRepresentation` : the spin `n / 2` representation of the lifted little
  group of the rest momentum on `ℂⁿ⁺¹`.
- `Lorentz.Vector.spinRepresentation_toLp_equivFun` : it acts on the coordinates of the
  homogeneous polynomials in the basis of spin states.
- `Lorentz.Vector.continuous_spinRepresentation_apply` : it is continuous.
- `Lorentz.Vector.norm_spinRepresentation_apply` and
  `Lorentz.Vector.inner_spinRepresentation_apply` : it is unitary.
- `Lorentz.Vector.spinRepresentation_rotationAxis_two_single` : the basis vectors have definite
  spin along the z axis.
- `Lorentz.Vector.spinRepresentation_rotationAxis` : the spin matrix along each coordinate axis
  generates the rotations about this axis.
- `Lorentz.Vector.spinRepresentation_axisAngleRotation` : the spin component along any axis
  generates the rotations about this axis.
- `Lorentz.Vector.spinRepresentation_toEuclideanCLM_spinMatrix_apply` : the spin operators
  transform as a vector under the little group.
- `Lorentz.Vector.spinRepresentation_toEuclideanCLM_sum_smul_spinMatrix_apply` : so does the spin
  component along any direction.
- `Lorentz.Vector.spinRepresentation_rotationAxis_two_pi` and
  `Lorentz.Vector.spinRepresentation_axisAngleRotation_two_pi` : a rotation by `2 π` acts by
  `(-1) ^ n`.
- `Lorentz.Vector.isIrreducible_spinRepresentation` : it is irreducible.
- `Lorentz.Vector.spinRepresentation_one` : for `n = 1` it is the spin one-half representation.
- `Lorentz.Vector.spinRepresentation_zero_apply` : for `n = 0` it is trivial.

## iii. Table of contents

- A. The spin `j` representation
- B. Continuity and unitarity
- C. Spin rotations
- D. Irreducibility
- E. Spin one-half
- F. Spin zero

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (the irreducible unitary representations of the massive
  little group of rotations, labelled by spin).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Representation theory of SU(2), section Action on polynomials, the spin `n / 2`
  representations on homogeneous polynomials of degree `n` in two variables.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Complex

variable {c : SpeedOfLight} {m : ℝ} {n : ℕ}

/-!

## A. The spin `j` representation

-/

/-- The spin `n / 2` representation of the lifted little group of the rest momentum of a particle
of mass `m`, with `c` the speed of light. The spin states are the vectors of the Hilbert space
`ℂⁿ⁺¹`. A little-group matrix acts on them by the matrix of the spin `n / 2` representation of
`SL(2, ℂ)` in the orthonormal basis of spin states. -/
def spinRepresentation (c : SpeedOfLight) (m : ℝ) (n : ℕ) :
    Representation ℂ ((MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (EuclideanSpace ℂ (Fin (n + 1))) where
  toFun A := (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
    (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
      (homogeneousPolynomialRepresentation n A.1)) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
  map_one' := by simp
  map_mul' A B := by simp [LinearMap.toMatrix_mul]

/-- A little-group matrix acts on a spin state through the continuous linear map of its matrix in
the basis of spin states. -/
lemma spinRepresentation_apply (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n A v = Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n A.1)) v := rfl

/-- The components of the new spin state are the matrix of the little-group element in the basis
of spin states times the components of the old one. -/
lemma ofLp_spinRepresentation_apply (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    (spinRepresentation c m n A v).ofLp = Matrix.mulVec (LinearMap.toMatrix (spinStateBasis n)
      (spinStateBasis n) (homogeneousPolynomialRepresentation n A.1)) v.ofLp := rfl

/-- The spin `n / 2` representation on `ℂⁿ⁺¹` is the representation on homogeneous polynomials
written in coordinates. The state whose components are the coordinates of the polynomial `f` in
the basis of spin states is sent to the state whose components are the coordinates of the
transformed polynomial. -/
lemma spinRepresentation_toLp_equivFun (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (f : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n) :
    spinRepresentation c m n A (WithLp.toLp 2 ((spinStateBasis n).equivFun f)) = WithLp.toLp 2
      ((spinStateBasis n).equivFun (homogeneousPolynomialRepresentation n A.1 f)) := by
  ext j
  rw [ofLp_spinRepresentation_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]

/-!

## B. Continuity and unitarity

-/

/-- The action of the little group on spin states depends continuously on both the little-group
matrix and the spin state. -/
lemma continuous_spinRepresentation_apply :
    Continuous fun x : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin (n + 1)) =>
      spinRepresentation c m n x.1 x.2 := by
  have h : Continuous fun x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ×
      EuclideanSpace ℂ (Fin (n + 1)) => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) x.1 x.2 :=
    Matrix.continuous_uncurry_toEuclideanCLM
  have h' : Continuous fun x : (MulAction.stabilizer (restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup ×
      EuclideanSpace ℂ (Fin (n + 1)) =>
      (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
        (homogeneousPolynomialRepresentation n x.1.1), x.2) :=
    (((continuous_toMatrix_homogeneousPolynomialRepresentation n).comp
      continuous_subtypeVal).comp continuous_fst).prodMk continuous_snd
  exact (h.comp h').congr fun x => (spinRepresentation_apply x.1 x.2).symm

/-- For a particle of nonzero mass, the little group keeps the length of every spin state, since
its matrices lie in `SU(2)` and act by unitary matrices in the basis of spin states. -/
lemma norm_spinRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖spinRepresentation c m n A v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))
      (toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup n
        ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2))) v

/-- For a particle of nonzero mass, the little group keeps the inner product of any two spin
states. So the spin `n / 2` representation is unitary. -/
lemma inner_spinRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v w : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ (spinRepresentation c m n A v) (spinRepresentation c m n A w) = inner ℂ v w :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))
      (toMatrix_homogeneousPolynomialRepresentation_mem_unitaryGroup n
        ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2))) v w

/-!

## C. Spin rotations

-/

/-- The lifted rotation by the angle `θ` about the z axis multiplies the basis vector with index
`k` by the phase `exp(((2 k - n) θ / 2) I)`, with `I` the imaginary unit. A state of spin
component `s_z` along the z axis picks up `exp(-I s_z θ)`. So this basis vector has spin component
`n / 2 - k`. The mass is nonzero. -/
lemma spinRepresentation_rotationAxis_two_single (hm : m ≠ 0) (θ : ℝ) (k : Fin (n + 1)) :
    spinRepresentation c m n ⟨rotationAxis 2 θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm 2 θ⟩ (EuclideanSpace.single k 1) =
      exp (((2 * k - n) * θ / 2 : ℝ) * I) • EuclideanSpace.single k 1 := by
  have h : EuclideanSpace.single k (1 : ℂ) = WithLp.toLp 2 ((spinStateBasis n).equivFun
      (spinStateBasis n k)) := by
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.coe_single, PiLp.toLp_single]
  rw [h, spinRepresentation_toLp_equivFun,
    homogeneousPolynomialRepresentation_rotationAxis_two_spinStateBasis, map_smul,
    WithLp.toLp_smul]

/-- The spin matrix along each coordinate axis generates the rotations about this axis. The lifted
rotation by the angle `θ` about the axis `i` acts on a spin state by the matrix
`exp (-(θ * I) • lorentzAlgebra.spinMatrix n i)`, with `I` the imaginary unit. The mass is
nonzero. -/
lemma spinRepresentation_rotationAxis (hm : m ≠ 0) (i : Fin 3) (θ : ℝ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n ⟨rotationAxis i θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm i θ⟩ v =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • lorentzAlgebra.spinMatrix n i)) v := by
  rw [spinRepresentation_apply, lorentzAlgebra.exp_neg_mul_I_smul_spinMatrix]

/-- The spin component along any axis generates the rotations about this axis. Let `u` be a unit
vector. The lifted rotation by the angle `θ` about `u` acts on a spin state by the exponential of
`-(θ * I)` times `∑ i, u i • lorentzAlgebra.spinMatrix n i`, with `I` the imaginary unit. The
mass is nonzero. -/
lemma spinRepresentation_axisAngleRotation (hm : m ≠ 0) (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (θ : ℝ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n ⟨axisAngleRotation u hu θ,
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu θ)⟩ v =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (NormedSpace.exp (-(θ * I) • ∑ i, (u i : ℂ) • lorentzAlgebra.spinMatrix n i)) v := by
  obtain ⟨A, hA, hAu, h⟩ := exists_mul_rotationAxis_two_mul_inv_eq u hu θ
  have h' := lorentzAlgebra.exp_neg_mul_I_smul_sum_toLorentzGroup_smul_spinMatrix n hA θ
  simp only [hAu, h] at h'
  rw [spinRepresentation_apply, h']

/-- The spin operators transform as a vector under the little group. Let `A` be a little-group
matrix of a particle of nonzero mass. Applying `A` after the spin operator along the axis `i` is
the same as applying `A` first and then the sum over the axes `j` of the entry in row `j` and
column `i` of the rotation of `A` times the spin operator along the axis `j`. -/
lemma spinRepresentation_toEuclideanCLM_spinMatrix_apply (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (i : Fin 3) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n A
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n i) v) =
      ∑ j, ((toLorentzGroup A.1).1 (Sum.inr j) (Sum.inr i) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (lorentzAlgebra.spinMatrix n j)
          (spinRepresentation c m n A v) := by
  have h := congrArg (· * LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
      (homogeneousPolynomialRepresentation n A.1))
    (lorentzAlgebra.sum_toLorentzGroup_smul_spinMatrix n
      ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2) i)
  simp only [Matrix.mul_assoc, toMatrix_homogeneousPolynomialRepresentation_inv_mul,
    Matrix.mul_one] at h
  have h' := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M v) h
  simp only [map_mul, Finset.sum_mul, map_sum, Matrix.smul_mul, map_smul, mul_apply_eq_comp] at h'
  rw [spinRepresentation_apply, spinRepresentation_apply]
  simpa using h'.symm

/-- The spin component along any direction transforms as a vector under the little group of a
particle of nonzero mass. -/
lemma spinRepresentation_toEuclideanCLM_sum_smul_spinMatrix_apply (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (u : Fin 3 → ℝ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n A
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (∑ i, (u i : ℂ) • lorentzAlgebra.spinMatrix n i) v) =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (∑ j, ((∑ i, (toLorentzGroup A.1).1 (Sum.inr j) (Sum.inr i) * u i : ℝ) : ℂ) •
          lorentzAlgebra.spinMatrix n j) (spinRepresentation c m n A v) := by
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    spinRepresentation_toEuclideanCLM_spinMatrix_apply hm, Finset.smul_sum, smul_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- A rotation by `2 π` about any coordinate axis multiplies every spin state by `(-1) ^ n`. So
the states of integer spin come back to themselves after a full turn, and the states of
half-integer spin change sign. The mass is nonzero. -/
lemma spinRepresentation_rotationAxis_two_pi (hm : m ≠ 0) (i : Fin 3)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n ⟨rotationAxis i (2 * Real.pi),
      rotationAxis_mem_comap_stabilizer_restMomentum hm i _⟩ v = (-1 : ℂ) ^ n • v := by
  obtain ⟨f, rfl⟩ : ∃ f, WithLp.toLp 2 ((spinStateBasis n).equivFun f) = v :=
    ⟨(spinStateBasis n).equivFun.symm v.ofLp, by
      rw [LinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]⟩
  rw [spinRepresentation_toLp_equivFun,
    homogeneousPolynomialRepresentation_rotationAxis_two_pi_apply, map_smul, WithLp.toLp_smul]

/-- A rotation by `2 π` about any axis multiplies every spin state by `(-1) ^ n`. Here the axis is
a unit vector `u`, and the mass is nonzero. -/
lemma spinRepresentation_axisAngleRotation_two_pi (hm : m ≠ 0) (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    spinRepresentation c m n ⟨axisAngleRotation u hu (2 * Real.pi),
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu _)⟩ v = (-1 : ℂ) ^ n • v := by
  have hA : (⟨axisAngleRotation u hu (2 * Real.pi),
      (mem_comap_stabilizer_restMomentum_iff hm _).mpr
        (axisAngleRotation_mem_specialUnitaryGroup u hu _)⟩ :
      (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
        toRestrictedLorentzGroup) =
      ⟨rotationAxis 2 (2 * Real.pi), rotationAxis_mem_comap_stabilizer_restMomentum hm 2 _⟩ :=
    Subtype.ext ((axisAngleRotation_two_pi u hu).trans (rotationAxis_two_pi 2).symm)
  rw [hA, spinRepresentation_rotationAxis_two_pi hm]

/-!

## D. Irreducibility

-/

/-- For a particle of nonzero mass, the spin `n / 2` representation is irreducible. Only the zero
subspace and all of `ℂⁿ⁺¹` are kept by every rotation. -/
lemma isIrreducible_spinRepresentation (hm : m ≠ 0) :
    (spinRepresentation c m n).IsIrreducible := by
  set e : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (spinStateBasis n).equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin (n + 1) → ℂ)).symm
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => ?_ }
  have hP (M : SL(2, ℂ)) (hM : M.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (f) (hf : f ∈ W.toSubmodule.comap e.toLinearMap) :
      homogeneousPolynomialRepresentation n M f ∈ W.toSubmodule.comap e.toLinearMap := by
    simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
      WithLp.coe_symm_linearEquiv] at hf ⊢
    rw [← spinRepresentation_toLp_equivFun (c := c) (m := m)
      ⟨M, (mem_comap_stabilizer_restMomentum_iff hm M).mpr hM⟩]
    exact W.apply_mem_toSubmodule _ hf
  have hW :=
    eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_homogeneousPolynomialRepresentation_apply_mem
      n _ hP
  refine hW.imp (fun h => ?_) fun h => ?_ <;> refine Subrepresentation.toSubmodule_injective ?_
  · refine (Submodule.eq_bot_iff _).mpr fun u hu => (map_eq_zero_iff e.symm e.symm.injective).mp ?_
    have hu' : e.symm u ∈ W.toSubmodule.comap e.toLinearMap := by simpa using hu
    rwa [h, Submodule.mem_bot] at hu'
  · refine Submodule.eq_top_iff'.mpr fun u => ?_
    simpa using (Submodule.eq_top_iff'.mp h) (e.symm u)

/-!

## E. Spin one-half

-/

/-- For `n = 1` the spin `n / 2` representation is the spin one-half representation on `ℂ²`. A
little-group matrix acts on a spin state by matrix multiplication. -/
lemma spinRepresentation_one : spinRepresentation c m 1 = spinOneHalfRepresentation c m := by
  ext A v j
  rw [ofLp_spinRepresentation_apply, toMatrix_homogeneousPolynomialRepresentation_one_eq_coe,
    ofLp_spinOneHalfRepresentation_apply]

/-!

## F. Spin zero

-/

/-- For `n = 0` the spin `n / 2` representation is trivial. A particle of spin zero has a single
spin state, and every little-group matrix leaves it unchanged. -/
lemma spinRepresentation_zero_apply
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 1)) :
    spinRepresentation c m 0 A v = v := by
  have h : homogeneousPolynomialRepresentation 0 A.1 = LinearMap.id :=
    LinearMap.ext (homogeneousPolynomialRepresentation_zero_apply A.1)
  ext j
  rw [ofLp_spinRepresentation_apply, h, LinearMap.toMatrix_id, Matrix.one_mulVec]

end Vector

end Lorentz
