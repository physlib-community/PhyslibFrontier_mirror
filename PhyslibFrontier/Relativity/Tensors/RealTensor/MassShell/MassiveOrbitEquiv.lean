/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Spatial coordinates on a future massive momentum orbit

## i. Overview

On the orbit of a future timelike momentum `q`, the time component is the positive square
root of the squared spatial norm plus `⟪q, q⟫ₘ`. Thus spatial momentum gives global coordinates.
The Jacobian of a Lorentz transformation in these coordinates is the ratio of final to initial
energy. This accounts for the inverse energy in the invariant integration measure.

## ii. Key results

- `massiveOrbitEquiv` : spatial momentum parametrizes the orbit measurably.
- `det_fderiv_spatialPart_smul_massiveOrbitEquiv` : the spatial Jacobian.

## iii. Table of contents

- A. Spatial coordinates
- B. The spatial Jacobian

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 2.3, eq. (2.40),
  invariant momentum integration. [ref: peskin_schroeder_qft]
-/

@[expose] public noncomputable section

namespace Lorentz.Vector

open LorentzGroup MeasureTheory

/-!
## A. Spatial coordinates
-/

variable {q : Vector 3} (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-- Spatial momentum `p` parametrizes the restricted Lorentz orbit of a future timelike
four-momentum `q`. The time component is `√(‖p‖² + ⟪q, q⟫ₘ)`. We take the positive root
because future timelike momenta have positive time component. -/
def massiveOrbitEquiv : P ≃ᵐ MulAction.orbit (restricted 3) q where
  toFun p := ⟨⟨Sum.elim (fun _ => √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)) p⟩, by
    rw [mem_orbit_iff, minkowskiProduct_self_eq_sq_sub]
    constructor
    · rw [timeComponent_eq_apply_inl_zero, mk_apply, Sum.elim_inl]
      rw [spatialPart_mk_sum_elim, Real.sq_sqrt (by positivity)]; ring
    · right
      rw [timeComponent_eq_apply_inl_zero, mk_apply, Sum.elim_inl, sign_pos ht,
        sign_eq_one_iff]
      positivity⟩
  invFun k := k.val.spatialPart
  left_inv _ := rfl
  right_inv k := by
    obtain ⟨hs, he⟩ := mem_orbit_iff.mp k.property
    rw [minkowskiProduct_self_eq_sq_sub] at hs
    have hk := he.resolve_left hm.not_gt
    rw [sign_pos ht, sign_eq_one_iff] at hk
    apply Subtype.ext
    refine ext_of_apply fun i => ?_
    rcases i with i | i
    · rw [Subsingleton.elim i (0 : Fin 1)]
      rw [mk_apply, Sum.elim_inl, ← timeComponent_eq_apply_inl_zero, ← hs,
        add_sub_cancel, Real.sqrt_sq hk.le]
    · rfl
  measurable_toFun := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    apply continuous_of_apply
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  measurable_invFun := ((spatialCLM 3).continuous.comp continuous_subtypeVal).measurable

lemma timeComponent_massiveOrbitEquiv (p : P) :
    (massiveOrbitEquiv hm ht p).val.timeComponent = √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := rfl

lemma spatialPart_massiveOrbitEquiv (p : P) :
    (massiveOrbitEquiv hm ht p).val.spatialPart = p := rfl

lemma massiveOrbitEquiv_symm_apply (k : MulAction.orbit (restricted 3) q) :
    (massiveOrbitEquiv hm ht).symm k = k.val.spatialPart := rfl

/-!
## B. The spatial Jacobian
-/

/-- The gradient of the time component of four-momentum with respect to spatial momentum
gives the velocity in units of the speed of light. -/
lemma fderiv_timeComponent_massiveOrbitEquiv (p v : P) :
    fderiv ℝ (fun x => (massiveOrbitEquiv hm ht x).val.timeComponent) p v =
      inner ℝ p v / (massiveOrbitEquiv hm ht p).val.timeComponent := by
  simp only [timeComponent_massiveOrbitEquiv]
  rw [((hasStrictFDerivAt_norm_sq p).hasFDerivAt.add_const ⟪q, q⟫ₘ |>.sqrt (by positivity)).fderiv]
  simp only [one_div, mul_inv_rev, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

lemma differentiable_massiveOrbitEquiv_val :
    Differentiable ℝ (fun x => (massiveOrbitEquiv hm ht x).val) := by
  apply (differentiable_apply _).mp
  rintro (i | i)
  · fin_cases i
    intro x
    exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ⟪q, q⟫ₘ).sqrt
      (by positivity)).differentiableAt
  · exact (EuclideanSpace.proj i : P →L[ℝ] ℝ).differentiable

/-- A change `v` in spatial momentum determines the tangent vector to the future massive
shell. Its time component follows from differentiating the mass-shell constraint. -/
lemma fderiv_massiveOrbitEquiv_val_apply (p v : P) (i : Fin 1 ⊕ Fin 3) :
    fderiv ℝ (fun x => (massiveOrbitEquiv hm ht x).val) p v i =
      Sum.elim (fun _ => inner ℝ p v / (massiveOrbitEquiv hm ht p).val.timeComponent) v i := by
  rw [fderiv_apply _ (differentiable_massiveOrbitEquiv_val hm ht)]
  rcases i with i | i
  · fin_cases i
    exact fderiv_timeComponent_massiveOrbitEquiv hm ht p v
  · exact DFunLike.congr_fun (ContinuousLinearMap.fderiv (EuclideanSpace.proj i : P →L[ℝ] ℝ)) v

variable (Λ : restricted 3)

lemma differentiable_spatialPart_smul_massiveOrbitEquiv :
    Differentiable ℝ (fun x => (Λ • (massiveOrbitEquiv hm ht x).val).spatialPart) :=
  (spatialCLM 3).differentiable.comp ((actionCLM Λ.val).differentiable.comp
    (differentiable_massiveOrbitEquiv_val hm ht))

/-- Reconstructing the four-momentum after the spatial change of variables gives
exactly the Lorentz transform of the original four-momentum. -/
lemma massiveOrbitEquiv_spatialPart_smul (p : P) :
    massiveOrbitEquiv hm ht (Λ • (massiveOrbitEquiv hm ht p).val).spatialPart =
      Λ • massiveOrbitEquiv hm ht p :=
  (massiveOrbitEquiv hm ht).apply_symm_apply (Λ • massiveOrbitEquiv hm ht p)

/-- The restricted Lorentz action is bijective in spatial momentum coordinates. -/
lemma bijective_spatialPart_smul_massiveOrbitEquiv :
    Function.Bijective (fun p => (Λ • (massiveOrbitEquiv hm ht p).val).spatialPart) :=
  (massiveOrbitEquiv hm ht).symm.bijective.comp
    ((MulAction.toPerm Λ).bijective.comp (massiveOrbitEquiv hm ht).bijective)

/-- The spatial derivative is the spatial projection of the Lorentz transform of a
four-momentum tangent to the mass shell. -/
lemma fderiv_spatialPart_smul_massiveOrbitEquiv (p v : P) :
    fderiv ℝ (fun x => (Λ • (massiveOrbitEquiv hm ht x).val).spatialPart) p v =
      (Λ • (fderiv ℝ (fun x => (massiveOrbitEquiv hm ht x).val) p v)).spatialPart := by
  have h := (differentiable_massiveOrbitEquiv_val hm ht p).hasFDerivAt
  exact DFunLike.congr_fun (((spatialCLM 3).hasFDerivAt.comp p
    ((actionCLM Λ.val).hasFDerivAt.comp p h)).fderiv) v

open Matrix in
/-- Augment the tangent columns of the future massive shell by placing the inverse Lorentz
transform of the time basis vector first. The Lorentz transformation `Λ` sends this first
column to the time basis vector. The spatial block is the derivative of the transformed
spatial momentum. -/
lemma mul_fromBlocks_fderiv_massiveOrbitEquiv (p : P) :
    let k := (massiveOrbitEquiv hm ht p).val
    let u := Λ.val⁻¹ • (basis (Sum.inl 0) : Vector 3)
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let T := fderiv ℝ (fun x => (massiveOrbitEquiv hm ht x).val) p
    let J := fderiv ℝ (fun x => (Λ • (massiveOrbitEquiv hm ht x).val).spatialPart) p
    let A : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => u.timeComponent
    let B : Matrix (Fin 1) (Fin 3) ℝ := of fun _ j => p j / k.timeComponent
    let C : Matrix (Fin 3) (Fin 1) ℝ := of fun i _ => u.spatialPart i
    let M := fromBlocks A B C (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let R : Matrix (Fin 1) (Fin 3) ℝ := of fun _ j => (Λ.val • T (b j)).timeComponent
    Λ.val.val * M = fromBlocks 1 R 0
      (LinearMap.toMatrix b.toBasis b.toBasis J.toLinearMap) := by
  intro k u b T J A B C M R
  have hcol (i) (j : Fin 3) : M i (.inr j) = T (b j) i := by
    rcases i with i | i <;>
      simp [T, fderiv_massiveOrbitEquiv_val_apply, M, B, k, b, EuclideanSpace.inner_single_right,
        Matrix.one_apply, Pi.single_apply, eq_comm]
  ext i j
  rcases j with j | j
  · fin_cases j
    have hu : Λ.val • u = basis (.inl 0) := smul_inv_smul _ _
    rw [smul_eq_mulVec] at hu
    refine (congrArg (fun v : Vector 3 => v i) hu).trans ?_
    rcases i with i | i <;> simp [basis_apply, Matrix.one_apply, eq_comm]
  · rw [Matrix.mul_apply]; simp only [hcol]
    have ha := congrArg (fun v : Vector 3 => v i) (smul_eq_mulVec Λ.val (T (b j))).symm
    refine ha.trans ?_
    rcases i with i | i
    · fin_cases i; rfl
    · simp only [fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
        OrthonormalBasis.coe_toBasis, J, fderiv_spatialPart_smul_massiveOrbitEquiv]
      rfl

open Matrix in
/-- The determinant of the spatial momentum transformation is the ratio of final to initial
energy. To compute it, augment the three tangent columns by the inverse transform of the
time basis vector. The transformed matrix then has a unit first column. -/
lemma det_fderiv_spatialPart_smul_massiveOrbitEquiv (p : P) :
    (fderiv ℝ (fun x => (Λ • (massiveOrbitEquiv hm ht x).val).spatialPart) p).det =
      (Λ • (massiveOrbitEquiv hm ht p).val).timeComponent /
        (massiveOrbitEquiv hm ht p).val.timeComponent := by
  let k := (massiveOrbitEquiv hm ht p).val
  have hd := congrArg Matrix.det (mul_fromBlocks_fderiv_massiveOrbitEquiv hm ht Λ p)
  rw [det_mul, show Λ.val.val.det = 1 from Λ.property.1, one_mul, det_fromBlocks_zero₂₁,
    det_one, one_mul, LinearMap.det_toMatrix] at hd
  have hk : 0 < k.timeComponent := by simp only [k, timeComponent_massiveOrbitEquiv]; positivity
  refine hd.symm.trans ?_
  rw [det_fromBlocks_one₂₂, det_fin_one]
  rw [Subgroup.smul_def, timeComponent_smul_eq_minkowskiProduct_inv_smul_basis Λ.val k,
    minkowskiProduct_eq_timeComponent_spatialPart, Matrix.sub_apply, Matrix.mul_apply, sub_div,
    mul_div_cancel_left₀ _ hk.ne',
    PiLp.inner_apply,
    Finset.sum_div]
  rw [show k.spatialPart = p from spatialPart_massiveOrbitEquiv hm ht p]
  simp [RCLike.inner_apply, ← mul_div_assoc, mul_comm]

end Lorentz.Vector
