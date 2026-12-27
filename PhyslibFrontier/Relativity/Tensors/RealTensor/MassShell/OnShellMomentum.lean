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
# The on-shell four-momentum of a spatial momentum

## i. Overview

A particle on the positive-energy shell of a four-momentum `q` is fixed by its spatial momentum
`p`. Its time component, the energy divided by the speed of light, is the positive root
`√(‖p‖² + ⟪q, q⟫ₘ)`. We call the resulting four-vector the on-shell four-momentum of `p`.

The invariant integration measure over a positive-energy shell is
`d³p / (2 √(‖p‖² + ⟪q, q⟫ₘ))` in these coordinates: Lebesgue measure divided by twice the
energy. Its Lorentz invariance comes from the Jacobian of a Lorentz transformation in spatial
momentum coordinates. This Jacobian is the ratio of the final to the initial energy. We prove it
once here, for every shell with `0 ≤ ⟪q, q⟫ₘ`. The massive and the massless orbit measures both
use it. On the massless shell the spatial momentum must be nonzero, since the zero four-vector is
not on the shell.

## ii. Key results

- `onShellMomentum` : the four-momentum on the positive-energy shell of a four-momentum `q`,
  with a given spatial momentum.
- `onShellMomentum_spatialPart_smul` : a Lorentz transformation keeps a four-momentum on the
  shell, so it is the on-shell four-momentum of its new spatial momentum.
- `det_fderiv_spatialPart_smul_onShellMomentum` : the spatial Jacobian is the ratio of final to
  initial energy.
- `setLIntegral_image_spatialPart_smul_onShellMomentum` : the measure
  `d³p / (2 √(‖p‖² + ⟪q, q⟫ₘ))` is invariant under restricted Lorentz transformations.

## iii. Table of contents

- A. The on-shell four-momentum
- B. The spatial Jacobian
- C. The invariant measure in spatial coordinates

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, pp. 186–187 (the positive-energy massive and massless momentum
  orbits under the restricted Lorentz group).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/186>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 2.3, eq. (2.40),
  invariant momentum integration. [ref: peskin_schroeder_qft]
-/

@[expose] public noncomputable section

namespace Lorentz.Vector

open LorentzGroup MeasureTheory

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-!
## A. The on-shell four-momentum
-/

variable (q : Vector 3)

/-- The four-momentum with spatial momentum `p` on the positive-energy shell of the
four-momentum `q`. Its time component is the positive root `√(‖p‖² + ⟪q, q⟫ₘ)`. -/
def onShellMomentum (p : P) : Vector 3 :=
  ⟨Sum.elim (fun _ => √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)) p⟩

lemma timeComponent_onShellMomentum (p : P) :
    (onShellMomentum q p).timeComponent = √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := rfl

lemma spatialPart_onShellMomentum (p : P) : (onShellMomentum q p).spatialPart = p := rfl

lemma continuous_onShellMomentum : Continuous (onShellMomentum q) := by
  apply continuous_of_apply
  rintro (i | i) <;> simp only [onShellMomentum, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

/-- The on-shell four-momentum has the same Minkowski square as the four-momentum `q` defining
the shell, whenever the square root defining its energy is real. -/
lemma minkowskiProduct_onShellMomentum_self {p : P} (hp : 0 ≤ ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    ⟪onShellMomentum q p, onShellMomentum q p⟫ₘ = ⟪q, q⟫ₘ := by
  rw [minkowskiProduct_self_eq_sq_sub, timeComponent_onShellMomentum, spatialPart_onShellMomentum,
    Real.sq_sqrt hp]
  ring

/-- If the four-momentum `q` defining the shell has positive energy, the on-shell four-momentum
lies in the orbit of `q`. -/
lemma onShellMomentum_mem_orbit (ht : 0 < q.timeComponent) {p : P}
    (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) : onShellMomentum q p ∈ MulAction.orbit (restricted 3) q := by
  rw [mem_orbit_iff, minkowskiProduct_onShellMomentum_self q hp.le, sign_pos ht,
    sign_eq_one_iff, timeComponent_onShellMomentum]
  exact ⟨rfl, Or.inr (Real.sqrt_pos.mpr hp)⟩

/-- A four-momentum of nonnegative energy with the same Minkowski square as the four-momentum
`q` defining the shell is the on-shell four-momentum of its spatial part. -/
lemma onShellMomentum_spatialPart {v : Vector 3} (hv : ⟪v, v⟫ₘ = ⟪q, q⟫ₘ)
    (ht : 0 ≤ v.timeComponent) : onShellMomentum q v.spatialPart = v := by
  rw [minkowskiProduct_self_eq_sq_sub] at hv
  refine ext_of_apply fun i => ?_
  rcases i with i | i
  · rw [Subsingleton.elim i 0, ← timeComponent_eq_apply_inl_zero,
      ← timeComponent_eq_apply_inl_zero, timeComponent_onShellMomentum, ← hv, add_sub_cancel,
      Real.sqrt_sq ht]
  · rfl

/-- On the shell of a four-momentum `q` that is not spacelike (`0 ≤ ⟪q, q⟫ₘ`), a restricted
Lorentz transformation keeps the energy of an on-shell four-momentum positive. -/
lemma timeComponent_smul_onShellMomentum_pos (hq : 0 ≤ ⟪q, q⟫ₘ) {p : P}
    (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) (Λ : restricted 3) :
    0 < (Λ • onShellMomentum q p).timeComponent :=
  timeComponent_pos_of_mem_orbit ((minkowskiProduct_onShellMomentum_self q hp.le).symm ▸ hq)
    (Real.sqrt_pos.mpr hp) (MulAction.mem_orbit _ Λ)

/-- A restricted Lorentz transformation keeps a four-momentum of the shell on the shell, with
positive energy. So the transformed four-momentum is the on-shell four-momentum of its new spatial
momentum. -/
lemma onShellMomentum_spatialPart_smul (hq : 0 ≤ ⟪q, q⟫ₘ) {p : P}
    (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) (Λ : restricted 3) :
    onShellMomentum q (Λ • onShellMomentum q p).spatialPart = Λ • onShellMomentum q p :=
  onShellMomentum_spatialPart q ((minkowskiProduct_self_eq_of_mem_orbit
    (MulAction.mem_orbit _ Λ)).trans (minkowskiProduct_onShellMomentum_self q hp.le))
    (timeComponent_smul_onShellMomentum_pos q hq hp Λ).le

/-!
## B. The spatial Jacobian
-/

lemma hasFDerivAt_timeComponent_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    HasFDerivAt (fun x => (onShellMomentum q x).timeComponent)
      ((1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) • (2 • innerSL ℝ p)) p :=
  ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.add_const ⟪q, q⟫ₘ).sqrt hp.ne'

/-- The gradient of the time component (energy over the speed of light) with respect to spatial
momentum is the velocity in units of the speed of light. -/
lemma fderiv_timeComponent_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) (v : P) :
    fderiv ℝ (fun x => (onShellMomentum q x).timeComponent) p v =
      inner ℝ p v / (onShellMomentum q p).timeComponent := by
  rw [(hasFDerivAt_timeComponent_onShellMomentum q hp).fderiv, timeComponent_onShellMomentum]
  simp only [one_div, mul_inv_rev, smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  ring

lemma differentiableAt_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    DifferentiableAt ℝ (onShellMomentum q) p := by
  rw [← (equivPi 3).comp_differentiableAt_iff, differentiableAt_pi]
  rintro (i | i) <;> simp only [Function.comp_apply, equivPi_apply]
  · fin_cases i
    exact (hasFDerivAt_timeComponent_onShellMomentum q hp).differentiableAt
  · exact (EuclideanSpace.proj i : P →L[ℝ] ℝ).differentiableAt

/-- A change `v` in spatial momentum determines the tangent vector to the shell. Its time
component follows from differentiating the mass-shell constraint. -/
lemma fderiv_onShellMomentum_apply {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) (v : P)
    (i : Fin 1 ⊕ Fin 3) :
    fderiv ℝ (onShellMomentum q) p v i =
      Sum.elim (fun _ => inner ℝ p v / (onShellMomentum q p).timeComponent) v i := by
  have h := fderiv_fun_comp (𝕜 := ℝ) (x := p) (coord_differentiableAt i (onShellMomentum q p))
    (differentiableAt_onShellMomentum q hp)
  rw [fderiv_coord] at h
  rw [← coordCLM_apply, ← ContinuousLinearMap.comp_apply, ← h]
  rcases i with i | i
  · fin_cases i
    exact fderiv_timeComponent_onShellMomentum q hp v
  · exact DFunLike.congr_fun (ContinuousLinearMap.fderiv (EuclideanSpace.proj i : P →L[ℝ] ℝ)) v

variable (Λ : restricted 3)

lemma differentiableAt_spatialPart_smul_onShellMomentum {p : P}
    (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    DifferentiableAt ℝ (fun x => (Λ • onShellMomentum q x).spatialPart) p :=
  (spatialCLM 3).differentiableAt.comp p ((actionCLM Λ.val).differentiableAt.comp p
    (differentiableAt_onShellMomentum q hp))

/-- The spatial derivative is the spatial projection of the Lorentz transform of a
four-momentum tangent to the shell. -/
lemma fderiv_spatialPart_smul_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) (v : P) :
    fderiv ℝ (fun x => (Λ • onShellMomentum q x).spatialPart) p v =
      (Λ • (fderiv ℝ (onShellMomentum q) p v)).spatialPart := by
  have h := (differentiableAt_onShellMomentum q hp).hasFDerivAt
  exact DFunLike.congr_fun (((spatialCLM 3).hasFDerivAt.comp p
    ((actionCLM Λ.val).hasFDerivAt.comp p h)).fderiv) v

open Matrix in
/-- Augment the tangent columns of the shell by placing the inverse Lorentz transform of the time
basis vector first. The Lorentz transformation `Λ` sends this first column to the time basis
vector. The spatial block is the derivative of the transformed spatial momentum. -/
lemma mul_fromBlocks_fderiv_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    let k := onShellMomentum q p
    let u := toVector Λ.val⁻¹
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let T := fderiv ℝ (onShellMomentum q) p
    let J := fderiv ℝ (fun x => (Λ • onShellMomentum q x).spatialPart) p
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
      simp [T, fderiv_onShellMomentum_apply q hp, M, B, k, b, EuclideanSpace.inner_single_right,
        Matrix.one_apply, Pi.single_apply, eq_comm]
  ext i j
  rcases j with j | j
  · fin_cases j
    have hu : Λ.val • u = basis (.inl 0) := by
      rw [← toVector_mul, mul_inv_cancel, toVector_eq_basis_iff_timeComponent_eq_one,
        lorentzGroupIsGroup_one_coe, Matrix.one_apply_eq]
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
        OrthonormalBasis.coe_toBasis, J, fderiv_spatialPart_smul_onShellMomentum q Λ hp]
      rfl

open Matrix in
/-- The determinant of the spatial momentum transformation is the ratio of final to initial
energy. To compute it, augment the three tangent columns by the inverse transform of the
time basis vector. The transformed matrix then has a unit first column. -/
lemma det_fderiv_spatialPart_smul_onShellMomentum {p : P} (hp : 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    (fderiv ℝ (fun x => (Λ • onShellMomentum q x).spatialPart) p).det =
      (Λ • onShellMomentum q p).timeComponent / (onShellMomentum q p).timeComponent := by
  let k := onShellMomentum q p
  have hd := congrArg Matrix.det (mul_fromBlocks_fderiv_onShellMomentum q Λ hp)
  rw [det_mul, show Λ.val.val.det = 1 from Λ.property.1, one_mul, det_fromBlocks_zero₂₁,
    det_one, one_mul, LinearMap.det_toMatrix] at hd
  have hk : 0 < k.timeComponent := Real.sqrt_pos.mpr hp
  refine hd.symm.trans ?_
  rw [det_fromBlocks_one₂₂, det_fin_one]
  rw [Subgroup.smul_def, smul_timeComponent_eq_toVector_minkowskiProduct Λ.val k,
    minkowskiProduct_symm, minkowskiProduct_eq_timeComponent_spatialPart,
    Matrix.sub_apply, Matrix.mul_apply, sub_div, mul_div_cancel_left₀ _ hk.ne', PiLp.inner_apply,
    Finset.sum_div]
  rw [show k.spatialPart = p from spatialPart_onShellMomentum q p]
  simp only [RCLike.inner_apply, conj_trivial, of_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-!
## C. The invariant measure in spatial coordinates
-/

/-- Different spatial momenta on the shell stay different after a restricted Lorentz
transformation: if two of them have the same transformed spatial momentum, they are equal. -/
lemma injOn_spatialPart_smul_onShellMomentum (hq : 0 ≤ ⟪q, q⟫ₘ) :
    Set.InjOn (fun x => (Λ • onShellMomentum q x).spatialPart)
      {p | 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ} := by
  intro x hx y hy hxy
  have h := congrArg (onShellMomentum q) hxy
  simp only [onShellMomentum_spatialPart_smul q hq hx, onShellMomentum_spatialPart_smul q hq hy,
    smul_left_cancel_iff] at h
  rw [← spatialPart_onShellMomentum q x, h, spatialPart_onShellMomentum]

/-- On the shell of a four-momentum `q` that is not spacelike (`0 ≤ ⟪q, q⟫ₘ`), the measure
`d³p / (2 √(‖p‖² + ⟪q, q⟫ₘ))` in spatial momentum coordinates `p` is invariant under restricted
Lorentz transformations. The set `t` of
spatial momenta must avoid the tip of the light cone, where the energy vanishes. The spatial
Jacobian cancels the change in the inverse energy weight. -/
lemma setLIntegral_image_spatialPart_smul_onShellMomentum (hq : 0 ≤ ⟪q, q⟫ₘ) {t : Set P}
    (ht : MeasurableSet t) (hpos : ∀ p ∈ t, 0 < ‖p‖ ^ 2 + ⟪q, q⟫ₘ) :
    ∫⁻ p in (fun x => (Λ • onShellMomentum q x).spatialPart) '' t,
        ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) =
      ∫⁻ p in t, ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht
    (fun p hp => (differentiableAt_spatialPart_smul_onShellMomentum q Λ (hpos p hp)).hasFDerivAt
      |>.hasFDerivWithinAt)
    ((injOn_spatialPart_smul_onShellMomentum q Λ hq).mono fun p hp => hpos p hp)]
  refine setLIntegral_congr_fun ht fun p hp => ?_
  have hk : 0 < √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := Real.sqrt_pos.mpr (hpos p hp)
  have ht' := congrArg timeComponent (onShellMomentum_spatialPart_smul q hq (hpos p hp) Λ)
  rw [timeComponent_onShellMomentum] at ht'
  have hΛ : 0 < √(‖(Λ • onShellMomentum q p).spatialPart‖ ^ 2 + ⟪q, q⟫ₘ) := by
    rw [ht']; exact timeComponent_smul_onShellMomentum_pos q hq (hpos p hp) Λ
  rw [det_fderiv_spatialPart_smul_onShellMomentum q Λ (hpos p hp), ← ht',
    timeComponent_onShellMomentum, abs_of_pos (div_pos hΛ hk),
    ← ENNReal.ofReal_mul (div_pos hΛ hk).le]
  congr 1
  field_simp

end Lorentz.Vector
