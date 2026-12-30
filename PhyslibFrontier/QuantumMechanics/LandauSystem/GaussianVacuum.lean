/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.InnerProductSpace.Gaussian
public import PhyslibFrontier.QuantumMechanics.LandauSystem.LoweringOperator
/-!

# A Gaussian vacuum for the Landau Hamiltonian

## i. Overview

In the symmetric gauge a rotationally invariant Gaussian lies in the lowest Landau level.
We choose its value at the origin to be one rather than normalizing its L² norm.

## ii. Key results

- `LandauSystem.loweringOperator_gaussianVacuum` gives the vacuum equation.

## iii. Table of contents

- A. The radial Gaussian
- B. The symmetric gauge

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, section 1.4.3,
  https://arxiv.org/pdf/1606.06687#page=26. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Constants Complex InnerProductSpace
open scoped SchwartzMap

variable (S : LandauSystem) (h : 0 < S.charge * S.field)

/-!

## A. The radial Gaussian

-/

/-- An unnormalized Gaussian vacuum for the symmetric gauge at the given charge and field. -/
def gaussianVacuum (h : 0 < S.charge * S.field) : 𝓢(Space 2, ℂ) :=
  gaussian₀ ℂ (LinearEquiv.smulOfNeZero ℝ (Space 2)
    (Real.sqrt (S.charge * S.field / (2 * ℏ.val)))
    (Real.sqrt_pos.mpr (div_pos h (mul_pos zero_lt_two ℏ_pos))).ne').toContinuousLinearEquiv.symm

lemma gaussianVacuum_apply (x : Space 2) :
    S.gaussianVacuum h x = Real.exp (-(S.charge * S.field / (4 * ℏ.val)) * ‖x‖ ^ 2) := by
  simp only [gaussianVacuum, gaussian₀, gaussian_apply, sub_zero,
    ContinuousLinearEquiv.symm_symm]
  have hs (e : Space 2 ≃ₗ[ℝ] Space 2) : e.toContinuousLinearEquiv x = e x := rfl
  simp only [hs,
    LinearEquiv.smulOfNeZero_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_pos h (mul_pos zero_lt_two ℏ_pos)).le]
  congr 2
  ring

lemma gaussianVacuum_ne_zero : S.gaussianVacuum h ≠ 0 := by
  intro he
  have hx := S.gaussianVacuum_apply h 0
  simp [he] at hx

lemma deriv_gaussianVacuum (i : Fin 2) (x : Space 2) :
    ∂[i] (S.gaussianVacuum h) x =
      -(S.charge * S.field / (2 * (ℏ.val : ℂ))) * x i * S.gaussianVacuum h x := by
  let c := -(S.charge * S.field / (4 * ℏ.val))
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_mul c).exp
  simp only [id_eq, c] at hd
  rw [funext (S.gaussianVacuum_apply h), Space.deriv_ofReal hd.differentiableAt,
    Space.deriv_eq, hd.fderiv]
  simp only [neg_mul, ContinuousLinearMap.comp_id, neg_smul, smul_neg, neg_apply, smul_apply,
    coe_innerSL_apply, Space.inner_basis, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, ofReal_neg,
    ofReal_mul, ofReal_exp, ofReal_div, ofReal_ofNat, ofReal_pow, neg_inj]
  ring

/-!

## B. The symmetric gauge

-/

variable (m q B : ℝ) (hm : 0 < m)

/-- The cyclotron lowering operator annihilates the symmetric-gauge Gaussian vacuum. -/
lemma loweringOperator_gaussianVacuum (hqB : 0 < q * B) :
    let T := linearGauge m q B (1 / 2) hm
    T.loweringOperator (T.gaussianVacuum hqB) = 0 := by
  intro T
  ext x
  simp only [loweringOperator, smul_apply, add_apply,
    smul_eq_mul, kineticMomentum_apply,
    zero_apply]
  apply mul_eq_zero_of_right
  rw [T.deriv_gaussianVacuum hqB, T.deriv_gaussianVacuum hqB]
  simp [T, linearGauge, Space.coordCLM_apply, Space.coord_apply]
  have hn : (ℏ.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr ℏ_pos.ne'
  field_simp
  ring_nf
  simp [I_sq]

end QuantumMechanics.LandauSystem
