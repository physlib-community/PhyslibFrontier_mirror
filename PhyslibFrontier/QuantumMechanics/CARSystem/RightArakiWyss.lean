/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.KleinTransform
public import PhyslibFrontier.QuantumMechanics.CARSystem.LeftArakiWyss
public import PhyslibFrontier.QuantumMechanics.CARSystem.ParityOperator

/-!
# The right Araki–Wyss representation for finitely many fermion modes

## i. Overview

The left Araki–Wyss fields describe partially occupied fermion modes in the vacuum of a doubled
system. The right fields are a second copy of the modes in the same system.

The construction of a right field changes the left one in three steps. First, the occupation `ρ i`
of each mode is replaced by `1 - ρ i`. Second, the label in the doubled system is multiplied by the
imaginary unit `I`. Third, the field is Klein transformed with the parity operator of the doubled
system.

Every right field commutes with every left field. In the doubled vacuum the right fields obey
Wick's rule, and their two-point function is the complex conjugate of the left one. The two sides
are correlated exactly through the partially occupied modes.

## ii. Key results

- `CARSystem.rightArakiWyss` is the CAR system of the right fields.
- `CARSystem.commute_leftArakiWyss_rightArakiWyss` says that the two sides commute.
- `CARSystem.twoPointFunction_rightArakiWyss` and `CARSystem.IsQuasiFree.rightArakiWyss` give the
  two-point function and Wick's rule.
- `CARSystem.inner_leftArakiWyss_rightArakiWyss` gives the correlation between the two sides.

## iii. Table of contents

- A. The right fields
- B. The doubled vacuum

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and
  Anticommutation Relations, section 10.2, Theorem 43,
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} (ρ : Fin n → Set.Icc (0 : ℝ) 1)

/-! ## A. The right fields -/

section Algebraic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (D : CARSystem (innerₗ (EuclideanSpace ℂ (Fin (n + n)))) A)

/-- The right Araki–Wyss fields with occupations `ρ` in a doubled CAR system `D`. -/
def rightArakiWyss : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n))) A :=
  (D.kleinTransform D.parityOperator D.star_parityOperator D.parityOperator_mul_self
    D.parityOperator_mul_apply).comp (I • arakiWyssMap fun i => unitInterval.symm (ρ i))
      fun x y => by
    rw [← innerₗ_arakiWyssMap (fun i => unitInterval.symm (ρ i)) x y]
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Complex.inner]

lemma rightArakiWyss_apply (x : EuclideanSpace ℂ (Fin n)) :
    D.rightArakiWyss ρ x =
      I • (D.parityOperator * D (I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) x)) := rfl

/-- The product of two right Araki–Wyss fields is the product of two fields of the doubled
system. -/
lemma rightArakiWyss_mul_rightArakiWyss (x y : EuclideanSpace ℂ (Fin n)) :
    D.rightArakiWyss ρ x * D.rightArakiWyss ρ y =
      D (I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) x) *
        D (I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) y) :=
  D.kleinTransform_mul_kleinTransform D.parityOperator D.star_parityOperator
    D.parityOperator_mul_self D.parityOperator_mul_apply _ _

/-- Every left Araki–Wyss field commutes with every right one. -/
lemma commute_leftArakiWyss_rightArakiWyss (x y : EuclideanSpace ℂ (Fin n)) :
    Commute (D.leftArakiWyss ρ x) (D.rightArakiWyss ρ y) := by
  refine D.commute_apply_kleinTransform D.parityOperator D.star_parityOperator
    D.parityOperator_mul_self D.parityOperator_mul_apply
    (x := arakiWyssMap ρ x) (y := I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) y) ?_
  simp only [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [-Fin.natAdd_eq_addNat, arakiWyssMap_apply, Complex.inner, unitInterval.coe_symm_eq]
  ring

end Algebraic

/-! ## B. The doubled vacuum -/

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : CARSystem (innerₗ (EuclideanSpace ℂ (Fin (n + n)))) (H →L[ℂ] H)} {Ψ : H}

/-- In the doubled vacuum the two-point function of the right Araki–Wyss fields is the complex
conjugate of the two-point function of the left ones. -/
lemma twoPointFunction_rightArakiWyss (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    (D.rightArakiWyss ρ).twoPointFunction Ψ x y = conj (arakiWyssTwoPointFunction ρ x y) := by
  rw [twoPointFunction_eq_inner, ← mul_apply_eq_comp, rightArakiWyss_mul_rightArakiWyss,
    mul_apply_eq_comp, ← twoPointFunction_eq_inner, hv]
  simp only [inner_smul_left, inner_smul_right, conj_I, neg_mul, mul_neg, ← mul_assoc, I_mul_I,
    one_mul, neg_neg, inner_arakiWyssMap, arakiWyssTwoPointFunction_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [unitInterval.coe_symm_eq]
  ring

/-- A quasi-free doubled vacuum is quasi-free for the right Araki–Wyss fields. -/
lemma IsQuasiFree.rightArakiWyss (h : D.IsQuasiFree Ψ)
    (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ) : (D.rightArakiWyss ρ).IsQuasiFree Ψ :=
  (h.kleinTransform _ _ _ (parityOperator_apply_eq_self_of_twoPointFunction_eq_inner hv)).comp _ _

/-- In the doubled vacuum a left and a right Araki–Wyss field are correlated through each mode with
weight `2 √(ρ i (1 - ρ i))`, where `ρ i` is the mean occupation of mode `i`. -/
lemma inner_leftArakiWyss_rightArakiWyss (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪Ψ, D.leftArakiWyss ρ x (D.rightArakiWyss ρ y Ψ)⟫_ℂ =
      ∑ i, ((2 * √((ρ i : ℝ) * (1 - ρ i)) * (conj (x i) * y i).re : ℝ) : ℂ) := by
  have hP := parityOperator_apply_eq_self_of_twoPointFunction_eq_inner hv
  have h : D.parityOperator (D (I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) y) Ψ) =
      -D (I • arakiWyssMap (fun i => unitInterval.symm (ρ i)) y) Ψ := by
    rw [← mul_apply_eq_comp, parityOperator_mul_apply, neg_apply, mul_apply_eq_comp, hP]
  rw [rightArakiWyss_apply, smul_apply, mul_apply_eq_comp, h, smul_neg, map_neg, map_smul,
    inner_neg_right, inner_smul_right, leftArakiWyss_apply, ← twoPointFunction_eq_inner, hv,
    inner_smul_right, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
  simp only [PiLp.inner_apply, Fin.sum_univ_add, arakiWyssMap_apply, Fin.append_left,
    Fin.append_right, RCLike.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_mul (ρ i).property.1]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel, map_mul, conj_ofReal,
    starRingEnd_self_apply]
  push_cast [re_eq_add_conj]
  simp only [map_mul, starRingEnd_self_apply]
  ring

end QuantumMechanics.CARSystem
