/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.ArakiWyssTwoPointFunction

/-!
# The left Araki–Wyss embedding
## i. Overview

Each mode has a mean occupation between zero and one. On a doubled system we give the
first copy the square root of the vacancy probability as amplitude and the second copy
the square root of the occupation probability. Conjugation on the second copy exchanges
particles and holes.

## ii. Key results

- `inner_arakiWyssMap` gives the complex overlap of doubled labels.
- `innerₗ_arakiWyssMap` shows that the real inner product is preserved.

## iii. Table of contents

- A. Doubling the modes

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

/-! ## A. Doubling the modes -/

/-- The real-linear embedding of one-particle labels for the left Araki–Wyss fields
with mean occupations `ρ`. -/
def arakiWyssMap : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin (n + n)) where
  toFun x := WithLp.toLp 2 (Fin.append (fun i => (Real.sqrt (1 - ρ i) : ℂ) * x i)
    (fun i => (Real.sqrt (ρ i) : ℂ) * conj (x i)))
  map_add' x y := by
    ext i
    cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat, mul_add]
  map_smul' r x := by
    ext i
    cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat, mul_left_comm]

lemma arakiWyssMap_apply (x : EuclideanSpace ℂ (Fin n)) (i : Fin (n + n)) :
    arakiWyssMap ρ x i = Fin.append (fun j => (Real.sqrt (1 - ρ j) : ℂ) * x j)
      (fun j => (Real.sqrt (ρ j) : ℂ) * conj (x j)) i := rfl

/-- The overlap of one-particle labels under the left Araki–Wyss embedding weights the
particle and hole overlaps by the vacancy and occupation probabilities respectively. -/
lemma inner_arakiWyssMap (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪arakiWyssMap ρ x, arakiWyssMap ρ y⟫_ℂ =
      arakiWyssTwoPointFunction ρ x y := by
  simp only [arakiWyssTwoPointFunction_apply, PiLp.inner_apply, Fin.sum_univ_add,
    arakiWyssMap_apply, Fin.append_left,
    Fin.append_right, RCLike.inner_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := congrArg Complex.ofReal (Real.sq_sqrt (sub_nonneg.mpr (ρ i).property.2))
  have h₂ := congrArg Complex.ofReal (Real.sq_sqrt (ρ i).property.1)
  push_cast at h₁ h₂
  linear_combination y i * conj (x i) * h₁ + x i * conj (y i) * h₂

/-- The left Araki–Wyss embedding preserves the real inner product that fixes the CAR. -/
lemma innerₗ_arakiWyssMap (x y : EuclideanSpace ℂ (Fin n)) :
    innerₗ _ (arakiWyssMap ρ x) (arakiWyssMap ρ y) = innerₗ _ x y := by
  have h := congrArg Complex.re (inner_arakiWyssMap ρ x y)
  simp only [arakiWyssTwoPointFunction_apply, PiLp.inner_apply, Complex.re_sum] at h
  simp only [innerₗ_apply_apply, PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [add_re, mul_re, sub_re, one_re, ofReal_re, conj_re, conj_im, mul_neg,
    sub_neg_eq_add, sub_im, one_im, ofReal_im, sub_self, mul_im, zero_mul, sub_zero,
    RCLike.inner_apply]
  ring

end QuantumMechanics.CARSystem
