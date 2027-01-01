/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Matrix.PosSemidefExp
/-!

# Covariances of quasi-free states

## i. Overview

A quasi-free state of a Weyl system has Gaussian fluctuations, described by a covariance `η`, a
symmetric bilinear form on phase space. The uncertainty relation limits which covariances can
occur. The condition is `2 ω(x, y) ≤ η(x, x) + η(y, y)` for all phase-space vectors `x` and `y`,
where `ω` is the symplectic form.

The Weyl operators `W(x)` displace the state `Ω` to the states `W(x) Ω`. Quasi-freeness fixes their
overlaps, `⟨W(x) Ω, W(y) Ω⟩ = e^{iω(x, y)/2 - η(y - x, y - x)/4}`. The uncertainty relation makes
these a positive semidefinite kernel, which is what a Hilbert space of states needs.

## ii. Key results

- `WeylSystem.QuasiFreeCovariance` : a covariance that obeys the uncertainty relation.
- `WeylSystem.QuasiFreeCovariance.overlap` : the overlaps of the displaced states.
- `WeylSystem.QuasiFreeCovariance.sum_overlap_nonneg` : the overlaps form a positive semidefinite
  kernel.

## iii. Table of contents

- A. Covariances

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-!

## A. Covariances

-/

/-- The covariance of a quasi-free state, for the symplectic form `ω`. It is a symmetric bilinear
form `η` on phase space that obeys the uncertainty relation `2 ω(x, y) ≤ η(x, x) + η(y, y)`. -/
structure QuasiFreeCovariance (ω : LinearMap.BilinForm ℝ V) where
  /-- The bilinear form `η` of the covariance. -/
  toBilinForm : LinearMap.BilinForm ℝ V
  isAlt : ω.IsAlt
  isSymm : toBilinForm.IsSymm
  two_mul_apply_le : ∀ x y, 2 * ω x y ≤ toBilinForm x x + toBilinForm y y

namespace QuasiFreeCovariance

variable {ω : LinearMap.BilinForm ℝ V} (η : QuasiFreeCovariance ω)

/-- The overlap `⟨W(x) Ω, W(y) Ω⟩` of the states displaced by the Weyl operators `W(x)` and `W(y)`
from a quasi-free state `Ω` with covariance `η`. -/
def overlap (x y : V) : ℂ :=
  cexp (I * ω x y / 2 - η.toBilinForm (y - x) (y - x) / 4)

lemma conj_overlap (x y : V) : conj (η.overlap x y) = η.overlap y x := by
  have h : η.toBilinForm (y - x) (y - x) = η.toBilinForm (x - y) (x - y) := by
    rw [← neg_sub x y]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [overlap, overlap, ← exp_conj, ← LinearMap.IsAlt.neg η.isAlt x y, h]
  simp [map_ofNat, neg_div]

/-- By the uncertainty relation, the Hermitian form `(η + iω)/2` made of the covariance `η` and the
symplectic form `ω` is positive semidefinite on any finitely many phase-space vectors. -/
lemma posSemidef_toBilinForm_add_I_mul {ι : Type*} [Finite ι] (x : ι → V) :
    (of fun i j => ((η.toBilinForm (x i) (x j) : ℂ) + I * ω (x i) (x j)) / 2).PosSemidef := by
  have := Fintype.ofFinite ι
  refine .of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext i j
    rw [conjTranspose_apply, of_apply, of_apply, ← LinearMap.IsAlt.neg η.isAlt (x i),
      η.isSymm.eq]
    simp
  set a := ∑ i, (c i).re • x i
  set b := ∑ i, (c i).im • x i
  have hbil (β : LinearMap.BilinForm ℝ V) (u v : ι → ℝ) :
      β (∑ i, u i • x i) (∑ j, v j • x j) = ∑ i, ∑ j, u i * v j * β (x i) (x j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h : star c ⬝ᵥ (of fun i j =>
      ((η.toBilinForm (x i) (x j) : ℂ) + I * ω (x i) (x j)) / 2) *ᵥ c =
      (((η.toBilinForm a a + η.toBilinForm b b - (ω a b - ω b a)) / 2 : ℝ) : ℂ) +
        I * (((ω a a + ω b b + (η.toBilinForm a b - η.toBilinForm b a)) / 2 : ℝ) : ℂ) := by
    simp only [a, b, hbil, dotProduct, mulVec, of_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply Complex.ext <;> simp <;> ring
  rw [h, η.isAlt a, η.isAlt b, η.isSymm.eq b a, sub_self, add_zero, add_zero, zero_div,
    ofReal_zero, mul_zero, add_zero, zero_le_real, ← LinearMap.IsAlt.neg η.isAlt a b]
  linarith [η.two_mul_apply_le a b]

/-- The overlaps of the displaced states `W(x) Ω` of the quasi-free state `Ω` with covariance `η`
form a positive semidefinite kernel. -/
lemma sum_overlap_nonneg {ι : Type*} [Fintype ι] (x : ι → V) (c : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * η.overlap (x i) (x j) := by
  let d : ι → ℂ := fun i => cexp (-η.toBilinForm (x i) (x i) / 4)
  have h : 0 ≤ ∑ i, ∑ j, conj (d i * c i) *
      (cexp ((η.toBilinForm (x i) (x j) + I * ω (x i) (x j)) / 2) * (d j * c j)) := by
    have h := (η.posSemidef_toBilinForm_add_I_mul x).map_complex_exp.dotProduct_mulVec_nonneg
      fun i => d i * c i
    simp only [dotProduct, mulVec, Finset.mul_sum] at h
    exact h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have hd : conj (d i) = d i := by simp [d, ← exp_conj, map_ofNat]
  have ho : η.overlap (x i) (x j) =
      d i * d j * cexp ((η.toBilinForm (x i) (x j) + I * ω (x i) (x j)) / 2) := by
    simp only [overlap, d, ← exp_add, map_sub, LinearMap.sub_apply, η.isSymm.eq (x j) (x i)]
    push_cast
    ring_nf
  rw [ho, map_mul, hd]
  ring

end QuasiFreeCovariance

end WeylSystem

end QuantumMechanics
