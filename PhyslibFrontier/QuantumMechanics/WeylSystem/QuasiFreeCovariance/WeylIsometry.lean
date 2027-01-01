/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.QuasiFreeCovariance.QuantumHilbertSpace
/-!

# The Weyl operators of a quasi-free covariance

## i. Overview

In the Hilbert space of a quasi-free covariance, the Weyl operator of a phase-space vector `x`
sends the vector standing for the displaced state `W(y) Ω` to the one for `W(x + y) Ω`, times a
phase. Quasi-freeness fixes the overlaps of these vectors, so this map preserves the norm of
finite superpositions. It extends to an isometry of the whole space, because the vectors span a
dense subspace.

## ii. Key results

- `WeylSystem.QuasiFreeCovariance.weylIsometry` : the Weyl operator of a phase-space vector, as an
  isometry.
- `WeylSystem.QuasiFreeCovariance.weylIsometry_displacedVacuum` : its action on the displaced
  vacua.
- `WeylSystem.QuasiFreeCovariance.weylIsometry_mul_weylIsometry` : the Weyl relation.

## iii. Table of contents

- A. The Weyl operators

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

open Complex Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace QuasiFreeCovariance

variable {ω : LinearMap.BilinForm ℝ V} (η : QuasiFreeCovariance ω)

/-!

## A. The Weyl operators

-/

/-- The map from coefficients to the superposition of the displaced vacua of the quasi-free state
with covariance `η`, each further displaced by the phase-space vector `x`. -/
def translate (x : V) : (V →₀ ℂ) →ₗ[ℂ] η.QuantumHilbertSpace :=
  Finsupp.linearCombination ℂ fun y => cexp (-(I * ω x y) / 2) • η.displacedVacuum (x + y)

lemma norm_translate (x : V) (c : V →₀ ℂ) :
    ‖η.translate x c‖ = ‖Finsupp.linearCombination ℂ η.displacedVacuum c‖ := by
  simp only [@norm_eq_sqrt_re_inner ℂ, translate, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right,
    inner_displacedVacuum]
  congr 2
  refine Finsupp.sum_congr fun z _ => congrArg (c z * ·) ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun y _ => ?_
  have h : conj (cexp (-(I * ω x y) / 2)) * (cexp (-(I * ω x z) / 2) *
      η.overlap (x + y) (x + z)) = η.overlap y z := by
    rw [overlap, overlap, ← exp_conj, ← exp_add, ← exp_add, add_sub_add_left_eq_sub]
    congr 1
    simp only [map_add, LinearMap.add_apply, η.isAlt x, ← LinearMap.IsAlt.neg η.isAlt x y,
      map_div₀, map_neg, map_mul, conj_I, conj_ofReal, map_ofNat]
    push_cast
    ring
  rw [← h]
  ring

/-- The Weyl operator of the phase-space vector `x`, as an isometry of the Hilbert space of the
quasi-free state with covariance `η`. -/
def weylIsometry (x : V) : η.QuantumHilbertSpace →ₗᵢ[ℂ] η.QuantumHilbertSpace :=
  (η.translate x).extendOfIsometry η.denseRange_linearCombination_displacedVacuum
    (η.norm_translate x)

lemma weylIsometry_displacedVacuum (x y : V) :
    η.weylIsometry x (η.displacedVacuum y) =
      cexp (-(I * ω x y) / 2) • η.displacedVacuum (x + y) := by
  have h := (η.translate x).extendOfIsometry_eq η.denseRange_linearCombination_displacedVacuum
    (η.norm_translate x) (Finsupp.single y 1)
  simpa [weylIsometry, translate] using h

lemma weylIsometry_mul_weylIsometry (x y : V) :
    (η.weylIsometry x).toContinuousLinearMap * (η.weylIsometry y).toContinuousLinearMap =
      cexp (-(I * ω x y) / 2) • (η.weylIsometry (x + y)).toContinuousLinearMap := by
  refine η.ext_displacedVacuum fun z => ?_
  simp only [mul_apply_eq_comp, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    weylIsometry_displacedVacuum, map_smul, smul_smul, ← exp_add, add_assoc]
  congr 2
  simp only [map_add, LinearMap.add_apply]
  push_cast
  ring

lemma weylIsometry_zero : (η.weylIsometry 0).toContinuousLinearMap = 1 :=
  η.ext_displacedVacuum fun y => by simp [weylIsometry_displacedVacuum]

lemma weylIsometry_mul_weylIsometry_neg (x : V) :
    (η.weylIsometry x).toContinuousLinearMap * (η.weylIsometry (-x)).toContinuousLinearMap = 1 := by
  simp [weylIsometry_mul_weylIsometry, η.isAlt x, weylIsometry_zero]

lemma star_weylIsometry_mul_weylIsometry (x : V) :
    star (η.weylIsometry x).toContinuousLinearMap * (η.weylIsometry x).toContinuousLinearMap = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (η.weylIsometry x).norm_map

lemma star_weylIsometry (x : V) :
    star (η.weylIsometry x).toContinuousLinearMap =
      (η.weylIsometry (-x)).toContinuousLinearMap := by
  rw [← mul_one (star _), ← η.weylIsometry_mul_weylIsometry_neg x, ← mul_assoc,
    η.star_weylIsometry_mul_weylIsometry, one_mul]

end QuasiFreeCovariance

end WeylSystem

end QuantumMechanics
