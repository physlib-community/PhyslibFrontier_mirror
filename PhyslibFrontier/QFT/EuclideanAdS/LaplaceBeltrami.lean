/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import Mathlib.Analysis.Calculus.Deriv.ZPow
/-!

# The Laplace–Beltrami operator of Euclidean anti-de Sitter space

## i. Overview

A scalar field on Euclidean anti-de Sitter space is a function of the point `(z, x)`, with radial
coordinate `z` and boundary position `x`. Only its values at `z > 0` are physical. Its Laplacian
in the Poincaré metric is the operator that appears in the field equation of a scalar field.

## ii. Key results

- `EuclideanAdS.laplaceBeltrami` : the Laplacian of a scalar field in the anti-de Sitter metric.
- `EuclideanAdS.laplaceBeltrami_const_mul` : it commutes with multiplication by a constant.
- `EuclideanAdS.laplaceBeltrami_eq` : its expansion into radial and boundary derivatives.

## iii. Table of contents

- A. The Laplace–Beltrami operator

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (9) and (10), the scalar wave equation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>. [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open scoped Topology

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d)

/-!

## A. The Laplace–Beltrami operator

-/

/-- The Laplace–Beltrami operator of the Poincaré metric of Euclidean anti-de Sitter space acting
on a scalar field. It is the covariant divergence of the gradient. The first component of a point
is its radial coordinate and the second is its boundary position. -/
def laplaceBeltrami (φ : ℝ × Space d → ℝ)
    (p : ℝ × Space d) : ℝ :=
  (p.1 ^ (d + 1) * deriv (fun s => s ^ (1 - d : ℤ) * deriv (fun t => φ (t, p.2)) s) p.1
    + p.1 ^ 2 * Space.laplacian (fun v => φ (p.1, v)) p.2) / A.radius ^ 2

/-- The anti-de Sitter Laplacian of a constant multiple of a scalar field is that multiple of the
Laplacian of the field. -/
lemma laplaceBeltrami_const_mul (c : ℝ) (φ : ℝ × Space d → ℝ) (p : ℝ × Space d) :
    A.laplaceBeltrami (fun q => c * φ q) p = c * A.laplaceBeltrami φ p := by
  have hd (i : Fin d) (f : Space d → ℝ) :
      Space.deriv i (fun v => c * f v) = fun v => c * Space.deriv i f v := by
    funext v
    rw [Space.deriv_eq, Space.deriv_eq]
    exact congrArg (fun L => L (Space.basis i))
      (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) v)
  have hr (x : Space d) : (fun s : ℝ => s ^ (1 - d : ℤ) * deriv (fun t => c * φ (t, x)) s) =
      fun s => c * (s ^ (1 - d : ℤ) * deriv (fun t => φ (t, x)) s) := by
    funext s
    rw [deriv_const_mul_field, mul_left_comm]
  rw [laplaceBeltrami, laplaceBeltrami, Space.laplacian_eq_sum_snd_deriv,
    Space.laplacian_eq_sum_snd_deriv]
  simp only [hr, hd, ← Finset.mul_sum]
  rw [deriv_const_mul_field]
  ring

/-- For a field twice differentiable in the radial coordinate, the anti-de Sitter Laplacian is
the rescaled flat Laplacian in the radial and boundary coordinates plus a first radial derivative
term. -/
lemma laplaceBeltrami_eq {φ : ℝ × Space d → ℝ} {z φ₂ : ℝ}
    {x : Space d} {φ₁ : ℝ → ℝ} (hz : z ≠ 0)
    (h₁ : ∀ᶠ s in 𝓝 z, HasDerivAt (fun t => φ (t, x)) (φ₁ s) s) (h₂ : HasDerivAt φ₁ φ₂ z) :
    A.laplaceBeltrami φ (z, x) =
      (z ^ 2 * (φ₂ + Space.laplacian (fun v => φ (z, v)) x) + (1 - d) * z * φ₁ z) /
        A.radius ^ 2 := by
  have h : (fun s => s ^ (1 - d : ℤ) * deriv (fun t => φ (t, x)) s) =ᶠ[𝓝 z]
      fun s => s ^ (1 - d : ℤ) * φ₁ s := by
    filter_upwards [h₁] with s hs
    rw [hs.deriv]
  have e₁ : z ^ (d + 1) * z ^ (1 - d : ℤ) = z ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hz, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have e₂ : z ^ (d + 1) * z ^ (1 - d - 1 : ℤ) = z := by
    rw [← zpow_natCast, ← zpow_add₀ hz]
    convert zpow_one z using 2
    push_cast
    ring
  rw [laplaceBeltrami]
  dsimp only
  rw [h.deriv_eq,
    ((hasDerivAt_zpow (1 - d : ℤ) z (Or.inl hz)).fun_mul h₂).deriv]
  push_cast
  congr 1
  linear_combination φ₂ * e₁ + (1 - d) * φ₁ z * e₂

end EuclideanAdS
