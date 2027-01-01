/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.DisplacedState
public import PhyslibFrontier.QuantumMechanics.WeylSystem.QuasiFreeCovariance.WeylSystem
/-!

# A family of quasi-free representations with Planck's constant

## i. Overview

To study the classical limit we need, for every value of Planck's constant `ℏ`, Weyl operators with
a state whose fluctuations are proportional to `ℏ`. Here they are built on one Hilbert space, from a
covariance `η` for the symplectic form `ω`.

For `ℏ ≥ 0` the operator of `x` is the Weyl operator of `√ℏ x` in the representation of `η`. A
negative `ℏ` reverses the sign of the symplectic form. This is done by a time reversal, a linear
map `R` of phase space with `ω(R x, R y) = -ω(x, y)`. For a particle it reverses the momentum.

## ii. Key results

- `WeylSystem.HbarFamily.quasiFreeRepresentation` : the family of Weyl systems.
- `WeylSystem.HbarFamily.isQuasiFree_quasiFreeRepresentation` : its vacuum is quasi-free with
  covariance `|ℏ| • η`, when `R` preserves `η`.
- `WeylSystem.HbarFamily.tendsto_inner_displacedState_prod_ofFn_quasiFreeRepresentation` : the
  classical limit of its coherent states, when `R` preserves `η`.

## iii. Table of contents

- A. The family
- B. The classical limit

## iv. References

* N. P. Landsman, Between classical and quantum, Section 5.1 (the classical limit of states),
  https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.SS1. [ref: landsman_2005]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

namespace HbarFamily

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}

/-!

## A. The family

-/

/-- The change of phase-space coordinates that turns the symplectic form `ω` into `ℏω` for a value
`ℏ` of Planck's constant, using the time reversal `R` when `ℏ` is negative. -/
def hbarCoordinates (R : V →ₗ[ℝ] V) (ℏ : ℝ) : V →ₗ[ℝ] V :=
  if 0 ≤ ℏ then √ℏ • LinearMap.id else √(-ℏ) • R

lemma hbarCoordinates_of_nonneg (R : V →ₗ[ℝ] V) {ℏ : ℝ} (h : 0 ≤ ℏ) :
    hbarCoordinates R ℏ = √ℏ • LinearMap.id :=
  ite_eq_left h

lemma hbarCoordinates_of_neg (R : V →ₗ[ℝ] V) {ℏ : ℝ} (h : ℏ < 0) :
    hbarCoordinates R ℏ = √(-ℏ) • R :=
  ite_eq_right h.not_ge

lemma apply_hbarCoordinates {R : V →ₗ[ℝ] V} (hR : ∀ x y, ω (R x) (R y) = -ω x y) (ℏ : ℝ)
    (x y : V) : ω (hbarCoordinates R ℏ x) (hbarCoordinates R ℏ y) = (ℏ • ω) x y := by
  rcases le_or_gt 0 ℏ with h | h
  · simp [hbarCoordinates_of_nonneg R h, ← mul_assoc, Real.mul_self_sqrt h]
  · simp [hbarCoordinates_of_neg R h, hR, ← mul_assoc, Real.mul_self_sqrt (neg_nonneg.2 h.le)]

lemma apply_self_hbarCoordinates {R : V →ₗ[ℝ] V} {η : LinearMap.BilinForm ℝ V}
    (hR : ∀ y, η (R y) (R y) = η y y) (ℏ : ℝ) (y : V) :
    η (hbarCoordinates R ℏ y) (hbarCoordinates R ℏ y) = |ℏ| * η y y := by
  rcases le_or_gt 0 ℏ with h | h
  · simp [hbarCoordinates_of_nonneg R h, ← mul_assoc, Real.mul_self_sqrt h, abs_of_nonneg h]
  · simp [hbarCoordinates_of_neg R h, hR, ← mul_assoc, Real.mul_self_sqrt (neg_nonneg.2 h.le),
      abs_of_neg h]

/-- The Weyl systems for every value of Planck's constant `ℏ`, on the Hilbert space of the
covariance `η`. The time reversal `R` reverses the sign of the symplectic form. -/
def quasiFreeRepresentation (η : QuasiFreeCovariance ω) (R : V →ₗ[ℝ] V)
    (hR : ∀ x y, ω (R x) (R y) = -ω x y) :
    HbarFamily ω (η.QuantumHilbertSpace →L[ℂ] η.QuantumHilbertSpace) where
  toWeylSystem ℏ := η.weylSystem.comp (hbarCoordinates R ℏ) (apply_hbarCoordinates hR ℏ)

variable (η : QuasiFreeCovariance ω) {R : V →ₗ[ℝ] V} (hR : ∀ x y, ω (R x) (R y) = -ω x y)

/-- If the time reversal `R` preserves the covariance `η`, the vacuum of the quasi-free Weyl systems
built from `η` and `R` is quasi-free with covariance `|ℏ| • η` for every value of Planck's constant
`ℏ`. -/
lemma isQuasiFree_quasiFreeRepresentation
    (hη : ∀ y, η.toBilinForm (R y) (R y) = η.toBilinForm y y) (ℏ : ℝ) :
    (quasiFreeRepresentation η R hR ℏ).IsQuasiFree (|ℏ| • η.toBilinForm) η.vacuum := fun y => by
  refine (η.isQuasiFree_vacuum (hbarCoordinates R ℏ y)).trans ?_
  rw [apply_self_hbarCoordinates hη]
  rfl

/-- The quasi-free Weyl systems built from a covariance `η`, one for each value of Planck's
constant, are regular. -/
lemma isRegular_quasiFreeRepresentation (ℏ : ℝ) :
    (quasiFreeRepresentation η R hR ℏ).IsRegular :=
  η.isRegular_weylSystem.comp _ (apply_hbarCoordinates hR ℏ)

/-!

## B. The classical limit

-/

open Complex Filter Topology
open scoped InnerProductSpace

/-- As Planck's constant `ℏ` tends to zero, the expectation value of a product of the Weyl operators
built from a covariance `η` and a time reversal `R` that preserves it, in their coherent state at
the phase-space point `ξ`, tends to the product of the classical values `e^{iω(ξ, xᵢ)}`. -/
lemma tendsto_inner_displacedState_prod_ofFn_quasiFreeRepresentation
    (hη : ∀ y, η.toBilinForm (R y) (R y) = η.toBilinForm y y) (ξ : V) {n : ℕ} (x : Fin n → V) :
    Tendsto (fun ℏ : ℝ =>
        ⟪(quasiFreeRepresentation η R hR).displacedState ℏ ξ η.vacuum,
          (List.ofFn fun i => quasiFreeRepresentation η R hR ℏ (x i)).prod
            ((quasiFreeRepresentation η R hR).displacedState ℏ ξ η.vacuum)⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (∏ i, cexp (I * ω ξ (x i)))) :=
  tendsto_inner_displacedState_prod_ofFn_apply_displacedState η.isAlt _
    (fun ℏ _ => isQuasiFree_quasiFreeRepresentation η hR hη ℏ) ξ x

end HbarFamily

end WeylSystem

end QuantumMechanics
