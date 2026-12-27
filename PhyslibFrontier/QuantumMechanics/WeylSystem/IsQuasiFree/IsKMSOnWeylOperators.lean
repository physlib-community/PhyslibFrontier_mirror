/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsKMSOnWeylOperators
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Basic
public import PhyslibFrontier.SpaceAndTime.Space.FreeTwoPointFunction
/-!

# The KMS condition in quasi-free states

## i. Overview

Take `n` harmonic oscillators with frequencies `ε_i`, in units with `ħ = 1`. Thermal equilibrium at
inverse temperature `β` is expressed by the KMS condition, `WeylSystem.IsKMSOnWeylOperators`.

Let `Ω` be a quasi-free state where oscillator `i` holds `ρ_i` quanta on average. It is stationary,
and its correlations are given by the two-point function `Space.freeTwoPointFunction`. We show that
it satisfies the KMS condition if `ρ_i (e^{β ε_i} - 1) = 1` for every oscillator. This is the
Bose–Einstein distribution of the quanta.

## ii. Key results

- `WeylSystem.IsQuasiFree.inner_apply_freeEvolution` : the state is stationary.
- `WeylSystem.IsQuasiFree.inner_apply_mul_apply_freeEvolution` : the correlations at real times.
- `WeylSystem.IsQuasiFree.isKMSOnWeylOperators` : the free thermal states satisfy the KMS
  condition.

## iii. Table of contents

- A. Correlations in a quasi-free state
- B. Thermal equilibrium

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (11) and (12) (the free dynamics, and the vacuum of the
  Araki–Woods representation is a KMS vector for the density `γ = e^{-βh}`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped InnerProductSpace NNReal

variable {n : ℕ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Correlations in a quasi-free state

-/

variable {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} {ρ : Fin n → ℝ≥0} {Ω : H}

/-- A quasi-free state with the covariance of given occupation numbers is stationary under the free
evolution. -/
lemma IsQuasiFree.inner_apply_freeEvolution
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (y : Space n × Space n) : ⟪Ω, W (Space.freeEvolution ε t y) Ω⟫_ℂ = ⟪Ω, W y Ω⟫_ℂ := by
  rw [h, h, Space.occupationCovariance_freeEvolution]

/-- In a quasi-free state of free oscillators, the correlation of `W(x)` with `W(y)` evolved for the
time `t` is the product of their expectation values times `e^{-G}`, where `G` is the two-point
function of the phase-space vectors `x` and `y` at the time `t`. -/
lemma IsQuasiFree.inner_apply_mul_apply_freeEvolution
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (x y : Space n × Space n) :
    ⟪Ω, (W x * W (Space.freeEvolution ε t y)) Ω⟫_ℂ =
      ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ * cexp (-Space.freeTwoPointFunction ρ ε x y t) := by
  rw [h.inner_apply_mul_apply, h.inner_apply_freeEvolution, Space.freeTwoPointFunction_ofReal]

/-- In a quasi-free state of free oscillators, the correlation of `W(y)` evolved for the time `t`
with `W(x)` is the product of their expectation values times `e^{-G}`, where `G` is the two-point
function of the phase-space vectors `y` and `x` at the time `-t`. -/
lemma IsQuasiFree.inner_apply_freeEvolution_mul_apply
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω) (ε : Fin n → ℝ) (t : ℝ)
    (x y : Space n × Space n) :
    ⟪Ω, (W (Space.freeEvolution ε t y) * W x) Ω⟫_ℂ =
      ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ * cexp (-Space.freeTwoPointFunction ρ ε y x (-t)) := by
  have hx : Space.freeEvolution ε t (Space.freeEvolution ε (-t) x) = x := by
    rw [← Space.freeEvolution_add, add_neg_cancel, Space.freeEvolution_zero]
  have hη := Space.occupationCovariance_freeEvolution ρ ε t y (Space.freeEvolution ε (-t) x)
  have hη' := Space.occupationCovariance_freeEvolution ρ ε t (Space.freeEvolution ε (-t) x) y
  have hsymp := Space.symplecticForm_freeEvolution ε t y (Space.freeEvolution ε (-t) x)
  rw [hx] at hη hη' hsymp
  rw [h.inner_apply_mul_apply, h.inner_apply_freeEvolution, mul_comm ⟪Ω, W y Ω⟫_ℂ,
    ← ofReal_neg, Space.freeTwoPointFunction_ofReal, hη, hη', hsymp]

/-!

## B. Thermal equilibrium

-/

/-- A quasi-free state of free oscillators satisfies the KMS condition at inverse temperature `β` on
the Weyl operators if the mean occupation number `ρ_i` and the frequency `ε_i` of every oscillator
satisfy `ρ_i (e^{β ε_i} - 1) = 1`. -/
lemma IsQuasiFree.isKMSOnWeylOperators (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    {ε : Fin n → ℝ} {β : ℝ} (hρ : ∀ i, (ρ i : ℝ) * (Real.exp (β * ε i) - 1) = 1) :
    W.IsKMSOnWeylOperators Ω ε β := fun x y => by
  refine ⟨fun z => ⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ *
    cexp (-Space.freeTwoPointFunction ρ ε x y z), ?_⟩
  have hd := ((Space.differentiable_freeTwoPointFunction ρ ε x y).neg.cexp).const_mul
    (⟪Ω, W x Ω⟫_ℂ * ⟪Ω, W y Ω⟫_ℂ)
  refine ⟨hd.differentiableOn, hd.continuous.continuousOn,
    Space.isBounded_image_mul_exp_neg_freeTwoPointFunction ρ ε x y _ β,
    fun t => (h.inner_apply_mul_apply_freeEvolution ε t x y).symm, fun t => ?_⟩
  dsimp only
  rw [h.inner_apply_freeEvolution_mul_apply, Space.freeTwoPointFunction_add_I_mul x y hρ]

end WeylSystem

end QuantumMechanics
