/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.ArakiWoods
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.IsKMSOnWeylOperators
public import PhyslibFrontier.SpaceAndTime.Space.ThermalCovariance
/-!

# Free thermal states in the Araki–Woods representation

## i. Overview

For oscillators with positive frequencies `ε` we realise thermal equilibrium at inverse
temperature `β > 0` on the Hilbert space of twice as many oscillators. The vector is the same
vacuum at every temperature. It is the left Weyl operators that depend on the temperature,
through the Bose–Einstein occupations.

We express the cold limit in terms of correlations, not convergence of vectors. This lets us
compare the thermal state directly with a vacuum even in a different representation.

## ii. Key results

- `WeylSystem.IsQuasiFree.isKMSOnWeylOperators_thermalCovariance` : the thermal covariance
  gives the KMS condition on Weyl operators.
- `WeylSystem.exists_isQuasiFree_isKMSOnWeylOperators_leftArakiWoods` : simultaneous realisation
  of all positive temperatures in the doubled Schrödinger representation.
- `WeylSystem.IsQuasiFree.thermalCovariance_of_isKMSOnWeylOperators` : equilibrium fixes the
  covariance among states with occupation covariance.
- `WeylSystem.IsQuasiFree.tendsto_inner_prod_thermalCovariance_atTop` : convergence of arbitrary
  finite Weyl correlations to vacuum correlations.

## iii. Table of contents

- A. Thermal equilibrium in the doubled system
- B. Thermal covariance from equilibrium
- C. Zero-temperature limit

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (4) and (12),
  https://arxiv.org/pdf/math-ph/0511030#page=42 and
  https://arxiv.org/pdf/math-ph/0511030#page=43. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.WeylSystem

open Complex Filter
open scoped InnerProductSpace Topology NNReal

variable {n : ℕ} {ε : Fin n → ℝ} {β : ℝ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Thermal equilibrium in the doubled system

-/

/-- A quasi-free state with thermal covariance satisfies the KMS condition on Weyl operators
for the free evolution. -/
lemma IsQuasiFree.isKMSOnWeylOperators_thermalCovariance
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} {Ω : H}
    (h : W.IsQuasiFree (Space.thermalCovariance ε β) Ω) (hε : ∀ i, 0 < ε i) (hβ : 0 < β) :
    W.IsKMSOnWeylOperators Ω ε β := by
  rw [Space.thermalCovariance_eq_occupationCovariance] at h
  exact h.isKMSOnWeylOperators fun i =>
    (boseEinsteinOccupation_eq_iff (mul_pos hβ (hε i)) _).mp rfl

/-- For positive frequencies and positive inverse temperature, the doubled vacuum defines a
thermal quasi-free state for the left Araki–Woods operators with Bose–Einstein occupations.
Modes with nonpositive dimensionless energy have vacuum fluctuations by convention. -/
lemma IsQuasiFree.leftArakiWoods_boseEinsteinOccupation
    {W : WeylSystem (Space.symplecticForm (n + n)) (H →L[ℂ] H)} {Ω : H}
    (h : W.IsQuasiFree (Space.vacuumCovariance (n + n)) Ω) (ε : Fin n → ℝ) (β : ℝ) :
    (W.leftArakiWoods fun i => boseEinsteinOccupation (β * ε i)).IsQuasiFree
      (Space.thermalCovariance ε β) Ω :=
  h.leftArakiWoods _

/-- A single wavefunction on the doubled configuration space realises the free quasi-free KMS
states on Weyl operators at all positive temperatures. -/
lemma exists_isQuasiFree_isKMSOnWeylOperators_leftArakiWoods (hε : ∀ i, 0 < ε i) :
    ∃ Ω, ∀ β : ℝ, 0 < β →
      let W := (schrodingerRepresentation (n + n)).leftArakiWoods fun i =>
        boseEinsteinOccupation (β * ε i)
      W.IsQuasiFree (Space.thermalCovariance ε β) Ω ∧ W.IsKMSOnWeylOperators Ω ε β := by
  have := (schrodingerRepresentation_isIrreducible (n + n)).nontrivial
  obtain ⟨Ω, h⟩ := exists_isQuasiFree_vacuumCovariance
    (schrodingerRepresentation_isRegular (n + n))
  refine ⟨Ω, fun β hβ => ?_⟩
  have ht := h.leftArakiWoods_boseEinsteinOccupation ε β
  exact ⟨ht, ht.isKMSOnWeylOperators_thermalCovariance hε hβ⟩

/-!

## B. Thermal covariance from equilibrium

-/

variable {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} {Ω : H}
  {ρ : Fin n → ℝ≥0}

/-- A quasi-free equilibrium state with occupation covariance has thermal covariance. -/
lemma IsQuasiFree.thermalCovariance_of_isKMSOnWeylOperators
    (h : W.IsQuasiFree (Space.occupationCovariance ρ) Ω)
    (hk : W.IsKMSOnWeylOperators Ω ε β) : W.IsQuasiFree (Space.thermalCovariance ε β) Ω := by
  rw [(h.isKMSOnWeylOperators_iff_boseEinsteinOccupation.mp hk).2] at h
  exact h

/-!

## C. Zero-temperature limit

-/

variable? {K : Type*} [QuantumHilbertSpace K] =>
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {U : ℝ → WeylSystem (Space.symplecticForm n) (K →L[ℂ] K)} {Ψ : ℝ → K}

/-- The thermal expectation of each Weyl operator tends to its vacuum expectation as the
temperature tends to zero. -/
lemma IsQuasiFree.tendsto_inner_thermalCovariance_atTop
    (h : W.IsQuasiFree (Space.vacuumCovariance n) Ω) (hε : ∀ i, 0 < ε i)
    (ht : ∀ β : ℝ, 0 < β → (U β).IsQuasiFree (Space.thermalCovariance ε β) (Ψ β))
    (x : Space n × Space n) :
    Tendsto (fun β => ⟪Ψ β, U β x (Ψ β)⟫_ℂ) atTop (𝓝 ⟪Ω, W x Ω⟫_ℂ) := by
  rw [h]
  have hc := continuous_ofReal.continuousAt.tendsto.comp
    (Space.tendsto_thermalCovariance_atTop hε x x)
  refine (hc.neg.div_const 4).cexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ using (ht β hβ x).symm

/-- Thermal correlations of any finite ordered product of Weyl operators converge to the
vacuum correlations as the temperature tends to zero. -/
lemma IsQuasiFree.tendsto_inner_prod_thermalCovariance_atTop
    (h : W.IsQuasiFree (Space.vacuumCovariance n) Ω) (hε : ∀ i, 0 < ε i)
    (ht : ∀ β : ℝ, 0 < β → (U β).IsQuasiFree (Space.thermalCovariance ε β) (Ψ β))
    {m : ℕ} (x : Fin m → Space n × Space n) :
    Tendsto (fun β => ⟪Ψ β, (List.ofFn fun i => U β (x i)).prod (Ψ β)⟫_ℂ) atTop
      (𝓝 ⟪Ω, (List.ofFn fun i => W (x i)).prod Ω⟫_ℂ) := by
  simp only [prod_ofFn_apply, smul_apply, inner_smul_right]
  exact (h.tendsto_inner_thermalCovariance_atTop hε ht _).const_mul _

end QuantumMechanics.WeylSystem
