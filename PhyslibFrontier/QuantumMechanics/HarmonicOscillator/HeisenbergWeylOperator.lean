/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.HarmonicOscillator.QuantumEvolution
/-!

# Multi-time correlations of the quantum harmonic oscillator

## i. Overview

In the Heisenberg picture the state stays fixed and each observable evolves for its own
elapsed time. For the anisotropic oscillator the Weyl operator remains a Weyl operator.
Its label follows the inverse classical flow, so the value of its classical plane wave
at the initial point equals that of the original plane wave along the forward trajectory.

In a coherent state, correlations of any finite number of these operators approach products
of the classical values as Planck's constant tends to zero. The times need not be sorted.
The order of the factors still matters at first order in Planck's constant, as measured by
the Poisson bracket of two plane waves at different times.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.heisenbergWeylOperator` : the Weyl
  observable at a given time.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.tendsto_inner_prod_heisenbergWeylOperator` :
  the classical limit of multi-time correlations.
- `ClassicalMechanics.AnisotropicHarmonicOscillator`
  `.tendsto_inner_heisenbergWeylOperator_scaledCommutator` :
  the classical limit of the scaled two-time commutator.

## iii. Table of contents

- A. Time evolution of Weyl observables
- B. Classical limits in coherent states

## iv. References

* K. Hepp, The classical limit for quantum mechanical correlation functions, abstract, p. 265
  (classical limit of Weyl correlations).
  https://link.springer.com/content/pdf/10.1007/BF01646348.pdf#page=1.
  https://link.springer.com/article/10.1007/BF01646348#Abs1. [ref: hepp_1974]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open Complex Filter Topology QuantumMechanics WeylSystem Time
open scoped InnerProductSpace

variable {d : ℕ} (S : AnisotropicHarmonicOscillator (Fin d))

/-!

## A. Time evolution of Weyl observables

-/

/-- The Weyl observable with label `x` after elapsed time `t` in the Heisenberg picture,
using the oscillator evolution with ground state `Ω` and Planck's constant `ℏ`. -/
noncomputable def heisenbergWeylOperator (ℏ : ℝ) (t : Time) (Ω : SpaceDHilbertSpace d)
    (x : Space d × Space d) : SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  let U := S.quantumEvolution ℏ t Ω
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((HbarFamily.schrodingerRepresentation d ℏ x).comp
      U.toContinuousLinearEquiv.toContinuousLinearMap)

variable {ℏ : ℝ} {Ω : SpaceDHilbertSpace d}

lemma heisenbergWeylOperator_apply (t : Time) (x : Space d × Space d) (ψ : SpaceDHilbertSpace d) :
    S.heisenbergWeylOperator ℏ t Ω x ψ = (S.quantumEvolution ℏ t Ω).symm
      (HbarFamily.schrodingerRepresentation d ℏ x (S.quantumEvolution ℏ t Ω ψ)) := rfl

/-- The label of a Heisenberg Weyl observable follows the backward oscillator flow. -/
lemma heisenbergWeylOperator_eq (hℏ : ℏ ≠ 0)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω) (t : Time) (x : Space d × Space d) :
    S.heisenbergWeylOperator ℏ t Ω x =
      HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow (-t) x) := by
  ext1 ψ
  rw [S.heisenbergWeylOperator_apply, ← S.quantumEvolution_neg hℏ hΩ,
    S.quantumEvolution_apply_schrodingerRepresentation hℏ _ hΩ,
    S.quantumEvolution_neg hℏ hΩ, LinearIsometryEquiv.symm_apply_apply]

/-- The Heisenberg Weyl observables of the oscillator vary strongly continuously in time. -/
lemma continuous_heisenbergWeylOperator_apply (hℏ : ℏ ≠ 0)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω) (x : Space d × Space d) (ψ : SpaceDHilbertSpace d) :
    Continuous fun t => S.heisenbergWeylOperator ℏ t Ω x ψ := by
  simp only [S.heisenbergWeylOperator_eq hℏ hΩ]
  exact ((HbarFamily.schrodingerRepresentation_isRegular d ℏ).continuous_apply
    ((Space.symplecticForm_isAlt d).smul ℏ) ψ).comp
      ((S.continuous_phaseSpaceFlow x).comp continuous_neg)

/-!

## B. Classical limits in coherent states

-/

variable {Ψ : ℝ → SpaceDHilbertSpace d}
  (hΨ : ∀ ℏ : ℝ, ℏ ≠ 0 → (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
    (|ℏ| • S.normalVacuumCovariance) (Ψ ℏ))

include hΨ

/-- In the classical limit the coherent-state correlation of Weyl observables at arbitrary
times factorizes into classical plane waves along the oscillator trajectory. -/
lemma tendsto_inner_prod_heisenbergWeylOperator (ξ : Space d × Space d) {n : ℕ}
    (t : Fin n → Time) (x : Fin n → Space d × Space d) :
    Tendsto (fun ℏ : ℝ => ⟪(HbarFamily.schrodingerRepresentation d).displacedState ℏ ξ (Ψ ℏ),
      (List.ofFn fun i => S.heisenbergWeylOperator ℏ (t i) (Ψ ℏ) (x i)).prod
        ((HbarFamily.schrodingerRepresentation d).displacedState ℏ ξ (Ψ ℏ))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (∏ i, cexp (I * Space.symplecticForm d (S.phaseSpaceFlow (t i) ξ) (x i)))) := by
  simp only [← S.symplecticForm_phaseSpaceFlow_right]
  let W := HbarFamily.schrodingerRepresentation d
  refine (W.tendsto_inner_displacedState_prod_ofFn_apply_displacedState
    (Space.symplecticForm_isAlt d) hΨ ξ (fun i => S.phaseSpaceFlow (-(t i)) (x i))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
  simp only [W, S.heisenbergWeylOperator_eq hℏ (hΨ ℏ hℏ)]

/-- As Planck's constant tends to zero, the coherent-state mean of the scaled two-time Weyl
commutator approaches the Poisson bracket of the plane waves evolved under the classical
harmonic oscillator flow, evaluated at the initial momentum and position. -/
lemma tendsto_inner_heisenbergWeylOperator_scaledCommutator (s t : Time)
    (x y : Space d × Space d) (p q : Space d) :
    Tendsto (fun ℏ : ℝ =>
      let A := S.heisenbergWeylOperator ℏ s (Ψ ℏ) x
      let B := S.heisenbergWeylOperator ℏ t (Ψ ℏ) y
      let χ := (HbarFamily.schrodingerRepresentation d).displacedState ℏ (p, -q) (Ψ ℏ)
      ⟪χ, ((I * ℏ)⁻¹ • (A * B - B * A)) χ⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (complexPoissonBracket
        (fun r u => cexp (I * Space.symplecticForm d (S.phaseSpaceFlow s (r, -u)) x))
        (fun r u => cexp (I * Space.symplecticForm d (S.phaseSpaceFlow t (r, -u)) y)) p q)) := by
  have he (a : Time) (z : Space d × Space d) (r u : Space d) :
      Space.symplecticForm d (S.phaseSpaceFlow a (r, -u)) z =
        linearObservable (S.phaseSpaceFlow (-a) z) r u := by
    rw [← S.symplecticForm_phaseSpaceFlow_right]
    simp [linearObservable_apply, real_inner_comm, add_comm, sub_eq_add_neg]
  simp only [he]
  let W := HbarFamily.schrodingerRepresentation d
  refine (W.tendsto_inner_displacedState_scaledCommutator_linearObservable
    hΨ (S.phaseSpaceFlow (-s) x) (S.phaseSpaceFlow (-t) y) p q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
  simp only [W, S.heisenbergWeylOperator_eq hℏ (hΨ ℏ hℏ), HbarFamily.scaledCommutator]

end ClassicalMechanics.AnisotropicHarmonicOscillator
