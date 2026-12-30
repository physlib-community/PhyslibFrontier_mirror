/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.NormalVacuumCovariance
public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.SchrodingerRepresentation
/-!

# The time evolution of the quantum harmonic oscillator

## i. Overview

The classical motion of a harmonic oscillator is the limit of its quantum motion. Take the quantum
oscillator with the mass and springs of a classical
`ClassicalMechanics.AnisotropicHarmonicOscillator`, called `S` below. It is described in the
Schrödinger representation with Planck's constant `ℏ`. For `ℏ ≠ 0` its ground state is a Gaussian
whose width along each axis is set by the mass and the frequency of that axis. In the normal
coordinates it looks like the ground state of oscillators of unit mass and frequency. So the ground
state is quasi-free with covariance `|ℏ| • S.normalVacuumCovariance`. Such a state exists, by
`WeylSystem.HbarFamily.exists_isQuasiFree_schrodingerRepresentation_compl₁₂` for the change to
normal coordinates.

The classical flow `S.phaseSpaceFlow t` for a time `t` preserves this covariance. So there is a
unitary operator that fixes the ground state and turns the Weyl operator of each phase-space vector
`x` into that of `S.phaseSpaceFlow t x`.
For `ℏ ≠ 0` the representation is irreducible, so the Weyl operators applied to the ground state
span a dense subspace. Hence there is only one such operator. This is `quantumEvolution`, the time
evolution in the Schrödinger picture, with the energy of the ground state set to zero. That it is
the exponential of the quantum Hamiltonian is not proved here. It maps coherent states to coherent
states on the classical trajectory (Landsman, Section 5.2).

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.quantumEvolution` : the unitary time evolution
  of the harmonic oscillator with a given ground state.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.quantumEvolution_apply_self` : it fixes the
  ground state.
- `ClassicalMechanics.AnisotropicHarmonicOscillator`
  `.quantumEvolution_apply_schrodingerRepresentation` : it carries out the classical flow on the
  Weyl operators.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.eq_quantumEvolution` : it is the only unitary
  operator that does both.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.quantumEvolution_apply_displacedState` :
  coherent states evolve into coherent states along the classical trajectory.
- `ClassicalMechanics.AnisotropicHarmonicOscillator`
  `.tendsto_inner_quantumEvolution_apply_displacedState` : the classical limit of the evolved
  coherent states.

## iii. Table of contents

- A. The unitary time evolution
- B. The strongly continuous unitary group
- C. Coherent states along the classical trajectory

## iv. References

* N. P. Landsman, Between classical and quantum, Section 5.2, equation (5.20) and the text after it
  (the classical limit of expectation values in coherent states with time evolution, first
  established by Hepp), https://ar5iv.labs.arxiv.org/html/quant-ph/0506082#S5.E20.
  [ref: landsman_2005]
* K. Hepp, The classical limit for quantum mechanical correlation functions, Commun. Math. Phys. 35
  (1974), 265–277, abstract on p. 265 (the classical limit of products of Weyl operators in coherent
  states). Hepp treats general time evolutions; only the harmonic oscillator is treated here.
  https://link.springer.com/content/pdf/10.1007/BF01646348.pdf#page=1.
  https://link.springer.com/article/10.1007/BF01646348#Abs1.
  [ref: hepp_1974]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

open Complex Filter Topology QuantumMechanics WeylSystem
open scoped InnerProductSpace

variable {d : ℕ} (S : AnisotropicHarmonicOscillator (Fin d))

/-!

## A. The unitary time evolution

-/

open Classical in
/-- The time evolution of the quantum oscillator with ground state `Ω`, after the time `t`, in the
Schrödinger representation with Planck's constant `ℏ`. It is the unitary operator that fixes `Ω` and
carries out the classical flow on the Weyl operators. It exists when `ℏ ≠ 0` and `Ω` is the ground
state. When there is no such operator, this is the identity. -/
noncomputable def quantumEvolution (ℏ : ℝ) (t : Time) (Ω : SpaceDHilbertSpace d) :
    SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d :=
  if h : ∃ U : SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d, U Ω = Ω ∧ ∀ x ψ,
      U (HbarFamily.schrodingerRepresentation d ℏ x ψ) =
        HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow t x) (U ψ)
  then h.choose else LinearIsometryEquiv.refl ℂ _

variable {ℏ : ℝ} {Ω : SpaceDHilbertSpace d}

/-- For Planck's constant `ℏ ≠ 0` and the ground state `Ω`, the time evolution fixes `Ω` and turns
the Weyl operator of each phase-space vector `x` into that of its image under the classical flow. -/
private lemma quantumEvolution_spec (hℏ : ℏ ≠ 0) (t : Time)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω) :
    S.quantumEvolution ℏ t Ω Ω = Ω ∧ ∀ x ψ,
      S.quantumEvolution ℏ t Ω (HbarFamily.schrodingerRepresentation d ℏ x ψ) =
        HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow t x)
          (S.quantumEvolution ℏ t Ω ψ) := by
  have h : ∃ U : SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d, U Ω = Ω ∧ ∀ x ψ,
      U (HbarFamily.schrodingerRepresentation d ℏ x ψ) =
        HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow t x) (U ψ) :=
    hΩ.exists_linearIsometryEquiv_apply_comp_of_isIrreducible
      (HbarFamily.schrodingerRepresentation_isIrreducible d hℏ) (S.phaseSpaceFlow t)
      (fun x y => by simp only [LinearMap.smul_apply, S.symplecticForm_phaseSpaceFlow]) hΩ
      (fun y => by simp only [LinearMap.smul_apply, S.normalVacuumCovariance_phaseSpaceFlow])
  rw [quantumEvolution, dite_eq_left h]
  exact h.choose_spec

/-- For Planck's constant `ℏ ≠ 0`, the time evolution fixes the ground state `Ω`. -/
lemma quantumEvolution_apply_self (hℏ : ℏ ≠ 0) (t : Time)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω) :
    S.quantumEvolution ℏ t Ω Ω = Ω :=
  (S.quantumEvolution_spec hℏ t hΩ).1

/-- For Planck's constant `ℏ ≠ 0` and the ground state `Ω`, the time evolution turns the Weyl
operator of the phase-space vector `x` into that of `S.phaseSpaceFlow t x`. This is the image of `x`
under the classical flow of the oscillator for the elapsed time `t`. -/
lemma quantumEvolution_apply_schrodingerRepresentation (hℏ : ℏ ≠ 0) (t : Time)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω)
    (x : Space d × Space d) (ψ : SpaceDHilbertSpace d) :
    S.quantumEvolution ℏ t Ω (HbarFamily.schrodingerRepresentation d ℏ x ψ) =
      HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow t x)
        (S.quantumEvolution ℏ t Ω ψ) :=
  (S.quantumEvolution_spec hℏ t hΩ).2 x ψ

/-- For Planck's constant `ℏ ≠ 0`, a unitary operator that fixes the ground state `Ω` and carries
out the classical flow for the time `t` is the time evolution. -/
lemma eq_quantumEvolution (hℏ : ℏ ≠ 0) (t : Time)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω)
    {U : SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d} (hUΩ : U Ω = Ω)
    (hU : ∀ x ψ, U (HbarFamily.schrodingerRepresentation d ℏ x ψ) =
      HbarFamily.schrodingerRepresentation d ℏ (S.phaseSpaceFlow t x) (U ψ)) :
    U = S.quantumEvolution ℏ t Ω := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  have hdense := (HbarFamily.schrodingerRepresentation_isIrreducible d
    hℏ).denseRange_linearCombination hΩ.ne_zero
  refine congrFun (hdense.equalizer U.continuous (S.quantumEvolution ℏ t Ω).continuous
    (funext fun c => ?_)) ψ
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp_all
  | single x a =>
    simp only [Function.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [hU, hUΩ, S.quantumEvolution_apply_schrodingerRepresentation hℏ t hΩ,
      S.quantumEvolution_apply_self hℏ t hΩ]

/-!

## B. The strongly continuous unitary group

-/

section Evolution

open Time

variable (hℏ : ℏ ≠ 0) (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
  (|ℏ| • S.normalVacuumCovariance) Ω)

include hℏ hΩ

/-- Evolution for zero elapsed time leaves every oscillator state unchanged. -/
lemma quantumEvolution_zero :
    S.quantumEvolution ℏ 0 Ω = LinearIsometryEquiv.refl ℂ _ := by
  symm
  apply S.eq_quantumEvolution hℏ 0 hΩ rfl
  intro x ψ
  rw [S.phaseSpaceFlow_zero]
  rfl

/-- Successive quantum evolutions of the oscillator compose by addition of elapsed times. -/
lemma quantumEvolution_add (s t : Time) :
    S.quantumEvolution ℏ (s + t) Ω =
      (S.quantumEvolution ℏ t Ω).trans (S.quantumEvolution ℏ s Ω) := by
  symm
  apply S.eq_quantumEvolution hℏ _ hΩ
  · simp only [LinearIsometryEquiv.trans_apply, S.quantumEvolution_apply_self hℏ _ hΩ]
  · intro x ψ
    simp only [LinearIsometryEquiv.trans_apply, S.phaseSpaceFlow_add,
      S.quantumEvolution_apply_schrodingerRepresentation hℏ _ hΩ]

/-- Reversing the elapsed time inverts the oscillator's quantum evolution. -/
lemma quantumEvolution_neg (t : Time) :
    S.quantumEvolution ℏ (-t) Ω = (S.quantumEvolution ℏ t Ω).symm := by
  ext1 ψ
  apply (S.quantumEvolution ℏ t Ω).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← S.quantumEvolution_add hℏ hΩ, add_neg_cancel, S.quantumEvolution_zero hℏ hΩ]
  rfl

/-- The oscillator's quantum evolution is strongly continuous in time. -/
lemma continuous_quantumEvolution_apply (ψ : SpaceDHilbertSpace d) :
    Continuous fun t => S.quantumEvolution ℏ t Ω ψ := by
  have hd := (HbarFamily.schrodingerRepresentation_isIrreducible d hℏ).denseRange_linearCombination
    hΩ.ne_zero
  have hc : IsClosed {φ : SpaceDHilbertSpace d |
      Continuous fun t => S.quantumEvolution ℏ t Ω φ} := by
    refine isClosed_of_closure_subset fun φ hφ =>
      continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨χ, hχ, hdist⟩ := Metric.mem_closure_iff.1 hφ ε hε
    refine ⟨fun t => S.quantumEvolution ℏ t Ω χ, hχ, fun t => hεu ?_⟩
    rwa [(S.quantumEvolution ℏ t Ω).isometry.dist_eq]
  refine hd.induction_on (p := fun φ => Continuous fun t => S.quantumEvolution ℏ t Ω φ)
    ψ hc fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    S.quantumEvolution_apply_schrodingerRepresentation hℏ _ hΩ,
    S.quantumEvolution_apply_self hℏ _ hΩ]
  refine continuous_finsetSum _ fun x _ => Continuous.const_smul ?_ (c x)
  exact ((HbarFamily.schrodingerRepresentation_isRegular d ℏ).continuous_apply
    ((Space.symplecticForm_isAlt d).smul ℏ) Ω).comp (S.continuous_phaseSpaceFlow x)

end Evolution

/-!

## C. Coherent states along the classical trajectory

-/

/-- For Planck's constant `ℏ ≠ 0` and the ground state `Ω`, the time evolution maps the coherent
state at the phase-space point `ξ` to the coherent state at `S.phaseSpaceFlow t ξ`. This is the
point that the classical flow of the oscillator reaches from `ξ` after the time `t`. So coherent
states follow the classical trajectory. -/
lemma quantumEvolution_apply_displacedState (hℏ : ℏ ≠ 0) (t : Time)
    (hΩ : (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) Ω)
    (ξ : Space d × Space d) :
    S.quantumEvolution ℏ t Ω ((HbarFamily.schrodingerRepresentation d).displacedState ℏ ξ Ω) =
      (HbarFamily.schrodingerRepresentation d).displacedState ℏ (S.phaseSpaceFlow t ξ) Ω := by
  rw [(HbarFamily.schrodingerRepresentation d).map_displacedState
    (S := (S.phaseSpaceFlow t).toLinearMap)
    (S.quantumEvolution_apply_schrodingerRepresentation hℏ t hΩ),
    S.quantumEvolution_apply_self hℏ t hΩ, LinearEquiv.coe_toLinearMap]

/-- Start from the coherent state at the position `q` and the momentum `p`. As Planck's constant
`ℏ → 0`, the expectation value at the time `t` of the Weyl operator of the phase-space vector `x`
tends to the classical plane wave of `x`. The plane wave is evaluated at the momentum and position
of the classical oscillator at that time. This limit for coherent states is due to Hepp (1974). -/
lemma tendsto_inner_quantumEvolution_apply_displacedState (t : Time)
    {Ω : ℝ → SpaceDHilbertSpace d}
    (hΩ : ∀ ℏ : ℝ, ℏ ≠ 0 → (HbarFamily.schrodingerRepresentation d ℏ).IsQuasiFree
      (|ℏ| • S.normalVacuumCovariance) (Ω ℏ))
    (x : Space d × Space d) (p q : Space d) :
    Tendsto (fun ℏ : ℝ => ⟪S.quantumEvolution ℏ t (Ω ℏ)
          ((HbarFamily.schrodingerRepresentation d).displacedState ℏ (p, -q) (Ω ℏ)),
        HbarFamily.schrodingerRepresentation d ℏ x (S.quantumEvolution ℏ t (Ω ℏ)
          ((HbarFamily.schrodingerRepresentation d).displacedState ℏ (p, -q) (Ω ℏ)))⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (cexp (I * linearObservable x (S.phaseSpaceFlow t (p, -q)).1
        (-(S.phaseSpaceFlow t (p, -q)).2)))) := by
  have h : linearObservable x (S.phaseSpaceFlow t (p, -q)).1 (-(S.phaseSpaceFlow t (p, -q)).2) =
      Space.symplecticForm d (S.phaseSpaceFlow t (p, -q)) x := by
    simp [linearObservable_apply, real_inner_comm, add_comm, sub_eq_add_neg]
  rw [h]
  exact (HbarFamily.schrodingerRepresentation d).tendsto_inner_map_displacedState
    (Space.symplecticForm_isAlt d) hΩ (S := (S.phaseSpaceFlow t).toLinearMap)
    (U := fun ℏ => S.quantumEvolution ℏ t (Ω ℏ))
    (fun ℏ hℏ => S.quantumEvolution_apply_self hℏ t (hΩ ℏ hℏ))
    (fun ℏ hℏ => S.quantumEvolution_apply_schrodingerRepresentation hℏ t (hΩ ℏ hℏ))
    (p, -q) x

end ClassicalMechanics.AnisotropicHarmonicOscillator
