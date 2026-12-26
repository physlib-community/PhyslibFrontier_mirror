/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.PlanckConstant
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.Basic

/-!
# KMS states

## i. Overview

A system with finitely many states is in thermal equilibrium at inverse temperature `β` when it
is in the Gibbs state. Its density matrix is `e^{-βH} / Z`, where `H` is the Hamiltonian and `Z`
is the partition function. An infinite system, such as a gas or a spin system in infinite volume,
has no Gibbs density matrix, since `e^{-βH}` is not trace class. Its thermal equilibrium states
are characterized instead by the Kubo–Martin–Schwinger (KMS) condition. This condition only uses
the time evolution `τ` of the operators and the expectation values of the state `ω`.

Take two operators `A` and `B`, and let `τ t B` be the operator `B` evolved for the real time
`t`. For a KMS state the thermal correlation `t ↦ ω(A (τ t B))` extends to a bounded continuous
function `F` on a strip of complex times. The strip holds the complex times `z` whose imaginary
part lies between `0` and `ℏβ`. The function `F` is analytic inside the strip. On the edge of
the strip at height `ℏβ`, its value `F(t + iℏβ) = ω((τ t B) A)` is the correlation of the two
operators in the opposite order. So the correlations in the two orders are the boundary values of
one analytic function. For a finite system in its Gibbs state this is the KMS identity of
Birke and Fröhlich, with `F` defined at every complex time.

We keep Planck's constant, as for the Gibbs state of a canonical ensemble, so the height of the
strip is `ℏβ`. Birke and Fröhlich, and Bratteli and Robinson, use units with `ℏ = 1`.

For negative `β` the strip lies below the real axis. Running the dynamics backwards turns a KMS
state at inverse temperature `β` into a KMS state at inverse temperature `-β`.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState` is the KMS condition for a state at inverse temperature `β`.
* `CStarDynamicalSystem.isKMSState_timeReversal_iff` says that the KMS states of the time-reversed
  system at inverse temperature `-β` are those of the original system at `β`.

## iii. Table of contents

- A. The KMS condition
- B. Time reversal

## iv. References

* Wikipedia contributors, KMS state, introduction, which credits the condition to Kubo (1957),
  Martin and Schwinger (1959) and Haag, Hugenholtz and Winnink (1967).
  <https://en.wikipedia.org/wiki/KMS_state>. [ref: wikipedia_kms_state]
* R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
  Applications to Magnetic and Conduction Problems, J. Phys. Soc. Jpn. 12 (1957), pp. 570–586,
  abstract (the quantum-mechanical correlation functions of a system and the relations between
  them). <https://doi.org/10.1143/JPSJ.12.570>. [ref: kubo_1957]
* P. C. Martin and J. Schwinger, Theory of Many-Particle Systems. I, Phys. Rev. 115 (1959),
  pp. 1342–1373, third section (time-dependent Green's functions) and fifth section (their boundary
  conditions), as numbered in the abstract. <https://doi.org/10.1103/PhysRev.115.1342>.
  [ref: martin_schwinger_1959]
* L. Birke and J. Fröhlich, KMS, etc., §2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the time evolution of a finite
  system) and [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (its KMS
  identity). [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., the KMS condition for a C⋆-dynamical system,
  [§2.2, equation (2.8)](https://arxiv.org/html/math-ph/0204023v1#S2.E8).
  [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., the analytic continuation of thermal correlations to the
  strip, [§2.5, equations (2.33)–(2.35)](https://arxiv.org/html/math-ph/0204023v1#S2.E33).
  [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Def. 5.3.1, Prop. 5.3.7](https://doi.org/10.1007/978-3-662-03444-6_3).
  [ref: bratteli_robinson_2]
* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (the Kubo–Martin–Schwinger
  boundary condition for thermal equilibrium).
  <https://projecteuclid.org/euclid.cmp/1103840050>. [ref: haag_hugenholtz_winnink_1967]
* L. Birke and J. Fröhlich, KMS, etc., Section 1 (the KMS condition as a characterisation of
  thermal equilibrium, credited to Kubo and to Martin and Schwinger).
  <https://ar5iv.labs.arxiv.org/html/math-ph/0204023#S1>. [ref: birke_frohlich_kms]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Constants Complex

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  (τ : CStarDynamicalSystem 𝒜)

/-! ## A. The KMS condition -/

/-- The state `ω` is a KMS state at inverse temperature `β` for the time evolution `τ` if the
following holds for every two operators `A` and `B`. Let `τ t B` be the operator `B` evolved for
the real time `t`. Then the thermal correlation `ω(A (τ t B))` extends to a bounded continuous
function `F` on the strip of complex times `z` whose imaginary part lies between `0` and `ℏβ`.
The function `F` is analytic inside the strip. On the edge of the strip at height `ℏβ` it gives
the correlation in the opposite order, `F(t + iℏβ) = ω((τ t B) A)`. For negative `β` the strip
lies below the real axis.

This is the form of the condition in Proposition 5.3.7 of Bratteli and Robinson, Operator Algebras
and Quantum Statistical Mechanics 2. Kubo (1957) introduced the condition, and Martin and Schwinger
(1959) used it to define thermodynamic Green's functions. Haag, Hugenholtz and Winnink (1967) used
it to define equilibrium states. -/
def IsKMSState (β : ℝ) (ω : (ofCStarAlgebra 𝒜).State) : Prop :=
  ∀ A B : 𝒜, ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (im ⁻¹' Set.uIoo 0 (ℏ * β)) ∧
    ContinuousOn F (im ⁻¹' Set.uIcc 0 (ℏ * β)) ∧
    Bornology.IsBounded (F '' (im ⁻¹' Set.uIcc 0 (ℏ * β))) ∧
    (∀ t : ℝ, F t = ω.extend (A * τ t B)) ∧
    ∀ t : ℝ, F (t + I * ℏ * β) = ω.extend (τ t B * A)

/-! ## B. Time reversal -/

open Pointwise in
/-- A KMS state at inverse temperature `β` is a KMS state of the time-reversed system at
inverse temperature `-β`. -/
lemma IsKMSState.timeReversal {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State} (h : τ.IsKMSState β ω) :
    τ.timeReversal.IsKMSState (-β) ω := by
  intro A B
  obtain ⟨F, hd, hc, hb, h₀, h₁⟩ := h A B
  have hIcc (z : ℂ) (hz : z.im ∈ Set.uIcc 0 (ℏ * -β)) : (-z).im ∈ Set.uIcc 0 (ℏ * β) := by
    rwa [neg_im, ← Set.mem_neg, Set.neg_uIcc, neg_zero, ← mul_neg]
  have hIoo (z : ℂ) (hz : z.im ∈ Set.uIoo 0 (ℏ * -β)) : (-z).im ∈ Set.uIoo 0 (ℏ * β) := by
    simp only [Set.uIoo, Set.mem_Ioo, neg_im, mul_neg] at hz ⊢
    have h₁ := min_neg_neg (0 : ℝ) (ℏ * β)
    have h₂ := max_neg_neg (0 : ℝ) (ℏ * β)
    rw [neg_zero] at h₁ h₂
    rw [h₁, h₂] at hz
    constructor <;> linarith
  refine ⟨fun z => F (-z), hd.comp (differentiableOn_neg _) hIoo, hc.comp continuousOn_neg hIcc,
    hb.subset ?_, fun t => ?_, fun t => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, hIcc z hz, rfl⟩
  · simpa using h₀ (-t)
  · rw [timeReversal_apply, ← h₁ (-t)]
    push_cast
    ring_nf

/-- The KMS states of the time-reversed system at inverse temperature `-β` are exactly the KMS
states of the original system at inverse temperature `β`. -/
lemma isKMSState_timeReversal_iff {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State} :
    τ.timeReversal.IsKMSState (-β) ω ↔ τ.IsKMSState β ω := by
  refine ⟨fun h => ?_, IsKMSState.timeReversal τ⟩
  simpa using h.timeReversal

end CStarDynamicalSystem
