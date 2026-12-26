/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.PlanckConstant
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.Hadamard
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.PeriodicStrip
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.ReversibleAction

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

The function `F` is determined by its values on the real axis. Two such functions differ by a
bounded analytic function on the strip that vanishes on the real axis, and Hadamard's three-lines
theorem shows that it vanishes on the whole strip. So any bounded continuous analytic continuation
of the thermal correlation `ω(A (τ t B))` to the strip gives the correlation in the opposite
order on the edge of the strip.

We keep Planck's constant, as for the Gibbs state of a canonical ensemble, so the height of the
strip is `ℏβ`. Birke and Fröhlich, and Bratteli and Robinson, use units with `ℏ = 1`.

For negative `β` the strip lies below the real axis. Running the dynamics backwards turns a KMS
state at inverse temperature `β` into a KMS state at inverse temperature `-β`.

Thermal equilibrium does not change in time. If `A` is the identity, then `F` takes the same
values on the two edges of the strip. A bounded analytic function on the strip with this property
is constant. So for `β ≠ 0` every KMS state is stationary.

At `β = 0`, the limit of infinite temperature, the strip shrinks to the real axis. The condition
then only says that the order of two operators does not matter, `ω(A B) = ω(B A)`, so the state is
tracial. It no longer refers to the time evolution, and it does not make the state stationary.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState` is the KMS condition for a state at inverse temperature `β`.
* `CStarDynamicalSystem.IsKMSState.apply_add_eq_extend_evolution_mul` says that every bounded
  continuous analytic continuation of a thermal correlation to the strip satisfies the KMS
  boundary condition.
* `CStarDynamicalSystem.isKMSState_timeReversal_iff` says that the KMS states of the time-reversed
  system at inverse temperature `-β` are those of the original system at `β`.
* `CStarDynamicalSystem.IsKMSState.isInvariant` says that a KMS state at `β ≠ 0` is stationary.
* `CStarDynamicalSystem.isKMSState_zero_iff` says that the KMS states at `β = 0` are the tracial
  states.

## iii. Table of contents

- A. The KMS condition
- B. Time reversal
- C. Stationarity
- D. Infinite temperature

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
* L. Birke and J. Fröhlich, KMS, etc., stationarity of KMS states,
  [§2.2, equation (2.9)](https://arxiv.org/html/math-ph/0204023v1#S2.E9).
  [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., the analytic continuation of thermal correlations to the
  strip, [§2.5, equations (2.33)–(2.35)](https://arxiv.org/html/math-ph/0204023v1#S2.E33).
  [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Def. 5.3.1, Prop. 5.3.3, Prop. 5.3.7](https://doi.org/10.1007/978-3-662-03444-6_3).
  [ref: bratteli_robinson_2]
* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (the Kubo–Martin–Schwinger
  boundary condition for thermal equilibrium).
  <https://projecteuclid.org/euclid.cmp/1103840050>. [ref: haag_hugenholtz_winnink_1967]
* L. Birke and J. Fröhlich, KMS, etc., Section 1 (the KMS condition as a characterisation of
  thermal equilibrium, credited to Kubo and to Martin and Schwinger).
  <https://ar5iv.labs.arxiv.org/html/math-ph/0204023#S1>. [ref: birke_frohlich_kms]
* Wikipedia contributors, Hadamard three-lines theorem, statement (used for the uniqueness of the
  analytic continuation). <https://en.wikipedia.org/wiki/Hadamard_three-lines_theorem>.
  [ref: wikipedia_hadamard_three_lines]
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

variable {τ} in
/-- In a KMS state the analytic continuation of a thermal correlation to the strip is unique. So
any bounded continuous continuation `G` of `ω(A (τ t B))`, analytic inside the strip, gives the
correlation in the opposite order on the edge of the strip at height `ℏβ`. -/
lemma IsKMSState.apply_add_eq_extend_evolution_mul {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}
    (h : τ.IsKMSState β ω) {A B : 𝒜} {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (im ⁻¹' Set.uIoo 0 (ℏ * β)))
    (hc : ContinuousOn G (im ⁻¹' Set.uIcc 0 (ℏ * β)))
    (hb : Bornology.IsBounded (G '' (im ⁻¹' Set.uIcc 0 (ℏ * β))))
    (hG : ∀ t : ℝ, G t = ω.extend (A * τ t B)) (t : ℝ) :
    G (t + I * ℏ * β) = ω.extend (τ t B * A) := by
  obtain ⟨F, hFd, hFc, hFb, hF₀, hF₁⟩ := h A B
  rw [← hF₁, eqOn_of_isBounded_strip hd hc hb hFd hFc hFb (fun s => (hG s).trans (hF₀ s).symm)]
  simp [mul_assoc, Set.right_mem_uIcc]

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

/-! ## C. Stationarity -/

variable {τ} {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}

/-- In a KMS state at a nonzero inverse temperature, the expectation value of every operator is
constant in time. -/
lemma IsKMSState.extend_evolution (h : τ.IsKMSState β ω) (hβ : β ≠ 0) (t : ℝ) (A : 𝒜) :
    ω.extend (τ t A) = ω.extend A := by
  wlog hpos : 0 < β generalizing τ β t
  · simpa using this h.timeReversal (neg_ne_zero.mpr hβ) (-t)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hβ))
  obtain ⟨F, hd, hc, hb, h₀, h₁⟩ := h 1 A
  have hℏβ : 0 < ℏ * β := mul_pos ℏ_pos hpos
  rw [Set.uIoo_of_lt hℏβ] at hd
  rw [Set.uIcc_of_le hℏβ.le] at hc hb
  have hF := apply_ofReal_eq_of_isBounded_strip hℏβ hd hc hb (fun s => by
    rw [h₀, one_mul, ← mul_one (τ s A), ← h₁]
    push_cast
    ring_nf) t 0
  rw [h₀, h₀] at hF
  simpa using hF

/-- A KMS state at a nonzero inverse temperature is stationary. -/
lemma IsKMSState.isInvariant (h : τ.IsKMSState β ω) (hβ : β ≠ 0) :
    ω.IsInvariant τ.reversibleAction :=
  τ.isInvariant_reversibleAction_iff.mpr (h.extend_evolution hβ)

/-! ## D. Infinite temperature -/

variable (τ) in
open scoped ComplexOrder in
/-- The KMS states at inverse temperature zero, the limit of infinite temperature, are exactly the
tracial states, whatever the time evolution. -/
lemma isKMSState_zero_iff : τ.IsKMSState 0 ω ↔ ω.IsTracial := by
  rw [State.isTracial_iff_extend_map_mul_comm]
  refine ⟨fun h A B => ?_, fun h A B => ?_⟩
  · obtain ⟨F, -, -, -, h₀, h₁⟩ := h A B
    simpa using (h₀ 0).symm.trans ((congrArg F (by simp)).trans (h₁ 0))
  · obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le ω.extend
    refine ⟨fun z => ω.extend (A * τ z.re B), by simp [differentiableOn_empty],
      Continuous.continuousOn ?_, isBounded_iff_forall_norm_le.mpr ⟨C * (‖A‖ * ‖B‖), ?_⟩,
      fun t => by simp, fun t => by simp [h A]⟩
    · exact (map_continuous ω.extend).comp
        (continuous_const.mul ((τ.continuous_apply B).comp continuous_re))
    · rintro _ ⟨z, -, rfl⟩
      refine (hC _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq ?_) C.2)
      rw [StarAlgEquiv.norm_map]

end CStarDynamicalSystem
