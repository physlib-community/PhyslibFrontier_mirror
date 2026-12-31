/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Add
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.PlanckConstant
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.Hadamard
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.PeriodicStrip
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.ReversibleAction
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.EntireAnalytic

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

The KMS condition is linear in the state. So a mixture of two KMS states at the same inverse
temperature is again a KMS state, and the KMS states at `β` form a convex set.

A symmetry of the dynamics is a ⋆-automorphism of the operators that commutes with the time
evolution. It maps thermal correlations to thermal correlations, so it maps KMS states to KMS
states at the same inverse temperature. More generally, a ⋆-homomorphism that is compatible with
the time evolutions of two systems carries KMS states of the second system back to KMS states of
the first.

An operator is entire analytic if its evolution in real time extends to an analytic function of
complex time. For such an operator `B` the analytic continuation of `ω(A (τ t B))` is explicit,
and the KMS condition becomes an identity. Moving `B` from the left to the right of `A` evolves `B`
for the imaginary time `iℏβ`. It suffices to test this identity on a dense set of entire analytic
operators preserved by real time evolution. Gaussian averages at nonzero scales form such a set.
Norm approximation gives uniform approximation of
correlations on both edges because real time evolution preserves operator norms. The maximum
principle then gives uniform approximation throughout the strip.

Weak-star convergence means convergence of the expectation of each fixed operator. Even if
the inverse temperature varies, the identity for entire analytic operators passes to the
limit because their complex time evolution is norm continuous. Thus equilibrium is stable
under weak-star limits at any finite limiting inverse temperature, including zero.

The Gelfand–Naimark–Segal (GNS) construction realizes a state as a vector state.
An operator may annihilate the state vector without vanishing on the whole Hilbert space.
For equilibrium states at finite inverse temperature this distinction disappears for
operators in the represented C⋆-algebra. This includes inverse temperature zero.

## ii. Key results

* `CStarDynamicalSystem.isCompact_isKMSState` gives weak-star compactness at fixed inverse
  temperature.
* `CStarDynamicalSystem.continuousOn_extend_of_unique_isKMSState` gives continuity of
  expectations on any set of inverse temperatures where equilibrium exists uniquely.

* `CStarDynamicalSystem.IsKMSState` is the KMS condition for a state at inverse temperature `β`.
* `CStarDynamicalSystem.IsKMSState.apply_add_eq_extend_evolution_mul` says that every bounded
  continuous analytic continuation of a thermal correlation to the strip satisfies the KMS
  boundary condition.
* `CStarDynamicalSystem.isKMSState_timeReversal_iff` says that the KMS states of the time-reversed
  system at inverse temperature `-β` are those of the original system at `β`.
* `CStarDynamicalSystem.IsKMSState.isInvariant` says that a KMS state at `β ≠ 0` is stationary.
* `CStarDynamicalSystem.isKMSState_zero_iff` says that the KMS states at `β = 0` are the tracial
  states.
* `CStarDynamicalSystem.IsKMSState.mix` says that a mixture of two KMS states is a KMS state, and
  `CStarDynamicalSystem.convex_isKMSState` that the KMS states at `β` form a convex set.
* `CStarDynamicalSystem.IsKMSState.comap` says that a ⋆-homomorphism compatible with the time
  evolutions carries KMS states back to KMS states.
* `CStarDynamicalSystem.isKMSState_comap_iff_of_commute` says that a symmetry of the dynamics maps
  the KMS states at `β` to themselves.
* `CStarDynamicalSystem.IsKMSState.extend_mul_apply` says that in a KMS state, moving an entire
  analytic operator from the left to the right of another evolves it for the time `iℏβ`.
* `CStarDynamicalSystem.isKMSState_iff_extend_mul_apply` gives the imaginary-time identity
  criterion for every C⋆-dynamical system.
* `CStarDynamicalSystem.isKMSState_iff_of_dense_isEntireAnalytic` characterizes equilibrium by
  the imaginary-time identity on a dense invariant set of entire analytic operators.
* `CStarDynamicalSystem.isKMSState_iff_of_forall_isEntireAnalytic` says that the identity
  characterizes the KMS states when every operator is entire analytic.
* `CStarDynamicalSystem.IsKMSState.exists_extend_eq_extend_mul_of_central`
  gives central reweighting.
* `CStarDynamicalSystem.IsKMSState.gnsStarAlgHom_eq_zero_iff` identifies the kernel
  of the representation with the null space of the equilibrium state.

## iii. Table of contents

- A. The KMS condition
- B. Time reversal
- C. Stationarity
- D. Infinite temperature
- E. Mixtures of KMS states
- F. Symmetries of the dynamics
- G. The KMS condition on entire analytic operators
- H. Testing equilibrium on a dense set
- I. Weak-star compactness and variation of inverse temperature
- J. Central reweighting
- K. Null operators and correlations
- L. The kernel of the thermal representation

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
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  convexity and weak-star compactness of the set of KMS states,
  [§5.3 KMS-States, Theorem 5.3.30](https://doi.org/10.1007/978-3-662-03444-6_3).
  [ref: bratteli_robinson_2]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  the KMS condition on entire analytic operators,
  [§5.3 KMS-States, Def. 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3).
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

/-! ## E. Mixtures of KMS states -/

/-- A mixture of two KMS states at the same inverse temperature `β` is again a KMS state at `β`.
Here the state `ω₁` is prepared with probability `t` and the state `ω₂` with probability
`1 - t`. -/
lemma IsKMSState.mix {ω₁ ω₂ : (ofCStarAlgebra 𝒜).State} (h₁ : τ.IsKMSState β ω₁)
    (h₂ : τ.IsKMSState β ω₂) (t : unitInterval) : τ.IsKMSState β (Channel.mix ω₁ ω₂ t) := by
  intro A B
  obtain ⟨F₁, hd₁, hc₁, hb₁, h₁₀, h₁₁⟩ := h₁ A B
  obtain ⟨F₂, hd₂, hc₂, hb₂, h₂₀, h₂₁⟩ := h₂ A B
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hb₁
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp hb₂
  refine ⟨fun z => (t : ℂ) * F₁ z + (1 - (t : ℂ)) * F₂ z,
    (hd₁.const_mul _).add (hd₂.const_mul _), (hc₁.const_mul _).add (hc₂.const_mul _),
    isBounded_iff_forall_norm_le.mpr ⟨‖(t : ℂ)‖ * C₁ + ‖1 - (t : ℂ)‖ * C₂, ?_⟩,
    fun s => by simp [State.extend_mix, h₁₀, h₂₀], fun s => by simp [State.extend_mix, h₁₁, h₂₁]⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul_of_nonneg_left (hC₁ _ ⟨z, hz, rfl⟩) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (hC₂ _ ⟨z, hz, rfl⟩) (norm_nonneg _)

variable (τ β) in
/-- The KMS states at a fixed inverse temperature `β` form a convex set of states. -/
lemma convex_isKMSState :
    Convex ℝ ((fun ω : (ofCStarAlgebra 𝒜).State => ω.toLinearMap) '' {ω | τ.IsKMSState β ω}) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨ω₁, h₁, rfl⟩ _ ⟨ω₂, h₂, rfl⟩ x hx
  obtain ⟨s, hs, rfl⟩ := (by rwa [segment_symm, segment_eq_image] at hx)
  exact ⟨Channel.mix ω₁ ω₂ ⟨s, hs⟩, IsKMSState.mix h₁ h₂ _, by
    simpa only [add_comm] using Channel.toLinearMap_mix ω₁ ω₂ ⟨s, hs⟩⟩

/-! ## F. Symmetries of the dynamics -/

variable {ℬ : Type*} [CStarAlgebra ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  {σ : CStarDynamicalSystem ℬ}

/-- Let `π` map the operators of a system with time evolution `τ` to the operators of a system
with time evolution `σ`, so that evolving and then mapping is mapping and then evolving. Then
every KMS state `ω` of the second system at inverse temperature `β` gives, through `π`, a KMS
state of the first system at `β`. -/
lemma IsKMSState.comap {ω : (ofCStarAlgebra ℬ).State} (h : σ.IsKMSState β ω)
    (π : 𝒜 →⋆ₐ[ℂ] ℬ) (hπ : ∀ t A, π (τ t A) = σ t (π A)) :
    τ.IsKMSState β (ω.comap (Channel.ofStarAlgHom π)) := by
  intro A B
  obtain ⟨F, hd, hc, hb, h₀, h₁⟩ := h (π A) (π B)
  refine ⟨F, hd, hc, hb, fun t => ?_, fun t => ?_⟩ <;>
    simp [State.extend_comap, Channel.extend_ofStarAlgHom_apply, hπ, h₀, h₁]

/-- Let `E` identify the operators of a system with time evolution `τ` with those of a system with
time evolution `σ`, compatibly with the two time evolutions. Then `E` matches the KMS states of
the two systems at each inverse temperature `β`. -/
lemma isKMSState_comap_iff {ω : (ofCStarAlgebra ℬ).State} (E : 𝒜 ≃⋆ₐ[ℂ] ℬ)
    (hE : ∀ t A, E (τ t A) = σ t (E A)) :
    τ.IsKMSState β (ω.comap (Channel.ofStarAlgHom E.toStarAlgHom)) ↔ σ.IsKMSState β ω := by
  refine ⟨fun h => ?_, fun h => h.comap _ hE⟩
  have hω : (ω.comap (Channel.ofStarAlgHom E.toStarAlgHom)).comap
      (Channel.ofStarAlgHom E.symm.toStarAlgHom) = ω :=
    Channel.ext fun B => congrArg ω (Channel.leftInverse_ofStarAlgHom_symm E.symm B)
  refine hω ▸ h.comap _ fun t B => E.injective ?_
  simp [hE]

/-- A symmetry of the dynamics, a ⋆-automorphism `E` of the operators that commutes with the time
evolution `τ`, maps the KMS states at each inverse temperature `β` to KMS states at `β`. -/
lemma isKMSState_comap_iff_of_commute {E : 𝒜 ≃⋆ₐ[ℂ] 𝒜} (hE : ∀ t A, E (τ t A) = τ t (E A)) :
    τ.IsKMSState β (ω.comap (Channel.ofStarAlgHom E.toStarAlgHom)) ↔ τ.IsKMSState β ω :=
  isKMSState_comap_iff E hE

/-! ## G. The KMS condition on entire analytic operators -/

variable {f : ℂ → 𝒜}

/-- In a KMS state at inverse temperature `β`, moving an entire analytic operator `B` from the
left to the right of an operator `A` evolves `B` for the imaginary time `iℏβ`. Here `f` extends the
evolution of `B` to complex times, so `f(iℏβ)` is `B` evolved for the time `iℏβ`. -/
lemma IsKMSState.extend_mul_apply (h : τ.IsKMSState β ω) (A : 𝒜) {B : 𝒜}
    (hf : Differentiable ℂ f) (hfB : ∀ t : ℝ, f t = τ t B) :
    ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A) := by
  have hd := ω.differentiable_extend_mul A hf
  simpa using h.apply_add_eq_extend_evolution_mul hd.differentiableOn hd.continuous.continuousOn
    (isBounded_extend_mul_of_differentiable ω A hf hfB _) (fun t => by simp only [hfB]) 0

/-! ## H. Testing equilibrium on a dense set -/

open Filter Topology ComplexOrder

/-- It suffices to check the KMS strip condition when the evolved operator belongs to a
norm-dense set. -/
lemma isKMSState_of_dense {s : Set 𝒜} (hs : Dense s)
    (h : ∀ A : 𝒜, ∀ B ∈ s, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (im ⁻¹' Set.uIoo 0 (ℏ * β)) ∧
      ContinuousOn F (im ⁻¹' Set.uIcc 0 (ℏ * β)) ∧
      Bornology.IsBounded (F '' (im ⁻¹' Set.uIcc 0 (ℏ * β))) ∧
      (∀ t : ℝ, F t = ω.extend (A * τ t B)) ∧
      ∀ t : ℝ, F (t + I * ℏ * β) = ω.extend (τ t B * A)) :
    τ.IsKMSState β ω := by
  intro A B
  obtain ⟨X, hX, hlim⟩ := mem_closure_iff_seq_limit.mp (hs B)
  choose F hd hc hb h₀ h₁ using fun n => h A (X n) (hX n)
  have he : UniformCauchySeqOn F atTop {z : ℂ | z.im = 0 ∨ z.im = ℏ * β} := by
    obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le ω.extend
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    have ht : Tendsto (fun x : ℝ => (C : ℝ) * (‖A‖ * x)) (𝓝 0) (𝓝 0) := by
      convert (continuous_const.mul (continuous_const.mul continuous_id) :
        Continuous (fun x : ℝ => (C : ℝ) * (‖A‖ * x))).tendsto 0 using 2
      simp
    obtain ⟨δ, hδ, hδε⟩ := Metric.tendsto_nhds_nhds.mp ht ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq δ hδ
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have hlt : (C : ℝ) * (‖A‖ * ‖X m - X n‖) < ε := by
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn
      exact lt_of_le_of_lt (le_abs_self _) (by
        simpa only [dist_zero_right, Real.norm_eq_abs] using
          hδε (x := ‖X m - X n‖) (by simpa using hmn))
    rw [dist_eq_norm]
    rcases hz with hz | hz
    · have he : z = (z.re : ℂ) := Complex.ext rfl hz
      rw [he, h₀, h₀, ← map_sub, ← mul_sub, ← map_sub]
      exact lt_of_le_of_lt ((hC _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans_eq (by rw [StarAlgEquiv.norm_map])) C.2)) hlt
    · have he : z = (z.re : ℂ) + I * ℏ * β := Complex.ext (by simp) (by simp [hz])
      rw [he, h₁, h₁, ← map_sub, ← sub_mul, ← map_sub]
      exact lt_of_le_of_lt ((hC _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans_eq (by rw [StarAlgEquiv.norm_map, mul_comm])) C.2)) hlt
  obtain ⟨G, hGd, hGc, hGb, hu⟩ := exists_tendstoUniformlyOn_strip hd hc hb he
  have ht (t : ℝ) := ((map_continuous (τ t)).tendsto B).comp hlim
  refine ⟨G, hGd, hGc, hGb, fun t => ?_, fun t => ?_⟩
  · have hg := hu.tendsto_at (x := (t : ℂ)) (by simp)
    simp only [h₀] at hg
    exact tendsto_nhds_unique hg (((map_continuous ω.extend).tendsto _).comp
      (tendsto_const_nhds.mul (ht t)))
  · have hg := hu.tendsto_at (x := (t : ℂ) + I * ℏ * β) (by simp)
    simp only [h₁] at hg
    exact tendsto_nhds_unique hg (((map_continuous ω.extend).tendsto _).comp
      ((ht t).mul tendsto_const_nhds))

/-- On a norm-dense set of entire analytic operators preserved by real time evolution, a state
is KMS at inverse temperature `β` exactly when moving an operator from left to right in a
correlation evolves it for the imaginary time `iℏβ`. -/
lemma isKMSState_iff_of_dense_isEntireAnalytic {s : Set 𝒜} (hs : Dense s)
    (hinv : ∀ t : ℝ, Set.MapsTo (τ t) s s) (ha : ∀ B ∈ s, τ.IsEntireAnalytic B) :
    τ.IsKMSState β ω ↔ ∀ A ∈ s, ∀ B ∈ s, ∀ f : ℂ → 𝒜, Differentiable ℂ f →
      (∀ t : ℝ, f t = τ t B) → ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A) := by
  refine ⟨fun h A _ _ _ _ hf hfB => h.extend_mul_apply A hf hfB, fun h => ?_⟩
  have hall (A : 𝒜) (B : 𝒜) (hB : B ∈ s) (g : ℂ → 𝒜) (hg : Differentiable ℂ g)
      (hgB : ∀ t : ℝ, g t = τ t B) : ω.extend (A * g (I * ℏ * β)) = ω.extend (B * A) := by
    have he : Set.EqOn (fun X => ω.extend (X * g (I * ℏ * β)))
        (fun X => ω.extend (B * X)) s := fun X hX => h X hX B hB g hg hgB
    exact he.closure ((map_continuous ω.extend).comp (continuous_id.mul continuous_const))
      ((map_continuous ω.extend).comp (continuous_const.mul continuous_id)) (hs A)
  refine isKMSState_of_dense hs fun A B hB => ?_
  obtain ⟨f, hf, hfB⟩ := ha B hB
  have hd := ω.differentiable_extend_mul A hf
  refine ⟨fun z => ω.extend (A * f z), hd.differentiableOn, hd.continuous.continuousOn,
    isBounded_extend_mul_of_differentiable ω A hf hfB _, fun t => by simp only [hfB], fun t => ?_⟩
  rw [← hall A (τ t B) (hinv t hB) (fun z => f (z + t)) (hf.comp (differentiable_id.add_const _))
    (fun s => by rw [← ofReal_add, hfB, apply_add]), add_comm]

/-- When entire analytic operators are norm-dense, a state is KMS at inverse temperature `β`
exactly when moving any entire analytic operator from left to right in a correlation evolves it
for the imaginary time `iℏβ`. -/
lemma isKMSState_iff_of_dense (hd : Dense {B : 𝒜 | τ.IsEntireAnalytic B}) :
    τ.IsKMSState β ω ↔ ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ t : ℝ, f t = τ t B) →
      ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A) := by
  refine ⟨fun h A _ _ hf hfB => h.extend_mul_apply A hf hfB, fun h => ?_⟩
  exact (isKMSState_iff_of_dense_isEntireAnalytic hd
    (fun t _ hB => IsEntireAnalytic.apply hB t) (fun _ hB => hB)).mpr fun A _ B _ => h A B

/-- A state is KMS at inverse temperature `β` exactly when moving any entire analytic operator
from left to right in a correlation evolves it for the imaginary KMS time. -/
lemma isKMSState_iff_extend_mul_apply :
    τ.IsKMSState β ω ↔ ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ t : ℝ, f t = τ t B) →
      ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A) :=
  isKMSState_iff_of_dense τ.dense_isEntireAnalytic

section

open scoped InnerProductSpace

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom

variable {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

/-- When an operator in the commutant of a reference state’s GNS representation
represents a nonzero multiple of a state, that state is in equilibrium exactly when
the correlations with this operator inserted satisfy the analytic KMS identity. -/
lemma isKMSState_iff_inner_mul_apply {ρ : (ofCStarAlgebra 𝒜).State} {p : ℂ} (hp : p ≠ 0)
    (hc : ∀ A, Commute T (π₀ A)) (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A) :
    τ.IsKMSState β ρ ↔ ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f →
      (∀ t : ℝ, f t = τ t B) →
      ⟪Ω, T (π₀ (A * f (I * ℏ * β)) Ω)⟫_ℂ = ⟪Ω, π₀ B (T (π₀ A Ω))⟫_ℂ := by
  have hr (A B : 𝒜) : ⟪Ω, π₀ B (T (π₀ A Ω))⟫_ℂ = p * ρ.extend (B * A) := by
    rw [← he, map_mul]
    exact congrArg (inner ℂ Ω) (DFunLike.congr_fun (hc B).eq.symm _)
  rw [isKMSState_iff_extend_mul_apply]
  simp only [hr, he, mul_right_inj' hp]

end

/-- A state is KMS exactly when, for every complex center and nonzero smearing time scale,
moving any Gaussian average from left to right past any operator in a correlation shifts
its center by the imaginary KMS time measured in units of the smearing time scale. -/
lemma isKMSState_iff_gaussianSmearing :
    τ.IsKMSState β ω ↔ ∀ (A B : 𝒜) (ε : ℝ), ε ≠ 0 → ∀ z : ℂ,
      ω.extend (A * τ.gaussianSmearing B ε (z + I * ℏ * β / ε)) =
        ω.extend (τ.gaussianSmearing B ε z * A) := by
  constructor
  · exact fun h A B ε hε z => h.extend_mul_apply A
      (τ.differentiable_gaussianSmearing_add_div B ε z) (τ.gaussianSmearing_add_div B ε hε z)
  · intro h
    refine isKMSState_of_dense τ.dense_gaussianSmearing fun A C hC => ?_
    obtain ⟨B, ε, hε, rfl⟩ := hC
    have hf := τ.differentiable_gaussianSmearing_add_div B ε 0
    have hg := τ.gaussianSmearing_add_div B ε hε 0
    have ha := State.differentiable_extend_mul ω A hf
    refine ⟨_, ha.differentiableOn, ha.continuous.continuousOn,
      isBounded_extend_mul_of_differentiable ω A hf hg _, fun t => ?_, fun t => ?_⟩
    · rw [hg]
    · rw [← hg, add_div, ← add_assoc]
      exact h A B ε hε _

/-- Let every operator be entire analytic, as in a system with finitely many energy levels. Then
a state `ω` is a KMS state at inverse temperature `β` if moving any operator `B` from the left to
the right of any operator `A` evolves `B` for the imaginary time `iℏβ`. -/
lemma isKMSState_of_forall_isEntireAnalytic (hτ : ∀ B : 𝒜, τ.IsEntireAnalytic B)
    (h : ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ t : ℝ, f t = τ t B) →
      ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A)) :
    τ.IsKMSState β ω := by
  exact (isKMSState_iff_of_dense (fun B => subset_closure (hτ B))).mpr h

/-- Let every operator be entire analytic, as in a system with finitely many energy levels. Then
the KMS states at inverse temperature `β` are the states in which moving any operator `B` from the
left to the right of any operator `A` evolves `B` for the imaginary time `iℏβ`. -/
lemma isKMSState_iff_of_forall_isEntireAnalytic (hτ : ∀ B : 𝒜, τ.IsEntireAnalytic B) :
    τ.IsKMSState β ω ↔ ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ t : ℝ, f t = τ t B) →
      ω.extend (A * f (I * ℏ * β)) = ω.extend (B * A) :=
  ⟨fun h A _ _ hf hfB => h.extend_mul_apply A hf hfB, isKMSState_of_forall_isEntireAnalytic hτ⟩

/-! ## I. Weak-star compactness and variation of inverse temperature -/

variable (τ)

/-- The pairs of inverse temperature and expectation functional describing equilibrium
form a closed set for pointwise convergence of expectations. -/
lemma isClosed_isKMSState_graph :
    IsClosed {p : ℝ × (𝒜 → ℂ) | p.2 ∈ State.expectation 𝒜 '' {ω | τ.IsKMSState p.1 ω}} := by
  refine isClosed_iff_forall_filter.mpr fun p l hl hs ht => ?_
  have h := le_principal_iff.mp hs
  have hφ := (continuous_snd.tendsto p).mono_left ht
  have hr : ∀ᶠ q in l, q.2 ∈ Set.range (State.expectation 𝒜) := by
    filter_upwards [h] with q hq
    obtain ⟨ρ, _, hρ⟩ := hq
    exact ⟨ρ, hρ⟩
  obtain ⟨ω, hω⟩ := (State.isClosed_range_expectation 𝒜).mem_of_tendsto hφ hr
  refine ⟨ω, isKMSState_iff_extend_mul_apply.mpr ?_, hω⟩
  intro A B f hf hfB
  have hc : Continuous (fun q : ℝ × (𝒜 → ℂ) => A * f (I * ℏ * q.1)) :=
    continuous_const.mul (hf.continuous.comp (by fun_prop))
  have ha := State.tendsto_expectation_of_tendsto hφ hr ((hc.tendsto p).mono_left ht)
  have hb := tendsto_pi_nhds.mp hφ (B * A)
  rw [← hω] at ha hb
  apply tendsto_nhds_unique_of_eventuallyEq ha hb
  filter_upwards [h] with q hq
  obtain ⟨ρ, hρ, he⟩ := hq
  simp only [← he, State.expectation_apply]
  exact IsKMSState.extend_mul_apply hρ A hf hfB

/-- A weak-star limit of equilibrium states at converging inverse temperatures is an
equilibrium state at the limiting inverse temperature. -/
lemma isKMSState_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {b : ι → ℝ}
    {ρ : ι → (ofCStarAlgebra 𝒜).State} (hb : Tendsto b l (𝓝 β))
    (hρ : ∀ A : 𝒜, Tendsto (fun i => (ρ i).extend A) l (𝓝 (ω.extend A)))
    (h : ∀ᶠ i in l, τ.IsKMSState (b i) (ρ i)) : τ.IsKMSState β ω := by
  have he : Tendsto (fun i => State.expectation 𝒜 (ρ i)) l (𝓝 (State.expectation 𝒜 ω)) :=
    tendsto_pi_nhds.mpr hρ
  obtain ⟨ψ, hψ, heq⟩ := τ.isClosed_isKMSState_graph.mem_of_tendsto (hb.prodMk_nhds he)
    (h.mono fun i hi => ⟨ρ i, hi, rfl⟩)
  exact State.expectation_injective 𝒜 heq ▸ hψ

/-- The equilibrium states at a fixed inverse temperature form a weak-star closed set. -/
lemma isClosed_isKMSState (β : ℝ) :
    IsClosed (State.expectation 𝒜 '' {ω | τ.IsKMSState β ω}) :=
  τ.isClosed_isKMSState_graph.preimage
    (show Continuous (fun φ : 𝒜 → ℂ => (β, φ)) from continuous_const.prodMk continuous_id)

/-- The equilibrium states at a fixed inverse temperature form a weak-star compact set. -/
lemma isCompact_isKMSState (β : ℝ) :
    IsCompact (State.expectation 𝒜 '' {ω | τ.IsKMSState β ω}) :=
  (State.isCompact_range_expectation 𝒜).of_isClosed_subset (τ.isClosed_isKMSState β)
    (Set.image_subset_range _ _)

/-- At fixed inverse temperature, equilibrium expectation values form a convex set
in the space of functions on operators. -/
lemma convex_expectation_isKMSState (β : ℝ) :
    Convex ℝ (State.expectation 𝒜 '' {ω | τ.IsKMSState β ω}) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨σ, hσ, rfl⟩ x hx
  rw [segment_symm, segment_eq_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨Channel.mix ρ σ ⟨s, hs⟩, IsKMSState.mix hρ hσ _, by
    rw [State.expectation_mix, add_comm]⟩

/-- Equilibrium states over a compact set of inverse temperatures form a weak-star compact set. -/
lemma isCompact_isKMSState_of_isCompact {s : Set ℝ} (hs : IsCompact s) :
    IsCompact (State.expectation 𝒜 '' {ω | ∃ β ∈ s, τ.IsKMSState β ω}) := by
  have hc := ((hs.prod (State.isCompact_range_expectation 𝒜)).inter_right
    τ.isClosed_isKMSState_graph).image continuous_snd
  convert hc using 1
  ext φ
  constructor
  · rintro ⟨ω, ⟨β, hβ, hω⟩, rfl⟩
    exact ⟨(β, _), ⟨⟨hβ, ω, rfl⟩, ω, hω, rfl⟩, rfl⟩
  · rintro ⟨⟨β, ψ⟩, ⟨⟨hβ, _⟩, ω, hω, he⟩, rfl⟩
    exact ⟨ω, ⟨β, hβ, hω⟩, he⟩

/-- The inverse temperatures admitting an equilibrium state subject to a weak-star closed
constraint form a closed set. -/
lemma isClosed_exists_isKMSState_mem {s : Set (𝒜 → ℂ)} (hs : IsClosed s) :
    IsClosed {β | ∃ ω, τ.IsKMSState β ω ∧ State.expectation 𝒜 ω ∈ s} := by
  let K := Set.range (State.expectation 𝒜) ∩ s
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((State.isCompact_range_expectation 𝒜).inter_right hs)
  have hc : Continuous (fun p : ℝ × K => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (τ.isClosed_isKMSState_graph.preimage hc) using 1
  ext β
  constructor
  · rintro ⟨ω, hω, hsω⟩
    exact ⟨(β, ⟨_, ⟨ω, rfl⟩, hsω⟩), ⟨ω, hω, rfl⟩, rfl⟩
  · rintro ⟨⟨b, φ⟩, ⟨ω, hω, he⟩, rfl⟩
    exact ⟨ω, hω, he.symm ▸ φ.property.2⟩

/-- The inverse temperatures at which thermal equilibrium exists form a closed set. -/
lemma isClosed_exists_isKMSState : IsClosed {β | ∃ ω, τ.IsKMSState β ω} := by
  simpa using τ.isClosed_exists_isKMSState_mem isClosed_univ

/-- Where equilibrium is unique, the equilibrium expectation of every operator varies
continuously with inverse temperature. -/
lemma continuousOn_extend_of_unique_isKMSState {s : Set ℝ}
    {ρ : ℝ → (ofCStarAlgebra 𝒜).State}
    (h : ∀ β ∈ s, ∀ ω, τ.IsKMSState β ω ↔ ω = ρ β) (A : 𝒜) :
    ContinuousOn (fun β => (ρ β).extend A) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro t ht
  have hc := τ.isClosed_exists_isKMSState_mem (ht.preimage (_root_.continuous_apply A))
  convert hc.preimage (continuous_subtypeVal (p := (· ∈ s))) using 1
  ext β
  constructor
  · intro hβ
    exact ⟨ρ β, (h β β.property _).mpr rfl, hβ⟩
  · rintro ⟨ω, hω, htω⟩
    rw [(h β β.property ω).mp hω] at htω
    exact htω

/-! ## J. Central reweighting -/

variable {τ}

/-- Reweighting a KMS state by a positive central operator of unit expectation gives
another KMS state at the same inverse temperature. -/
lemma IsKMSState.exists_extend_eq_extend_mul_of_central (h : τ.IsKMSState β ω) {C : 𝒜}
    (hc : ∀ A, Commute C A) (hp : 0 ≤ C) (hu : ω.extend C = 1) :
    ∃ ρ, τ.IsKMSState β ρ ∧ ∀ A, ρ.extend A = ω.extend (C * A) := by
  let φ : 𝒜 →ₚ[ℂ] ℂ := .mk₀ (ω.extend.toLinearMap.comp (LinearMap.mulLeft ℂ C))
    fun A hA => ω.extend.map_nonneg ((hc A).mul_nonneg hp hA)
  have hone : φ 1 = 1 := (congrArg ω.extend (mul_one C)).trans hu
  let ρ := (State.complexEquiv 𝒜).symm ⟨φ, hone⟩
  have he (A : 𝒜) : ρ.extend A = ω.extend (C * A) :=
    congrArg (fun f => f.1 A) ((State.complexEquiv 𝒜).apply_symm_apply ⟨φ, hone⟩)
  refine ⟨ρ, isKMSState_iff_extend_mul_apply.mpr ?_, he⟩
  intro A B f hf hfB
  rw [he, he, ← mul_assoc, h.extend_mul_apply _ hf hfB, ← mul_assoc, ← (hc B).eq,
    mul_assoc]

/-- A central observable of zero mean and norm at most one gives two opposite
reweightings whose equal mixture recovers the original equilibrium state. -/
lemma IsKMSState.exists_mix_of_central (h : τ.IsKMSState β ω) {X : 𝒜}
    (hx : IsSelfAdjoint X) (hc : ∀ A, Commute X A) (hz : ω.extend X = 0)
    (hn : ‖X‖ ≤ 1) :
    ∃ ρ σ, τ.IsKMSState β ρ ∧ τ.IsKMSState β σ ∧
      Channel.mix ρ σ ⟨1 / 2, by constructor <;> norm_num⟩ = ω ∧
      (∀ A, ρ.extend A = ω.extend A + ω.extend (X * A)) ∧
      (∀ A, σ.extend A = ω.extend A - ω.extend (X * A)) := by
  have hb : algebraMap ℝ 𝒜 ‖X‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using smul_le_smul_of_nonneg_right hn (zero_le_one : (0 : 𝒜) ≤ 1)
  have hp : 0 ≤ 1 + X := by
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp
      ((neg_le_neg hb).trans hx.neg_algebraMap_norm_le_self)
  have hm : 0 ≤ 1 - X := sub_nonneg.mpr (hx.le_algebraMap_norm_self.trans hb)
  obtain ⟨ρ, hρ, he⟩ := h.exists_extend_eq_extend_mul_of_central
    (fun A => (Commute.one_left A).add_left (hc A))
    hp (by simp [hz])
  obtain ⟨σ, hσ, hf⟩ := h.exists_extend_eq_extend_mul_of_central
    (fun A => (Commute.one_left A).sub_left (hc A))
    hm (by simp [hz])
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub] at he hf
  refine ⟨ρ, σ, hρ, hσ, State.expectation_injective 𝒜 ?_, he, hf⟩
  funext A
  rw [State.expectation_apply, State.expectation_apply, State.extend_mix, he, hf]
  norm_num
  ring

/-! ## K. Null operators and correlations -/

variable {A : 𝒜}

/-- In equilibrium, if an operator has vanishing correlations with every operator,
the correlations in the opposite order vanish too. -/
lemma IsKMSState.extend_mul_eq_zero_of_forall (h : τ.IsKMSState β ω)
    (ha : ∀ B, ω.extend (A * B) = 0) (B : 𝒜) : ω.extend (B * A) = 0 := by
  have he := h.apply_add_eq_extend_evolution_mul (A := A) (B := B) (G := fun _ => 0)
    (differentiableOn_const _) continuousOn_const (Set.finite_singleton (0 : ℂ) |>.isBounded.subset
      (Set.image_subset_iff.mpr fun _ _ => rfl)) (fun _ => (ha _).symm) 0
  simpa using he.symm

/-- The null space of an equilibrium state is closed under adjoints. -/
lemma IsKMSState.extend_mul_star_eq_zero (h : τ.IsKMSState β ω)
    (ha : ω.extend (star A * A) = 0) : ω.extend (A * star A) = 0 := by
  refine h.extend_mul_eq_zero_of_forall (fun B => ?_) A
  simpa [ha] using PositiveLinearMap.norm_map_star_mul_le ω.extend A B

/-- A null operator in equilibrium has zero correlation with every operator. -/
lemma IsKMSState.extend_mul_eq_zero (h : τ.IsKMSState β ω)
    (ha : ω.extend (star A * A) = 0) (B : 𝒜) : ω.extend (A * B) = 0 := by
  simpa [h.extend_mul_star_eq_zero ha] using
    PositiveLinearMap.norm_map_star_mul_le ω.extend (star A) B

/-- In equilibrium, the expectation of a product vanishes if its middle operator
belongs to the null space of the state. -/
lemma IsKMSState.extend_mul_mul_eq_zero (h : τ.IsKMSState β ω)
    (ha : ω.extend (star A * A) = 0) (B C : 𝒜) : ω.extend (B * A * C) = 0 := by
  rw [mul_assoc]
  apply h.extend_mul_eq_zero_of_forall
  intro D
  rw [mul_assoc, h.extend_mul_eq_zero ha]

/-- The null space of an equilibrium state is stable under right multiplication. -/
lemma IsKMSState.extend_star_mul_self_mul_eq_zero (h : τ.IsKMSState β ω)
    (ha : ω.extend (star A * A) = 0) (B : 𝒜) :
    ω.extend (star (A * B) * (A * B)) = 0 := by
  rw [← mul_assoc, h.extend_mul_mul_eq_zero ha]

/-! ## L. The kernel of the thermal representation -/

/-- In equilibrium an operator vanishes in the GNS representation exactly when
the expectation of its adjoint times the operator vanishes. -/
lemma IsKMSState.gnsStarAlgHom_eq_zero_iff (h : τ.IsKMSState β ω) :
    ω.extend.gnsStarAlgHom A = 0 ↔ ω.extend (star A * A) = 0 := by
  constructor
  · intro he
    rw [← State.toPreGNS_eq_zero_iff]
    simpa [he] using (State.gnsStarAlgHom_apply_toPreGNS ω A 1).symm
  · intro ha
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (ω.extend.gnsStarAlgHom A).continuous continuous_const
    | ih x =>
      obtain ⟨B, rfl⟩ := ω.extend.toPreGNS.surjective x
      rw [State.gnsStarAlgHom_apply_toPreGNS]
      exact (ω.toPreGNS_eq_zero_iff _).mpr (h.extend_star_mul_self_mul_eq_zero ha B)

/-- The cyclic vector of a KMS state separates the operators of the C⋆-algebra
in its GNS representation. -/
lemma IsKMSState.gnsStarAlgHom_apply_one_eq_zero_iff (h : τ.IsKMSState β ω) :
    ω.extend.gnsStarAlgHom A (ω.extend.toPreGNS 1) = 0 ↔ ω.extend.gnsStarAlgHom A = 0 := by
  rw [State.gnsStarAlgHom_apply_toPreGNS, mul_one, State.toPreGNS_eq_zero_iff,
    h.gnsStarAlgHom_eq_zero_iff]

/-- Two operators act identically in the GNS representation of a KMS state exactly when they give
identical correlations with every operator. -/
lemma IsKMSState.gnsStarAlgHom_eq_iff (h : τ.IsKMSState β ω) {B : 𝒜} :
    ω.extend.gnsStarAlgHom A = ω.extend.gnsStarAlgHom B ↔
      ∀ C, ω.extend (A * C) = ω.extend (B * C) := by
  rw [← sub_eq_zero, ← map_sub, h.gnsStarAlgHom_eq_zero_iff]
  constructor
  · intro ha C
    simpa [sub_mul, sub_eq_zero] using h.extend_mul_eq_zero ha C
  · intro he
    apply h.extend_mul_eq_zero_of_forall
    intro C
    rw [sub_mul, map_sub, he, sub_self]

/-- At nonzero inverse temperature the kernel of the GNS representation of a KMS state is
invariant under time evolution. -/
lemma IsKMSState.gnsStarAlgHom_evolution_eq_zero_iff (h : τ.IsKMSState β ω)
    (hβ : β ≠ 0) (t : ℝ) :
    ω.extend.gnsStarAlgHom (τ t A) = 0 ↔ ω.extend.gnsStarAlgHom A = 0 := by
  rw [h.gnsStarAlgHom_eq_zero_iff, h.gnsStarAlgHom_eq_zero_iff, ← map_star,
    ← map_mul, h.extend_evolution hβ]

/-- On an algebraically simple system every equilibrium state is faithful. -/
lemma IsKMSState.extend_star_mul_self_eq_zero_iff [IsSimpleRing 𝒜]
    (h : τ.IsKMSState β ω) : ω.extend (star A * A) = 0 ↔ A = 0 := by
  have : Nontrivial ω.extend.GNS :=
    ⟨(ω.extend.toPreGNS 1 : ω.extend.GNS), 0, fun he =>
      zero_ne_one (norm_zero.symm.trans
        ((congrArg norm he).symm.trans ω.norm_toPreGNS_one))⟩
  rw [← h.gnsStarAlgHom_eq_zero_iff]
  exact map_eq_zero_iff _ ω.extend.gnsStarAlgHom.toRingHom.injective

end CStarDynamicalSystem
