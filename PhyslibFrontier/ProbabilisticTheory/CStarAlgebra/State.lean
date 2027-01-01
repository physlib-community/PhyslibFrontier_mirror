/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Physlib.ProbabilisticTheory.CStarAlgebra.Statistics
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Complex.Module

/-!
# Mixtures, correlations and weak-star limits of states of a C⋆-algebra

## i. Overview

A mixture of two states prepares the first state with probability `t` and the second with
probability `1 - t`. Its expectation value of an observable is the same mixture of the two
expectation values, which is Physlib's `Channel.mix_apply`. Every operator is a combination of two
observables, its real and imaginary parts. So the expectation value of every operator in the
mixture is again the mixture of the two expectation values.

The expectation value of a state is a continuous linear function of the operator. So the
correlation `z ↦ ω(A f(z))` of an operator `A` with an analytic family `f` of operators of complex
time is again analytic.

The weak-star topology records the expectation of each operator separately. We use the
product topology on complex-valued functions rather than installing a topology on states.
The decomposition into four positive parts gives a uniform bound sufficient for compactness.

## ii. Key results

* `ProbabilisticTheory.State.isCompact_range_expectation` gives weak-star compactness.
* `ProbabilisticTheory.State.extend_mix` gives the expectation value of an operator in a mixture
  of two states.
* `ProbabilisticTheory.State.differentiable_extend_mul` says that correlations with an analytic
  family of operators are analytic.

## iii. Table of contents

- A. Mixtures of states
- B. Correlations with analytic families of operators
- C. Weak-star limits of states
- D. The GNS representation

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.3](https://doi.org/10.1007/978-3-662-02520-8_2) (states and representations),
  especially Theorem 2.3.16 (the Gelfand–Naimark–Segal representation). [ref: bratteli_robinson_1]
-/

@[expose] public section

namespace ProbabilisticTheory.State

open ComplexOrder

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Mixtures of states -/

/-- The expectation value of an operator `A` in the mixture of the states `ω₁` and `ω₂`, with
probability `t` for `ω₁`, is the mixture `t ω₁(A) + (1 - t) ω₂(A)` of the two expectation
values. -/
lemma extend_mix (ω₁ ω₂ : (ofCStarAlgebra 𝒜).State) (t : unitInterval) (A : 𝒜) :
    extend (Channel.mix ω₁ ω₂ t) A = (t : ℂ) * ω₁.extend A + (1 - (t : ℂ)) * ω₂.extend A := by
  rw [← realPart_add_I_smul_imaginaryPart A]
  simp only [map_add, map_smul, extend_apply, smul_eq_mul]
  rw [Channel.mix_apply, Channel.mix_apply]
  push_cast [smul_eq_mul]
  ring

/-- Both components of a mixture with strictly positive weights coincide with the
mixture if its expectations are multiplicative. -/
lemma eq_of_mix_eq_of_mul {ω ρ σ : (ofCStarAlgebra 𝒜).State}
    (hm : ∀ A B, ω.extend (A * B) = ω.extend A * ω.extend B) {t : unitInterval}
    (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) (he : Channel.mix ρ σ t = ω) :
    ρ = ω ∧ σ = ω := by
  have hv (X : selfAdjoint 𝒜) (ψ : (ofCStarAlgebra 𝒜).State) :
      (ψ X) ^ 2 ≤ (ψ.extend ((X : 𝒜) * X)).re := by
    have hp := ψ.variance_nonneg X
    rw [State.variance_eq_sub, State.moment_one] at hp
    rw [← pow_two, ← State.coe_moment, Complex.ofReal_re]
    exact sub_nonneg.mp hp
  have hX (X : selfAdjoint 𝒜) : ρ X = ω X ∧ σ X = ω X := by
    have hav := congrArg (fun ψ : (ofCStarAlgebra 𝒜).State => ψ X) he
    dsimp only at hav
    rw [Channel.mix_apply] at hav
    simp only [smul_eq_mul] at hav
    have hs := congrArg (fun ψ : (ofCStarAlgebra 𝒜).State =>
      (ψ.extend ((X : 𝒜) * X)).re) he
    rw [State.extend_mix, hm, State.extend_apply] at hs
    simp at hs
    have hz : (t : ℝ) * (1 - t) * (ρ X - σ X) ^ 2 ≤ 0 := by
      nlinarith only [congrArg (fun x : ℝ => x ^ 2) hav, hs,
        mul_le_mul_of_nonneg_left (hv X ρ) ht.le,
        mul_le_mul_of_nonneg_left (hv X σ) (sub_nonneg.mpr ht'.le)]
    have heq : ρ X = σ X := by
      by_contra hn
      exact (not_lt.mpr hz) (mul_pos (mul_pos ht (sub_pos.mpr ht'))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
    rw [heq] at hav ⊢
    constructor <;> linarith
  exact ⟨Channel.ext fun X => (hX X).1, Channel.ext fun X => (hX X).2⟩

/-! ## B. Correlations with analytic families of operators -/

/-- Let `f` be an analytic family of operators of complex time. Then for any operator `A` the
correlation `z ↦ ω(A f(z))` in the state `ω` is analytic at every complex time. -/
lemma differentiable_extend_mul (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) {f : ℂ → 𝒜}
    (hf : Differentiable ℂ f) : Differentiable ℂ fun z => ω.extend (A * f z) :=
  (ContinuousLinearMap.mk ω.extend.toLinearMap (map_continuous ω.extend)).differentiable.comp
    ((differentiable_const A).mul hf)

/-! ## C. Weak-star limits of states -/

open Filter Topology

/-- The expectation of any operator admits a bound independent of the state. -/
lemma norm_extend_le_four_mul (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) :
    ‖ω.extend A‖ ≤ 4 * ‖A‖ := by
  obtain ⟨B, hpos, hnorm, hA⟩ := CStarAlgebra.exists_sum_four_nonneg A
  conv_lhs => rw [hA]
  simp only [map_sum, map_smul]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (Finset.sum_le_sum (g := fun _ => ‖A‖) fun i _ => ?_).trans_eq (by simp)
  simpa using (ω.extend.norm_apply_le_of_nonneg _ (hpos i)).trans
    (mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _))

variable (𝒜) in
/-- The expectation values of all operators in a state, viewed as a point in the product
of copies of the complex plane with the topology of pointwise convergence. -/
noncomputable def expectation : (ofCStarAlgebra 𝒜).State → 𝒜 → ℂ := fun ω A => ω.extend A

@[simp]
lemma expectation_apply (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) :
    expectation 𝒜 ω A = ω.extend A := rfl

variable (𝒜) in
lemma expectation_mix (ρ σ : (ofCStarAlgebra 𝒜).State) (t : unitInterval) :
    expectation 𝒜 (Channel.mix ρ σ t) =
      (t : ℝ) • expectation 𝒜 ρ + (1 - (t : ℝ)) • expectation 𝒜 σ := by
  funext A
  simp only [Pi.add_apply, Pi.smul_apply, expectation_apply, Complex.real_smul]
  rw [extend_mix, Complex.ofReal_sub, Complex.ofReal_one]

variable (𝒜) in
lemma expectation_injective : Function.Injective (expectation 𝒜) := by
  intro ω ρ h
  apply (complexEquiv 𝒜).injective
  apply Subtype.ext
  ext A
  exact congrFun h A

variable (𝒜) in
/-- A pointwise limit of quantum states is a quantum state. -/
lemma isClosed_range_expectation : IsClosed (Set.range (expectation 𝒜)) := by
  refine isClosed_iff_forall_filter.mpr fun φ l hl hs ht => ?_
  have h := le_principal_iff.mp hs
  have he (A : 𝒜) : Tendsto (fun ψ => ψ A) l (𝓝 (φ A)) :=
    ((continuous_apply A).tendsto φ).mono_left ht
  have hadd (A B : 𝒜) : φ (A + B) = φ A + φ B := by
    apply tendsto_nhds_unique_of_eventuallyEq (he _) ((he A).add (he B))
    filter_upwards [h] with ψ hψ
    obtain ⟨ω, rfl⟩ := hψ
    exact map_add ω.extend A B
  have hsmul (c : ℂ) (A : 𝒜) : φ (c • A) = c • φ A := by
    apply tendsto_nhds_unique_of_eventuallyEq (he _) ((he A).const_smul c)
    filter_upwards [h] with ψ hψ
    obtain ⟨ω, rfl⟩ := hψ
    exact map_smul ω.extend c A
  have hpos (A : 𝒜) (hA : 0 ≤ A) : 0 ≤ φ A := by
    apply ge_of_tendsto (he A)
    filter_upwards [h] with ψ hψ
    obtain ⟨ω, rfl⟩ := hψ
    exact ω.extend.map_nonneg hA
  have hone : φ 1 = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (he _) tendsto_const_nhds
    filter_upwards [h] with ψ hψ
    obtain ⟨ω, rfl⟩ := hψ
    exact ω.extend_one
  let ψ : 𝒜 →ₚ[ℂ] ℂ := .mk₀ { toFun := φ, map_add' := hadd, map_smul' := hsmul } hpos
  refine ⟨(complexEquiv 𝒜).symm ⟨ψ, hone⟩, ?_⟩
  exact congrArg (fun p : {f : 𝒜 →ₚ[ℂ] ℂ // f 1 = 1} => ⇑p.val)
    ((complexEquiv 𝒜).apply_symm_apply ⟨ψ, hone⟩)

variable (𝒜) in
/-- The state space of a unital C⋆-algebra is weak-star compact
(Bratteli and Robinson, §2.3 [ref: bratteli_robinson_1]). -/
lemma isCompact_range_expectation : IsCompact (Set.range (expectation 𝒜)) := by
  have hc := isCompact_univ_pi (fun A : 𝒜 => isCompact_closedBall (0 : ℂ) (4 * ‖A‖))
  refine hc.of_isClosed_subset (isClosed_range_expectation 𝒜) ?_
  rintro _ ⟨ω, rfl⟩ A _
  simpa [Metric.mem_closedBall] using ω.norm_extend_le_four_mul A

/-- Expectations converge when states converge weak-star and operators converge in norm. -/
lemma tendsto_expectation_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → 𝒜 → ℂ}
    {ψ : 𝒜 → ℂ} (hφ : Tendsto φ l (𝓝 ψ)) (hs : ∀ᶠ i in l, φ i ∈ Set.range (expectation 𝒜))
    {A : ι → 𝒜} {B : 𝒜} (hA : Tendsto A l (𝓝 B)) :
    Tendsto (fun i => φ i (A i)) l (𝓝 (ψ B)) := by
  have hd : Tendsto (fun i => φ i (A i) - φ i B) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb := (tendsto_iff_norm_sub_tendsto_zero.mp hA).const_mul (4 : ℝ)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun i => norm_nonneg _) ?_
    filter_upwards [hs] with i hi
    obtain ⟨ω, hω⟩ := hi
    simp only [sub_zero, ← hω, expectation_apply, ← map_sub]
    exact ω.norm_extend_le_four_mul _
  simpa using hd.add (tendsto_pi_nhds.mp hφ B)

/-! ## D. The GNS representation -/

open UniformSpace

lemma gnsStarAlgHom_apply_toPreGNS (ω : (ofCStarAlgebra 𝒜).State) (A B : 𝒜) :
    ω.extend.gnsStarAlgHom A (ω.extend.toPreGNS B) =
      (ω.extend.toPreGNS (A * B) : ω.extend.GNS) := by
  simp [PositiveLinearMap.gnsStarAlgHom_apply]

lemma toPreGNS_eq_zero_iff (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) :
    (ω.extend.toPreGNS A : ω.extend.GNS) = 0 ↔ ω.extend (star A * A) = 0 := by
  rw [← norm_eq_zero, Completion.norm_coe, PositiveLinearMap.preGNS_norm_def']
  simp [Real.sqrt_eq_zero (norm_nonneg _)]

/-- The GNS state vector has unit norm
(Bratteli and Robinson, Theorem 2.3.16 [ref: bratteli_robinson_1]). -/
lemma norm_toPreGNS_one (ω : (ofCStarAlgebra 𝒜).State) :
    ‖(ω.extend.toPreGNS 1 : ω.extend.GNS)‖ = 1 := by
  simp [PositiveLinearMap.preGNS_norm_def']

/-- The expectations of a state are matrix elements in its GNS state vector
(Bratteli and Robinson, Theorem 2.3.16 [ref: bratteli_robinson_1]). -/
lemma inner_gnsStarAlgHom (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) :
    inner ℂ (ω.extend.toPreGNS 1 : ω.extend.GNS)
      (ω.extend.gnsStarAlgHom A (ω.extend.toPreGNS 1)) = ω.extend A := by
  rw [gnsStarAlgHom_apply_toPreGNS, mul_one]
  simp [PositiveLinearMap.preGNS_inner_def]

/-- The GNS state vector is cyclic
(Bratteli and Robinson, Theorem 2.3.16 [ref: bratteli_robinson_1]). -/
lemma denseRange_gnsStarAlgHom_apply_one (ω : (ofCStarAlgebra 𝒜).State) :
    DenseRange (fun A => ω.extend.gnsStarAlgHom A (ω.extend.toPreGNS 1)) := by
  simp only [gnsStarAlgHom_apply_toPreGNS, mul_one]
  exact Completion.denseRange_coe.comp ω.extend.toPreGNS.surjective.denseRange
    (Completion.continuous_coe _)

section

open scoped InnerProductSpace

variable {ω ρ : (ofCStarAlgebra 𝒜).State} {p : ℂ} {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom

/-- An operator in the reference state's GNS commutant representing a weighted state
has matrix elements equal to the weighted inner products of the corresponding vectors
in that state's GNS space. -/
lemma inner_eq_mul_inner_of_commute (hc : ∀ A, Commute T (π₀ A))
    (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A) (A B : 𝒜) :
    ⟪π₀ A Ω, T (π₀ B Ω)⟫_ℂ = p * ⟪ρ.extend.gnsStarAlgHom A (ρ.extend.toPreGNS 1),
      ρ.extend.gnsStarAlgHom B (ρ.extend.toPreGNS 1)⟫_ℂ := by
  have hm : π₀ (star A) (T (π₀ B Ω)) = T (π₀ (star A * B) Ω) := by
    rw [map_mul]
    exact DFunLike.congr_fun (hc (star A)).eq.symm _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, hm, he]
  simp only [State.gnsStarAlgHom_apply_toPreGNS, mul_one]
  simp [PositiveLinearMap.preGNS_inner_def]

lemma inner_gnsStarAlgHom_star_apply_one_eq_neg_of_re_eq_zero
    {x : ω.extend.GNS}
    (hl : ∀ A : 𝒜, IsSelfAdjoint A → (⟪x, π₀ A Ω⟫_ℂ).re = 0) (A : 𝒜) :
    ⟪x, π₀ (star A) Ω⟫_ℂ = -⟪π₀ A Ω, x⟫_ℂ := by
  refine ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul (c := -Complex.I)
    (f := fun A => ⟪x, π₀ (star A) Ω⟫_ℂ) (g := fun A => -⟪π₀ A Ω, x⟫_ℂ)
    (fun A B => by simp [inner_add_right]) (fun A B => by simp [inner_add_left, add_comm])
    (fun A => ?_) (fun A => ?_) (fun B hB => ?_) A
  · simp only [star_smul, Complex.star_def, Complex.conj_I, map_smul,
      _root_.smul_apply, inner_smul_right]
  · simp [inner_smul_left]
  · rw [hB.star_eq, eq_neg_iff_add_eq_zero, ← inner_conj_symm (π₀ B Ω) x, Complex.add_conj,
      hl B hB]
    simp

end

/-- An operator commuting with the GNS representation is determined by its action
on the state vector. -/
lemma eq_of_commute_gnsStarAlgHom (ω : (ofCStarAlgebra 𝒜).State)
    {S T : ω.extend.GNS →L[ℂ] ω.extend.GNS}
    (hs : ∀ A, Commute S (ω.extend.gnsStarAlgHom A))
    (ht : ∀ A, Commute T (ω.extend.gnsStarAlgHom A))
    (he : S (ω.extend.toPreGNS 1) = T (ω.extend.toPreGNS 1)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  refine congrFun (ω.denseRange_gnsStarAlgHom_apply_one.equalizer S.continuous
    T.continuous ?_) x
  funext A
  exact (DFunLike.congr_fun (hs A).eq _).trans ((congrArg (ω.extend.gnsStarAlgHom A) he).trans
    (DFunLike.congr_fun (ht A).eq.symm _))

/-- An operator in the commutant of the GNS representation acts by a scalar
if the GNS state vector is an eigenvector
with that eigenvalue. -/
lemma eq_smul_one_of_commute_gnsStarAlgHom (ω : (ofCStarAlgebra 𝒜).State)
    {T : ω.extend.GNS →L[ℂ] ω.extend.GNS} {c : ℂ}
    (ht : ∀ A, Commute T (ω.extend.gnsStarAlgHom A))
    (he : T (ω.extend.toPreGNS 1) = c • (ω.extend.toPreGNS 1 : ω.extend.GNS)) :
    T = c • 1 :=
  ω.eq_of_commute_gnsStarAlgHom ht (fun _ => (Commute.one_left _).smul_left c) he

open ContinuousLinearMapWOT

/-- The weak operator closure of a state's GNS representation, viewed as a complex
vector space. -/
noncomputable def gnsWeakClosure (ω : (ofCStarAlgebra 𝒜).State) :
    Submodule ℂ (ω.extend.GNS →WOT[ℂ] ω.extend.GNS) :=
  (LinearMap.range ((linearEquiv ℂ).symm.toLinearMap.comp
    ω.extend.gnsStarAlgHom.toAlgHom.toLinearMap)).topologicalClosure

lemma mem_gnsWeakClosure_iff (ω : (ofCStarAlgebra 𝒜).State)
    (T : ω.extend.GNS →L[ℂ] ω.extend.GNS) :
    ofCLM T ∈ ω.gnsWeakClosure ↔ ofCLM T ∈ closure (Set.range fun A =>
      ofCLM (ω.extend.gnsStarAlgHom A)) := Iff.rfl

lemma one_mem_gnsWeakClosure (ω : (ofCStarAlgebra 𝒜).State) :
    ofCLM (1 : ω.extend.GNS →L[ℂ] ω.extend.GNS) ∈ ω.gnsWeakClosure := by
  rw [mem_gnsWeakClosure_iff]
  exact subset_closure ⟨1, congrArg ofCLM (map_one ω.extend.gnsStarAlgHom)⟩

end ProbabilisticTheory.State
