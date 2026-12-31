/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.FactorState
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.GNSRadonNikodym
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.ExtremeKMSState

/-!
# Factor states in thermal equilibrium

## i. Overview

The weak operator closure of the GNS representation can have more central observables
than the original algebra. These observables can distinguish phases even when the
original algebra has trivial center. We show that in an extremal equilibrium state
all such observables are scalar.

The analytic KMS identity extends to weak operator limits in the argument that does
not evolve. This allows a positive central operator of unit expectation to reweight
the state without changing its equilibrium temperature.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState.exists_extend_eq_inner_of_central` gives the
  equilibrium state after central reweighting.
* `CStarDynamicalSystem.IsExtremeKMSState.isFactor` shows that an extremal
  equilibrium state is a factor state.

## iii. Table of contents

- A. The KMS identity and weak operator limits
- B. Splitting an equilibrium state
- C. Factor states
- D. Radon–Nikodym operators of equilibrium components

## iv. References

* D. Beltiță, H. Grundling and K.-H. Neeb, Covariant representations for possibly singular
  actions on C*-algebras, [Theorem 6.13(ii), p. 69](https://arxiv.org/pdf/1708.01028#page=69)
  (the W⋆ version of the factor criterion and discussion of the C⋆ case).
  [ref: beltita_covariant]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Constants Complex ContinuousLinearMapWOT
open scoped ComplexOrder InnerProductSpace

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {τ : CStarDynamicalSystem 𝒜} {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}
  {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom

/-! ## A. The KMS identity and weak operator limits -/

/-- The analytic KMS identity still holds with a weak operator limit of operators
in the state’s GNS representation inserted before the unevolved operator. -/
lemma IsKMSState.inner_mul_apply (h : τ.IsKMSState β ω)
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (A : 𝒜) {B : 𝒜} {f : ℂ → 𝒜}
    (hf : Differentiable ℂ f) (hb : ∀ t : ℝ, f t = τ t B) :
    ⟪Ω, T (π₀ (A * f (I * ℏ * β)) Ω)⟫_ℂ = ⟪Ω, π₀ B (T (π₀ A Ω))⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left (π₀ B)]
  rw [State.mem_gnsWeakClosure_iff] at ht
  refine closure_minimal (t := {S : ω.extend.GNS →WOT[ℂ] ω.extend.GNS |
    ⟪Ω, S (π₀ (A * f (I * ℏ * β)) Ω)⟫_ℂ = ⟪(π₀ B).adjoint Ω, S (π₀ A Ω)⟫_ℂ})
    ?_ (isClosed_eq (continuous_inner_apply continuous_id _ _)
      (continuous_inner_apply continuous_id _ _)) ht
  rintro _ ⟨C, rfl⟩
  rw [Set.mem_ofPred_eq, ContinuousLinearMap.adjoint_inner_left]
  have he := h.extend_mul_apply (C * A) hf hb
  rw [← ω.inner_gnsStarAlgHom, ← ω.inner_gnsStarAlgHom (B * _), mul_assoc C,
    map_mul, map_mul π₀ B, map_mul π₀ C] at he
  exact he

/-- Reweighting by a positive central operator of unit expectation in the weak
operator closure of the state’s GNS representation preserves thermal equilibrium. -/
lemma IsKMSState.exists_extend_eq_inner_of_central (h : τ.IsKMSState β ω)
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (hc : ∀ A, Commute T (π₀ A))
    (hp : 0 ≤ T) (hu : ⟪Ω, T Ω⟫_ℂ = 1) :
    ∃ ρ, τ.IsKMSState β ρ ∧ ∀ A, ρ.extend A = ⟪Ω, T (π₀ A Ω)⟫_ℂ := by
  let φ : 𝒜 →ₚ[ℂ] ℂ := .mk₀ {
    toFun := fun A => ⟪Ω, T (π₀ A Ω)⟫_ℂ
    map_add' := fun A B => by simp [inner_add_right]
    map_smul' := fun c A => by
      simp [inner_smul_right] }
    fun A ha => (ContinuousLinearMap.nonneg_iff_isPositive.mp
      ((hc A).mul_nonneg hp (map_nonneg π₀ ha))).inner_nonneg_right Ω
  have hone : φ 1 = 1 := by
    exact (show ⟪Ω, T (π₀ (1 : 𝒜) Ω)⟫_ℂ = 1 by rw [map_one π₀]; exact hu)
  let ρ := (State.complexEquiv 𝒜).symm ⟨φ, hone⟩
  have he (A : 𝒜) : ρ.extend A = ⟪Ω, T (π₀ A Ω)⟫_ℂ :=
    congrArg (fun f => f.1 A) ((State.complexEquiv 𝒜).apply_symm_apply ⟨φ, hone⟩)
  refine ⟨ρ, isKMSState_iff_extend_mul_apply.mpr ?_, he⟩
  intro A B f hf hb
  rw [he, he, h.inner_mul_apply ht A hf hb, map_mul π₀ B]
  exact congrArg (inner ℂ Ω) (DFunLike.congr_fun (hc B).eq.symm _)

/-! ## B. Splitting an equilibrium state -/

/-- A central self-adjoint contraction of zero mean in the weak operator closure
of the state’s GNS representation produces two opposite reweightings of the equilibrium state. -/
lemma IsKMSState.exists_mix_of_mem_gnsWeakClosure (h : τ.IsKMSState β ω)
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (hc : ∀ A, Commute T (π₀ A))
    (hs : IsSelfAdjoint T) (hz : ⟪Ω, T Ω⟫_ℂ = 0) (hn : ‖T‖ ≤ 1) :
    ∃ ρ σ, τ.IsKMSState β ρ ∧ τ.IsKMSState β σ ∧
      Channel.mix ρ σ ⟨1 / 2, by constructor <;> norm_num⟩ = ω ∧
      (∀ A, ρ.extend A = ω.extend A + ⟪Ω, T (π₀ A Ω)⟫_ℂ) ∧
      (∀ A, σ.extend A = ω.extend A - ⟪Ω, T (π₀ A Ω)⟫_ℂ) := by
  have hb : algebraMap ℝ (ω.extend.GNS →L[ℂ] ω.extend.GNS) ‖T‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using smul_le_smul_of_nonneg_right hn
      (zero_le_one : (0 : ω.extend.GNS →L[ℂ] ω.extend.GNS) ≤ 1)
  have hp : 0 ≤ 1 + T := by
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hb).trans hs.neg_algebraMap_norm_le_self)
  have hm : 0 ≤ 1 - T := sub_nonneg.mpr (hs.le_algebraMap_norm_self.trans hb)
  have hu : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ω.norm_toPreGNS_one]; simp
  obtain ⟨ρ, hρ, he⟩ := h.exists_extend_eq_inner_of_central (T := 1 + T)
    (ω.gnsWeakClosure.add_mem ω.one_mem_gnsWeakClosure ht)
    (fun A => (Commute.one_left _).add_left (hc A)) hp (by
      exact (inner_add_right Ω Ω (T Ω)).trans (by rw [hu, hz, add_zero]))
  obtain ⟨σ, hσ, hf⟩ := h.exists_extend_eq_inner_of_central (T := 1 - T)
    (ω.gnsWeakClosure.sub_mem ω.one_mem_gnsWeakClosure ht)
    (fun A => (Commute.one_left _).sub_left (hc A)) hm (by
      exact (inner_sub_right Ω Ω (T Ω)).trans (by rw [hu, hz, sub_zero]))
  have he' (A : 𝒜) : ρ.extend A = ω.extend A + ⟪Ω, T (π₀ A Ω)⟫_ℂ := by
    rw [he, ← ω.inner_gnsStarAlgHom A, ← inner_add_right]
    rfl
  have hf' (A : 𝒜) : σ.extend A = ω.extend A - ⟪Ω, T (π₀ A Ω)⟫_ℂ := by
    rw [hf, ← ω.inner_gnsStarAlgHom A, ← inner_sub_right]
    rfl
  refine ⟨ρ, σ, hρ, hσ, State.expectation_injective 𝒜 ?_, he', hf'⟩
  funext A
  rw [State.expectation_apply, State.expectation_apply, State.extend_mix, he', hf']
  norm_num
  ring

/-! ## C. Factor states -/

/-- In an extremal equilibrium state every central observable of zero mean in the
weak operator closure of its GNS representation has vanishing correlations
with all represented operators. -/
lemma IsExtremeKMSState.inner_eq_zero_of_mem_gnsWeakClosure (h : τ.IsExtremeKMSState β ω)
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (hc : ∀ A, Commute T (π₀ A))
    (hs : IsSelfAdjoint T) (hz : ⟪Ω, T Ω⟫_ℂ = 0) (A : 𝒜) :
    ⟪Ω, T (π₀ A Ω)⟫_ℂ = 0 := by
  let r : ℝ := (‖T‖ + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hn : ‖r • T‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ (by positivity : 0 < ‖T‖ + 1)]
    simp
  have hm : ofCLM (r • T) ∈ ω.gnsWeakClosure := by
    rw [← Complex.coe_smul]
    exact ω.gnsWeakClosure.smul_mem (r : ℂ) ht
  obtain ⟨ρ, σ, hρ, hσ, he, hf, _⟩ := h.isKMSState.exists_mix_of_mem_gnsWeakClosure hm
    (fun B => (hc B).smul_left r) ((show IsSelfAdjoint r from star_trivial r).smul hs)
    (by
      rw [← Complex.coe_smul]
      exact (inner_smul_right Ω (T Ω) (r : ℂ)).trans (by rw [hz, mul_zero])) hn
  obtain ⟨heq, _⟩ := (isExtremeKMSState_iff.mp h).2 ρ σ hρ hσ _
    (by norm_num) (by norm_num) he
  rw [heq] at hf
  have ha := add_left_cancel ((hf A).symm.trans (add_zero _).symm)
  rw [← Complex.coe_smul] at ha
  exact (mul_eq_zero.mp ((inner_smul_right Ω (T (π₀ A Ω)) (r : ℂ)).symm.trans ha)).resolve_left
    (ofReal_ne_zero.mpr hr.ne')

/-- A central observable of zero mean in the weak operator closure of an extremal
KMS state’s GNS representation vanishes. -/
lemma IsExtremeKMSState.eq_zero_of_mem_gnsWeakClosure (h : τ.IsExtremeKMSState β ω)
    (ht : ofCLM T ∈ ω.gnsWeakClosure) (hc : ∀ A, Commute T (π₀ A))
    (hs : IsSelfAdjoint T) (hz : ⟪Ω, T Ω⟫_ℂ = 0) : T = 0 := by
  apply ω.eq_of_commute_gnsStarAlgHom hc (fun _ => Commute.zero_left _)
  apply ext_inner_right ℂ
  intro x
  refine congrFun (ω.denseRange_gnsStarAlgHom_apply_one.equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) ?_) x
  funext A
  have he := h.inner_eq_zero_of_mem_gnsWeakClosure ht hc hs hz A
  rw [← ContinuousLinearMap.adjoint_inner_left, hs.adjoint_eq] at he
  exact he.trans (inner_zero_left _).symm

/-- Every extremal KMS state is a factor state. -/
lemma IsExtremeKMSState.isFactor (h : τ.IsExtremeKMSState β ω) : ω.IsFactor := by
  intro S hs ht hc
  let c := ⟪Ω, S Ω⟫_ℂ
  have hsc : IsSelfAdjoint c := by
    rw [IsSelfAdjoint, star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      hs.adjoint_eq]
  refine ⟨c, sub_eq_zero.mp (h.eq_zero_of_mem_gnsWeakClosure (T := S - c • 1)
    (ω.gnsWeakClosure.sub_mem ht (ω.gnsWeakClosure.smul_mem c ω.one_mem_gnsWeakClosure))
    (fun A => (hc A).sub_left ((Commute.one_left _).smul_left c))
    (hs.sub (hsc.smul (show IsSelfAdjoint (1 : ω.extend.GNS →L[ℂ] ω.extend.GNS)
      from star_one _))) ?_)⟩
  exact (inner_sub_right Ω (S Ω) (c • Ω)).trans (by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ω.norm_toPreGNS_one]; simp [c])

/-- For a commutative system an equilibrium state is extremal at its inverse
temperature exactly when it is a factor state. -/
lemma IsKMSState.isExtremeKMSState_iff_isFactor_of_commute (h : τ.IsKMSState β ω)
    (hc : ∀ A B : 𝒜, Commute A B) : τ.IsExtremeKMSState β ω ↔ ω.IsFactor := by
  refine ⟨IsExtremeKMSState.isFactor, fun hf => h.isExtremeKMSState_of_mul ?_⟩
  have he (X : selfAdjoint 𝒜) (B : 𝒜) :
      ω.extend ((X : 𝒜) * B) = ω.extend X * ω.extend B := by
    obtain ⟨c, hπ⟩ := hf.exists_gnsStarAlgHom_eq_smul X (hc X)
    rw [← map_one π₀, ← map_smul, h.gnsStarAlgHom_eq_iff] at hπ
    have hx := hπ 1
    simp only [mul_one, map_smul, State.extend_one, smul_eq_mul] at hx
    rw [hπ, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, hx]
  intro A B
  rw [← realPart_add_I_smul_imaginaryPart A, add_mul, smul_mul_assoc, map_add, map_smul,
    he, he, map_add, map_smul, add_mul, smul_mul_assoc]

/-! ## D. Radon–Nikodym operators of equilibrium components -/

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

/-- For an equilibrium component of positive weight, a positive contraction in the
commutant of the mixture’s GNS representation represents the weighted component
and yields correlations satisfying the analytic KMS identity. -/
lemma IsKMSState.exists_inner_mul_apply {ρ σ : (ofCStarAlgebra 𝒜).State}
    (hρ : τ.IsKMSState β ρ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (hm : Channel.mix ρ σ t = ω) :
    ∃ T : ω.extend.GNS →L[ℂ] ω.extend.GNS, 0 ≤ T ∧ ‖T‖ ≤ 1 ∧
      (∀ A, Commute T (π₀ A)) ∧ (∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = (t : ℂ) * ρ.extend A) ∧
      ∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ s : ℝ, f s = τ s B) →
        ⟪Ω, T (π₀ (A * f (I * ℏ * β)) Ω)⟫_ℂ = ⟪Ω, π₀ B (T (π₀ A Ω))⟫_ℂ := by
  obtain ⟨T, hp, hn, hc, he⟩ := (State.existsUnique_commute_gnsStarAlgHom_inner_of_mix hm).exists
  exact ⟨T, hp, hn, hc, he,
    (isKMSState_iff_inner_mul_apply (Complex.ofReal_ne_zero.mpr ht.ne') hc he).mp hρ⟩

/-- A factor equilibrium state is extremal at its inverse temperature if every
positive contraction in the commutant of its GNS representation satisfying the
analytic KMS identity belongs to the weak operator closure of the represented algebra. -/
lemma IsKMSState.isExtremeKMSState_of_mem_gnsWeakClosure (h : τ.IsKMSState β ω)
    (hf : ω.IsFactor) (hw : ∀ T : ω.extend.GNS →L[ℂ] ω.extend.GNS, 0 ≤ T → ‖T‖ ≤ 1 →
      (∀ A, Commute T (π₀ A)) →
      (∀ (A B : 𝒜) (f : ℂ → 𝒜), Differentiable ℂ f → (∀ s : ℝ, f s = τ s B) →
        ⟪Ω, T (π₀ (A * f (I * ℏ * β)) Ω)⟫_ℂ = ⟪Ω, π₀ B (T (π₀ A Ω))⟫_ℂ) →
      ofCLM T ∈ ω.gnsWeakClosure) : τ.IsExtremeKMSState β ω := by
  refine isExtremeKMSState_iff.mpr ⟨h, ?_⟩
  intro ρ σ hρ _ t ht hu hm
  obtain ⟨T, hp, hn, hc, he, hk⟩ := hρ.exists_inner_mul_apply ht hm
  obtain ⟨c, rfl⟩ := hf T hp.isSelfAdjoint (hw T hp hn hc hk) hc
  have hs := State.inner_sub_of_mix hm he
  have hu' : (1 : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne')
  refine ⟨State.eq_of_inner_smul_one (Complex.ofReal_ne_zero.mpr ht.ne') he,
    State.eq_of_inner_smul_one (c := 1 - c) hu' ?_⟩
  simpa only [sub_smul, one_smul] using hs

end CStarDynamicalSystem
