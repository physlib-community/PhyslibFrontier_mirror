/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.State

/-!
# Radon–Nikodym operators in the GNS representation

## i. Overview

In a statistical mixture each component, weighted by its probability, is a positive
functional dominated by the mixed state. Its expectations can be recovered by inserting
a positive contraction in the commutant of the mixed state's GNS representation.
This allows different phases of an equilibrium state to be studied on one Hilbert space.

## ii. Key results

* `ProbabilisticTheory.State.radonNikodym_theorem` represents a dominated
  positive functional by a unique positive contraction in the commutant.

## iii. Table of contents

- A. Comparison of GNS representations
- B. The Radon–Nikodym operator
- C. Statistical mixtures

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.3, Theorem 2.3.19](https://doi.org/10.1007/978-3-662-02520-8_2) (the correspondence between
  positive functionals majorized by a state and positive operators of norm at most one in the
  commutant of its GNS representation). [ref: bratteli_robinson_1]
-/

@[expose] public section

namespace ProbabilisticTheory.State

open UniformSpace ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {ω : (ofCStarAlgebra 𝒜).State} {φ : 𝒜 →ₚ[ℂ] ℂ}

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom

/-! ## A. Comparison of GNS representations -/

/-- The canonical map from the GNS space of a dominating state to the GNS space
of the dominated positive functional is a contraction. -/
lemma exists_norm_le_one_apply_toPreGNS (h : ∀ A, 0 ≤ A → φ A ≤ ω.extend A) :
    ∃ V : ω.extend.GNS →L[ℂ] φ.GNS, ‖V‖ ≤ 1 ∧ ∀ A : 𝒜,
      V (ω.extend.toPreGNS A) = (φ.toPreGNS A : φ.GNS) := by
  let L := φ.toPreGNS.toLinearMap.comp ω.extend.ofPreGNS.toLinearMap
  have hb (x : ω.extend.PreGNS) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def]
    exact Real.sqrt_le_sqrt (h _ (star_mul_self_nonneg (ω.extend.ofPreGNS x))).1
  let V := L.mkContinuous 1 hb
  refine ⟨V.completion, opNorm_le_bound _ zero_le_one fun x => ?_,
    fun A => completion_apply_coe V (ω.extend.toPreGNS A)⟩
  refine Completion.induction_on x (isClosed_le V.completion.continuous.norm
    (continuous_const.mul continuous_norm)) fun y => ?_
  rw [completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
  exact hb y

variable {V : ω.extend.GNS →L[ℂ] φ.GNS}

/-- The canonical map from a state’s GNS space to that of a dominated positive
functional intertwines their representations. -/
lemma comp_gnsStarAlgHom_eq (hv : ∀ A : 𝒜,
    V (ω.extend.toPreGNS A) = (φ.toPreGNS A : φ.GNS)) (A : 𝒜) :
    V.comp (π₀ A) = (φ.gnsStarAlgHom A).comp V := by
  apply ContinuousLinearMap.ext
  intro x
  refine congrFun (ω.denseRange_gnsStarAlgHom_apply_one.equalizer
    (V.comp (π₀ A)).continuous ((φ.gnsStarAlgHom A).comp V).continuous ?_) x
  funext B
  simp only [Function.comp_apply, comp_apply, gnsStarAlgHom_apply_toPreGNS, mul_one, hv]
  simp [PositiveLinearMap.gnsStarAlgHom_apply]

lemma commute_adjoint_comp_self_gnsStarAlgHom (hv : ∀ A : 𝒜,
    V (ω.extend.toPreGNS A) = (φ.toPreGNS A : φ.GNS)) (A : 𝒜) :
    Commute (V.adjoint.comp V) (π₀ A) := by
  have ha := congrArg (adjoint (𝕜 := ℂ)) (comp_gnsStarAlgHom_eq hv (star A))
  rw [adjoint_comp, adjoint_comp, map_star π₀, map_star φ.gnsStarAlgHom, ← star_eq_adjoint,
    star_star, ← star_eq_adjoint (star _), star_star] at ha
  show (V.adjoint.comp V).comp (π₀ A) = (π₀ A).comp (V.adjoint.comp V)
  rw [comp_assoc, comp_gnsStarAlgHom_eq hv, ← comp_assoc, ← ha, comp_assoc]

/-! ## B. The Radon–Nikodym operator -/

variable {S T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

/-- Expectations with an insertion from the commutant of the state’s GNS representation
determine the insertion uniquely. -/
lemma eq_of_inner_of_commute_gnsStarAlgHom (hs : ∀ A, Commute S (π₀ A))
    (ht : ∀ A, Commute T (π₀ A))
    (he : ∀ A, ⟪Ω, S (π₀ A Ω)⟫_ℂ = ⟪Ω, T (π₀ A Ω)⟫_ℂ) : S = T := by
  apply ω.eq_of_commute_gnsStarAlgHom hs ht
  apply ext_inner_left ℂ
  intro x
  refine congrFun (ω.denseRange_gnsStarAlgHom_apply_one.equalizer
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_) x
  funext A
  simp only [Function.comp_apply, id_eq, ← adjoint_inner_right (π₀ A),
    ← star_eq_adjoint, ← map_star]
  exact (congrArg (inner ℂ Ω) (DFunLike.congr_fun (hs (star A)).eq.symm Ω)).trans
    ((he _).trans (congrArg (inner ℂ Ω) (DFunLike.congr_fun (ht (star A)).eq Ω)))

/-- A positive functional dominated by a state is represented by a unique positive
contraction in the commutant of the state's GNS representation (Bratteli and Robinson, Volume 1,
Theorem 2.3.19 [ref: bratteli_robinson_1]). -/
lemma radonNikodym_theorem (h : ∀ A, 0 ≤ A → φ A ≤ ω.extend A) :
    ∃! T : ω.extend.GNS →L[ℂ] ω.extend.GNS, 0 ≤ T ∧ ‖T‖ ≤ 1 ∧
      (∀ A, Commute T (π₀ A)) ∧ ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = φ A := by
  obtain ⟨V, hn, hv⟩ := exists_norm_le_one_apply_toPreGNS h
  have hc := commute_adjoint_comp_self_gnsStarAlgHom hv
  have he (A : 𝒜) : ⟪Ω, (V.adjoint.comp V) (π₀ A Ω)⟫_ℂ = φ A := by
    rw [comp_apply, adjoint_inner_right, gnsStarAlgHom_apply_toPreGNS, mul_one, hv, hv]
    simp [PositiveLinearMap.preGNS_inner_def]
  refine ⟨V.adjoint.comp V, ⟨V.isPositive_adjoint_comp_self.nonneg, ?_, hc, he⟩,
    fun T ht => eq_of_inner_of_commute_gnsStarAlgHom ht.2.2.1 hc fun A =>
      (ht.2.2.2 A).trans (he A).symm⟩
  rw [norm_adjoint_comp_self]
  exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans hn

/-! ## C. Statistical mixtures -/

variable {ρ σ : (ofCStarAlgebra 𝒜).State} {t : unitInterval}

/-- Each probability-weighted component of a mixture is represented by a unique
positive contraction in the commutant of the mixture’s GNS representation,
even at zero weight (see Bratteli and Robinson, Volume 1, Theorem 2.3.19
[ref: bratteli_robinson_1]). -/
lemma existsUnique_commute_gnsStarAlgHom_inner_of_mix (hm : Channel.mix ρ σ t = ω) :
    ∃! T : ω.extend.GNS →L[ℂ] ω.extend.GNS, 0 ≤ T ∧ ‖T‖ ≤ 1 ∧
      (∀ A, Commute T (π₀ A)) ∧
      ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = (t : ℂ) * ρ.extend A := by
  have ht : 0 ≤ (t : ℂ) := by exact_mod_cast t.property.1
  have hu : (t : ℂ) ≤ 1 := by exact_mod_cast t.property.2
  let φ : 𝒜 →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((t : ℂ) • ρ.extend.toLinearMap)
    fun A ha => mul_nonneg ht (map_nonneg ρ.extend ha)
  apply radonNikodym_theorem (φ := φ)
  intro A ha
  rw [← hm, extend_mix]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (map_nonneg σ.extend ha))

/-- The complement of the GNS operator representing one weighted component of a
two-state mixture represents the other weighted component. -/
lemma inner_sub_of_mix (hm : Channel.mix ρ σ t = ω)
    (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = (t : ℂ) * ρ.extend A) (A : 𝒜) :
    ⟪Ω, (1 - T) (π₀ A Ω)⟫_ℂ = (1 - (t : ℂ)) * σ.extend A := by
  rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, inner_sub_right,
    he, inner_gnsStarAlgHom, ← hm, extend_mix,
    add_sub_cancel_left]

/-- If a scalar insertion in one state’s GNS representation represents a nonzero
multiple of another state, the two states coincide. -/
lemma eq_of_inner_smul_one {c p : ℂ} (hp : p ≠ 0)
    (he : ∀ A, ⟪Ω, (c • (1 : ω.extend.GNS →L[ℂ] ω.extend.GNS)) (π₀ A Ω)⟫_ℂ =
      p * ρ.extend A) : ρ = ω := by
  simp only [smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    inner_smul_right, inner_gnsStarAlgHom] at he
  have hc : c = p := by simpa using he 1
  apply expectation_injective 𝒜
  funext A
  rw [expectation_apply, expectation_apply]
  exact mul_left_cancel₀ hp ((he A).symm.trans (by rw [hc]))

/-- Both components of a mixture with positive weights equal the mixture if a scalar
operator in its GNS representation represents the first weighted component. -/
lemma eq_of_mix_inner_smul_one
    (ht : 0 < (t : ℝ)) (hu : (t : ℝ) < 1) (hm : Channel.mix ρ σ t = ω) {c : ℂ}
    (he : ∀ A, ⟪Ω, (c • (1 : ω.extend.GNS →L[ℂ] ω.extend.GNS)) (π₀ A Ω)⟫_ℂ =
      (t : ℂ) * ρ.extend A) : ρ = ω ∧ σ = ω := by
  have hs := State.inner_sub_of_mix hm he
  have hu' : (1 : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne')
  refine ⟨State.eq_of_inner_smul_one (Complex.ofReal_ne_zero.mpr ht.ne') he,
    State.eq_of_inner_smul_one (c := 1 - c) hu' ?_⟩
  simpa only [sub_smul, one_smul] using hs

end ProbabilisticTheory.State
