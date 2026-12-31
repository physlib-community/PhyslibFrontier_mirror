/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.ModularConjugation

/-!
# The right action in thermal equilibrium

## i. Overview

In the GNS space of a KMS state, modular conjugation turns the represented algebra
into a commuting right action. An equilibrium mixture has a positive operator in
the GNS commutant for each weighted component. Commutation with the right action
characterizes components in equilibrium at the same inverse temperature.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState.rightAction` gives the right action.
* `CStarDynamicalSystem.IsKMSState.isKMSState_iff_commute_rightAction` characterizes
  equilibrium for states represented by self-adjoint operators in the GNS commutant.

## iii. Table of contents

- A. Right action on the equilibrium Hilbert space
- B. Equilibrium components

## iv. References

* None.
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Constants Complex
open scoped CStarAlgebra ComplexOrder InnerProductSpace

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {τ : CStarDynamicalSystem 𝒜} {β : ℝ} {ω : (ofCStarAlgebra 𝒜).State}
  (h : τ.IsKMSState β ω)

local notation "Ω" => (ω.extend.toPreGNS 1 : ω.extend.GNS)
local notation "π₀" => ω.extend.gnsStarAlgHom
local notation "δ" => (I * ℏ * β / 2 : ℂ)

/-! ## A. Right action on the equilibrium Hilbert space -/

section

local notation "J" => h.modularConjugation

include h

/-- The right action of an operator on the GNS space of an equilibrium state. -/
noncomputable def IsKMSState.rightAction (A : 𝒜) : ω.extend.GNS →L[ℂ] ω.extend.GNS where
  toFun x := J (π₀ (star A) (J x))
  map_add' x y := by simp
  map_smul' c x := by simp
  cont := h.continuous_modularConjugation.comp ((π₀ (star A)).continuous.comp
    h.continuous_modularConjugation)

lemma IsKMSState.rightAction_apply (A : 𝒜) (x : ω.extend.GNS) :
    h.rightAction A x = J (π₀ (star A) (J x)) := rfl

@[simp] lemma IsKMSState.rightAction_one : h.rightAction 1 = 1 := by
  ext x
  rw [h.rightAction_apply, star_one, map_one]
  exact h.modularConjugation_modularConjugation x

/-- The right action on the GNS space of a KMS state reverses the order
of operator products. -/
lemma IsKMSState.rightAction_mul (A B : 𝒜) :
    h.rightAction (A * B) = h.rightAction B * h.rightAction A := by
  ext x
  simp [h.rightAction_apply]

/-- The right action on the GNS space of a KMS state preserves adjoints. -/
lemma IsKMSState.rightAction_star (A : 𝒜) : h.rightAction (star A) = star (h.rightAction A) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    h.rightAction_apply, h.rightAction_apply, star_star, map_star,
    ContinuousLinearMap.star_eq_adjoint, h.inner_modularConjugation_left,
    ← ContinuousLinearMap.adjoint_inner_left]
  simpa only [h.modularConjugation_modularConjugation] using
    (h.inner_modularConjugation (J x) ((π₀ A).adjoint (J y))).symm

/-- The right action of an analytic operator on the equilibrium vector gives the
GNS vector of the operator evolved halfway across the KMS strip. -/
lemma IsKMSState.rightAction_apply_one {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) : h.rightAction A Ω = π₀ (f δ) Ω := by
  rw [h.rightAction_apply, h.modularConjugation_one, h.modularConjugation_apply_star hf ha]

/-- The right action of an operator evolved halfway across the KMS strip gives
its full imaginary time shift on the equilibrium vector. -/
lemma IsKMSState.rightAction_half_shift_apply_one {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) : h.rightAction (f δ) Ω = π₀ (f (I * ℏ * β)) Ω := by
  simpa only [Function.comp_apply, id_eq, add_halves] using
    h.rightAction_apply_one (A := f δ) (hf.comp (differentiable_id.const_add δ))
      (fun t => apply_add_ofReal_of_differentiable hf ha δ t)

lemma IsKMSState.rightAction_star_half_shift_apply_one {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (ha : ∀ t : ℝ, f t = τ t A) : star (h.rightAction (f δ)) Ω = π₀ (star A) Ω := by
  rw [← h.rightAction_star, h.rightAction_apply, star_star, h.modularConjugation_one,
    ← h.modularConjugation_apply_star hf ha, h.modularConjugation_modularConjugation]

/-- Left and right actions commute in the GNS representation of a KMS state. -/
lemma IsKMSState.commute_rightAction_gnsStarAlgHom (A B : 𝒜) :
    Commute (h.rightAction A) (π₀ B) := by
  have hc (x : ω.extend.GNS) : Continuous (fun C => h.rightAction C x) :=
    h.continuous_modularConjugation.comp (((map_continuous π₀).comp continuous_star).clm_apply
      continuous_const)
  apply ContinuousLinearMap.ext
  intro x
  show h.rightAction A (π₀ B x) = π₀ B (h.rightAction A x)
  refine τ.dense_isEntireAnalytic.denseRange_subtypeVal.induction_on A
    (isClosed_eq (hc _) ((π₀ B).continuous.comp (hc x))) ?_
  rintro ⟨C, f, hf, ha⟩
  refine ω.denseRange_gnsStarAlgHom_apply_one.induction_on x
    (isClosed_eq ((h.rightAction C).continuous.comp (π₀ B).continuous)
      ((π₀ B).continuous.comp (h.rightAction C).continuous)) ?_
  intro D
  have he := h.modularConjugation_star_apply hf ha (B * D)
  rw [map_mul] at he
  exact he.trans (congrArg (π₀ B) (h.modularConjugation_star_apply hf ha D).symm)

/-- The GNS vector of a KMS state is cyclic for its right action. -/
lemma IsKMSState.denseRange_rightAction_apply_one : DenseRange (fun A => h.rightAction A Ω) := by
  simp only [h.rightAction_apply, h.modularConjugation_one]
  have hd := ω.denseRange_gnsStarAlgHom_apply_one.comp
    (show Function.Surjective (star : 𝒜 → 𝒜) from star_involutive.surjective).denseRange
    ((map_continuous π₀).clm_apply continuous_const)
  have hj : Function.Surjective J := fun x => ⟨J x, h.modularConjugation_modularConjugation x⟩
  exact hj.denseRange.comp hd h.continuous_modularConjugation

variable {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

lemma IsKMSState.commute_rightAction_of_commute_modularConjugation (hc : ∀ A, Commute T (π₀ A))
    (hj : Function.Commute T J) (A : 𝒜) : Commute T (h.rightAction A) := by
  apply ContinuousLinearMap.ext
  intro x
  have he : T (π₀ (star A) (J x)) = π₀ (star A) (T (J x)) :=
    DFunLike.congr_fun (hc (star A)).eq _
  show T (h.rightAction A x) = h.rightAction A (T x)
  rw [h.rightAction_apply, h.rightAction_apply, hj _, he, hj _]

end

/-! ## B. Equilibrium components -/

variable {T : ω.extend.GNS →L[ℂ] ω.extend.GNS}
  {ρ : (ofCStarAlgebra 𝒜).State} {p : ℂ}

include h in
/-- A state represented up to nonzero scale by an operator commuting with both
GNS actions of an equilibrium state is in equilibrium at the same inverse temperature. -/
lemma IsKMSState.isKMSState_of_commute_rightAction (hp : p ≠ 0)
    (hc : ∀ A, Commute T (π₀ A)) (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A)
    (hr : ∀ A, Commute T (h.rightAction A)) : τ.IsKMSState β ρ := by
  refine (isKMSState_iff_inner_mul_apply hp hc he).mpr ?_
  intro A B f hf hb
  let R := h.rightAction (f (I * ℏ * β / 2))
  have hm : T (π₀ A (R Ω)) = R (T (π₀ A Ω)) :=
    DFunLike.congr_fun (((hr _).symm.mul_right (h.commute_rightAction_gnsStarAlgHom _ A)).symm.eq) Ω
  rw [map_mul]
  show ⟪Ω, T (π₀ A (π₀ (f (I * ℏ * β)) Ω))⟫_ℂ = _
  rw [← h.rightAction_half_shift_apply_one hf hb, hm, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, h.rightAction_star_half_shift_apply_one hf hb,
    map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A state represented up to nonzero scale by a self-adjoint operator in the
GNS commutant of a KMS state is in equilibrium at the same inverse temperature
exactly when the operator also commutes with the right action. -/
lemma IsKMSState.isKMSState_iff_commute_rightAction (hp : p ≠ 0)
    (hs : IsSelfAdjoint T) (hc : ∀ A, Commute T (π₀ A))
    (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A) :
    τ.IsKMSState β ρ ↔ ∀ A, Commute T (h.rightAction A) :=
  ⟨fun hr => h.commute_rightAction_of_commute_modularConjugation hc
    (h.commute_modularConjugation_of_isKMSState hs hc he hr),
    h.isKMSState_of_commute_rightAction hp hc he⟩

end CStarDynamicalSystem
