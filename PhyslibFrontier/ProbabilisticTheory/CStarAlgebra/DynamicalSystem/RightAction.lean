/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Complex.PeriodicStrip
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.VonNeumannAlgebra.Commutant
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.ModularConjugation

/-!
# The right action in thermal equilibrium

## i. Overview

In the GNS space of a KMS state, modular conjugation turns the represented algebra
into a commuting right action. An equilibrium mixture has a positive operator in
the GNS commutant for each weighted component. Commutation with the right action
characterizes components in equilibrium at the same inverse temperature.

Tomita's commutation theorem says that the commutant of the represented algebra consists of the
weak operator limits of the right action. It follows that a component is in equilibrium exactly
when its operator is a central observable of the weak operator closure.

## ii. Key results

* `CStarDynamicalSystem.IsKMSState.rightAction` gives the right action.
* `CStarDynamicalSystem.IsKMSState.isKMSState_iff_commute_rightAction` characterizes
  equilibrium for states represented by self-adjoint operators in the GNS commutant.
* `CStarDynamicalSystem.IsKMSState.tomita_commutation_theorem` is
  Tomita's commutation theorem.
* `CStarDynamicalSystem.IsKMSState.isKMSState_iff_mem_gnsWeakClosure` identifies the
  equilibrium components with operators in the weak operator closure of the representation.

## iii. Table of contents

- A. Right action on the equilibrium Hilbert space
- B. The commutation theorem
- C. Equilibrium components

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.2, Theorem 2.5.14](https://doi.org/10.1007/978-3-662-02520-8_2) (the Tomita–Takesaki
  theorem). [ref: bratteli_robinson_1]
-/

@[expose] public section

namespace CStarDynamicalSystem

open ProbabilisticTheory Constants Complex
open scoped CStarAlgebra ComplexOrder InnerProductSpace ComplexConjugate Topology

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

lemma IsKMSState.rightAction_add (A B : 𝒜) :
    h.rightAction (A + B) = h.rightAction A + h.rightAction B := by
  ext x
  simp [h.rightAction_apply]

lemma IsKMSState.rightAction_smul (c : ℂ) (A : 𝒜) :
    h.rightAction (c • A) = c • h.rightAction A := by
  ext x
  simp [h.rightAction_apply, star_smul]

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

/-- The operators of the right action on the GNS space of a KMS state form a ⋆-algebra. -/
noncomputable def IsKMSState.rightActionStarSubalgebra :
    StarSubalgebra ℂ (ω.extend.GNS →L[ℂ] ω.extend.GNS) where
  carrier := Set.range h.rightAction
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨B * A, h.rightAction_mul B A⟩
  one_mem' := ⟨1, h.rightAction_one⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A + B, h.rightAction_add A B⟩
  zero_mem' := ⟨0, by simpa using h.rightAction_smul 0 0⟩
  algebraMap_mem' c := ⟨c • 1, by
    rw [h.rightAction_smul, h.rightAction_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨A, rfl⟩
    exact ⟨star A, h.rightAction_star A⟩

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

/-! ## B. The commutation theorem -/

open ContinuousLinearMapWOT

private lemma IsKMSState.inner_half_shift_eq_neg {x : ω.extend.GNS}
    (hl : ∀ A : 𝒜, ⟪x, π₀ (star A) Ω⟫_ℂ = -⟪π₀ A Ω, x⟫_ℂ)
    (hr : ∀ A : 𝒜, ⟪x, h.rightAction A Ω⟫_ℂ = ⟪h.rightAction (star A) Ω, x⟫_ℂ)
    {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f) (ha : ∀ t : ℝ, f t = τ t A) :
    ⟪x, π₀ (f δ) Ω⟫_ℂ = -⟪x, π₀ (f (-δ)) Ω⟫_ℂ := by
  have hstar : Differentiable ℂ fun z => star (f (conj z)) := fun z =>
    differentiableAt_star_conj_iff.mpr (hf _)
  have hδ : conj δ = -δ := by simp [map_ofNat, neg_div]
  have hleft : h.rightAction (star A) Ω = π₀ (star (f (-δ))) Ω := by
    rw [h.rightAction_apply_one (A := star A) hstar
      (fun s => by rw [conj_ofReal, ha, map_star]), hδ]
  rw [← h.rightAction_apply_one hf ha, hr, hleft, ← inner_conj_symm, hl, map_neg,
    inner_conj_symm]

include h in
lemma IsKMSState.inner_rightAction_eq_inner_rightAction_star_of_re_eq_zero {x : ω.extend.GNS}
    (hr : ∀ A : 𝒜, IsSelfAdjoint A → (⟪x, I • h.rightAction A Ω⟫_ℂ).re = 0) (A : 𝒜) :
    ⟪x, h.rightAction A Ω⟫_ℂ = ⟪h.rightAction (star A) Ω, x⟫_ℂ := by
  refine ComplexStarModule.eq_of_forall_isSelfAdjoint_of_I_smul (c := I)
    (f := fun A => ⟪x, h.rightAction A Ω⟫_ℂ) (g := fun A => ⟪h.rightAction (star A) Ω, x⟫_ℂ)
    (fun A B => by simp [h.rightAction_add, inner_add_right])
    (fun A B => by simp [h.rightAction_add, inner_add_left])
    (fun A => ?_) (fun A => ?_) (fun B hB => ?_) A
  · rw [h.rightAction_smul, _root_.smul_apply, inner_smul_right]
  · simp only [star_smul, star_def, conj_I, h.rightAction_smul, _root_.smul_apply,
      inner_smul_left, map_neg, neg_neg]
  · have h0 := hr B hB
    rw [inner_smul_right, I_mul_re, neg_eq_zero, ← conj_eq_iff_im, inner_conj_symm] at h0
    rw [hB.star_eq]
    exact h0.symm

include h in
lemma IsKMSState.inner_gnsStarAlgHom_apply_one_eq_zero {x : ω.extend.GNS}
    (hl : ∀ A : 𝒜, ⟪x, π₀ (star A) Ω⟫_ℂ = -⟪π₀ A Ω, x⟫_ℂ)
    (hr : ∀ A : 𝒜, ⟪x, h.rightAction A Ω⟫_ℂ = ⟪h.rightAction (star A) Ω, x⟫_ℂ)
    {A : 𝒜} {f : ℂ → 𝒜} (hf : Differentiable ℂ f) (ha : ∀ t : ℝ, f t = τ t A) :
    ⟪x, π₀ A Ω⟫_ℂ = 0 := by
  have hg : Differentiable ℂ fun z => ⟪x, π₀ (f z) Ω⟫_ℂ :=
    (innerSL ℂ x ∘L (ContinuousLinearMap.apply ℂ _ Ω) ∘L
      ⟨ω.extend.gnsStarAlgHom.toAlgHom.toLinearMap, map_continuous π₀⟩).differentiable.comp hf
  have h0 := congrFun (eq_zero_of_half_shift_eq_neg (a := ℏ * β) hg
    (isBounded_image_strip_inner_gnsStarAlgHom ω hf ha x 0 (2 * (ℏ * β))) fun t => by
    have hat (s : ℝ) : f (s + t) = τ s (f t) := by
      rw [add_comm, apply_add_ofReal_of_differentiable hf ha, ha]
    have he := h.inner_half_shift_eq_neg hl hr (f := fun z => f (z + t))
      (hf.comp (differentiable_id.add_const _)) hat
    rwa [show (t : ℂ) + (ℏ * β : ℝ) * I / 2 = δ + t by push_cast; ring,
      show (t : ℂ) - (ℏ * β : ℝ) * I / 2 = -δ + t by push_cast; ring]) 0
  have hf0 : f 0 = A := by simpa using ha 0
  simpa only [hf0, Pi.zero_apply] using h0

/-- On the GNS space of a KMS state, zero is the only vector whose inner product has zero real part
with every image of the GNS vector under a self-adjoint operator of the left action, and with the
imaginary unit times every such image under the right action. -/
lemma IsKMSState.eq_zero_of_re_inner_eq_zero {x : ω.extend.GNS}
    (hl : ∀ A : 𝒜, IsSelfAdjoint A → (⟪x, π₀ A Ω⟫_ℂ).re = 0)
    (hr : ∀ A : 𝒜, IsSelfAdjoint A → (⟪x, I • h.rightAction A Ω⟫_ℂ).re = 0) : x = 0 := by
  have hd := ω.denseRange_gnsStarAlgHom_apply_one.comp
    τ.dense_isEntireAnalytic.denseRange_subtypeVal
    ((map_continuous π₀).clm_apply continuous_const)
  refine inner_self_eq_zero.mp (hd.induction_on (p := fun y => ⟪x, y⟫_ℂ = 0) x
    (isClosed_eq (by fun_prop) continuous_const) ?_)
  rintro ⟨A, f, hf, ha⟩
  exact h.inner_gnsStarAlgHom_apply_one_eq_zero
    (ω.inner_gnsStarAlgHom_star_apply_one_eq_neg_of_re_eq_zero hl)
    (h.inner_rightAction_eq_inner_rightAction_star_of_re_eq_zero hr) hf ha

variable {S T : ω.extend.GNS →L[ℂ] ω.extend.GNS}

/-- On the GNS space of a KMS state, operators commuting with the right action commute with
operators commuting with the left action. -/
lemma IsKMSState.commute_of_commute_rightAction (hS : ∀ A, Commute S (h.rightAction A))
    (hT : ∀ A, Commute T (π₀ A)) : Commute S T := by
  refine (StarSubalgebra.commute_of_mem_centralizer_of_cyclic (M := ω.extend.gnsStarAlgHom.range)
    (N := h.rightActionStarSubalgebra) («Ω» := Ω) (x := T) (y := S) ?_ ?_ ?_ ?_ ?_).symm
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact (h.commute_rightAction_gnsStarAlgHom B A).symm
  · refine ω.denseRange_gnsStarAlgHom_apply_one.mono ?_
    rintro _ ⟨A, rfl⟩
    exact ⟨π₀ A, ⟨A, rfl⟩, rfl⟩
  · refine fun x hl hr => h.eq_zero_of_re_inner_eq_zero
      (fun A hA => hl _ ⟨A, rfl⟩ (hA.map π₀)) (fun A hA => hr _ ⟨A, rfl⟩ ?_)
    rw [IsSelfAdjoint, ← h.rightAction_star, hA.star_eq]
  · rintro _ ⟨A, rfl⟩
    exact (hT A).symm.eq
  · rintro _ ⟨A, rfl⟩
    exact (hS A).symm.eq

/-- The weak operator closure of the GNS representation of a KMS state is the commutant of its
right action. -/
lemma IsKMSState.mem_gnsWeakClosure_iff_commute_rightAction :
    ofCLM S ∈ ω.gnsWeakClosure ↔ ∀ A, Commute S (h.rightAction A) := by
  rw [State.mem_gnsWeakClosure_iff]
  refine ⟨fun hS A => commute_of_mem_closure
    (s := Set.range π₀) (Set.forall_mem_range.mpr fun B =>
      (h.commute_rightAction_gnsStarAlgHom A B).symm)
    (by rwa [← Set.range_comp]), fun hS => ?_⟩
  refine closure_mono ?_
    (ω.extend.gnsStarAlgHom.range.vonNeumann_density_theorem
      (S := S) fun T hT => ?_)
  · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, rfl⟩
  · exact (h.commute_of_commute_rightAction hS fun A => (hT _ ⟨A, rfl⟩).symm).symm.eq

/-- **Tomita's commutation theorem** says that the commutant of the GNS representation of a KMS
state is the weak operator closure of its right action. -/
lemma IsKMSState.tomita_commutation_theorem :
    (∀ A, Commute T (π₀ A)) ↔
      ofCLM T ∈ closure (Set.range fun A => ofCLM (h.rightAction A)) := by
  refine ⟨fun hT => ?_, fun hT A => ?_⟩
  · refine closure_mono ?_ (h.rightActionStarSubalgebra
      |>.vonNeumann_density_theorem (S := T) fun S hS => ?_)
    · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
      exact ⟨A, rfl⟩
    · exact h.commute_of_commute_rightAction (fun A => (hS _ ⟨A, rfl⟩).symm) hT
  · exact commute_of_mem_closure (s := Set.range h.rightAction)
      (Set.forall_mem_range.mpr fun B => h.commute_rightAction_gnsStarAlgHom B A)
      (by rwa [← Set.range_comp])

/-! ## C. Equilibrium components -/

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

include h in
/-- A state represented up to nonzero scale by a self-adjoint operator in the
GNS commutant of a KMS state is in equilibrium at the same inverse temperature
exactly when the operator lies in the weak operator closure of the GNS representation. -/
lemma IsKMSState.isKMSState_iff_mem_gnsWeakClosure (hp : p ≠ 0)
    (hs : IsSelfAdjoint T) (hc : ∀ A, Commute T (π₀ A))
    (he : ∀ A, ⟪Ω, T (π₀ A Ω)⟫_ℂ = p * ρ.extend A) :
    τ.IsKMSState β ρ ↔ ContinuousLinearMapWOT.ofCLM T ∈ ω.gnsWeakClosure :=
  (h.isKMSState_iff_commute_rightAction hp hs hc he).trans
    h.mem_gnsWeakClosure_iff_commute_rightAction.symm

end CStarDynamicalSystem
