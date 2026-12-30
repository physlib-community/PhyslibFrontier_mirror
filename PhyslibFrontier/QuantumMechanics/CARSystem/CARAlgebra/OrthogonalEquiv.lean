/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import PhyslibFrontier.QuantumMechanics.CARSystem.CARAlgebra.Basic
/-!

# Orthogonal transformations of the CAR algebra

## i. Overview

Orthogonal changes of the real labels preserve the canonical anticommutation relations.
They therefore act on the universal CAR algebra even when a particular representation
has no unitary implementing the change. Reflection about a line is special: conjugating
by the Majorana field of a unit vector along the line implements it in every representation.

## ii. Key results

- `orthogonalEquiv` : the isomorphism induced by an orthogonal change of labels.
- `orthogonalEquiv_reflection` : the action of a line reflection by conjugation.
- `forall_apply_eq_iff_carSystem` : the criterion for unitary implementation.

## iii. Table of contents

- A. Orthogonal changes of labels
- B. Reflections and Majorana fields
- C. Hilbert space representations

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1 (the CAR for bounded self-adjoint fields),
  https://arxiv.org/pdf/math-ph/0511030#page=14. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARAlgebra

variable {V W Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-!

## A. Orthogonal changes of labels

-/

variable (T : V ≃ₗᵢ[ℝ] W)

/-- The isomorphism of CAR algebras induced by an orthogonal change of labels. -/
def orthogonalEquiv : CARAlgebra V ≃⋆ₐ[ℂ] CARAlgebra W :=
  StarAlgEquiv.ofStarAlgHom
    (lift ((carSystem W).comp T.toLinearMap (by intro x y; simp [innerₗ_apply_apply])))
    (lift ((carSystem V).comp T.symm.toLinearMap (by intro x y; simp [innerₗ_apply_apply])))
    (hom_ext fun x => by simp)
    (hom_ext fun x => by simp)

@[simp]
lemma orthogonalEquiv_carSystem (x : V) :
    orthogonalEquiv T (carSystem V x) = carSystem W (T x) :=
  lift_carSystem ((carSystem W).comp T.toLinearMap (by intro x y; simp [innerₗ_apply_apply])) x

@[simp]
lemma orthogonalEquiv_refl :
    orthogonalEquiv (LinearIsometryEquiv.refl ℝ V) = StarAlgEquiv.refl ℂ (CARAlgebra V) :=
  equiv_ext fun x => by simp

lemma orthogonalEquiv_trans (S : W ≃ₗᵢ[ℝ] Z) :
    orthogonalEquiv (T.trans S) = (orthogonalEquiv T).trans (orthogonalEquiv S) :=
  equiv_ext fun x => by simp

@[simp]
lemma orthogonalEquiv_symm : orthogonalEquiv T.symm = (orthogonalEquiv T).symm := by
  apply equiv_ext
  intro x
  apply (orthogonalEquiv T).injective
  simp

/-!

## B. Reflections and Majorana fields

-/

open Submodule
open scoped RealInnerProductSpace

/-- Fermion parity reverses the sign of every Majorana field. -/
lemma orthogonalEquiv_neg_carSystem (x : V) :
    orthogonalEquiv (LinearIsometryEquiv.neg ℝ) (carSystem V x) = -carSystem V x := by
  simp

/-- Fermion parity is an involution on the CAR algebra. -/
@[simp]
lemma orthogonalEquiv_neg_neg (a : CARAlgebra V) :
    orthogonalEquiv (LinearIsometryEquiv.neg ℝ)
      (orthogonalEquiv (LinearIsometryEquiv.neg ℝ) a) = a := by
  let P := orthogonalEquiv (LinearIsometryEquiv.neg ℝ (E := V))
  have h : P.trans P = StarAlgEquiv.refl ℂ (CARAlgebra V) := equiv_ext fun x => by simp [P]
  exact DFunLike.congr_fun h a

/-- Orthogonal changes of labels preserve fermion parity. -/
lemma orthogonalEquiv_neg_comm (a : CARAlgebra V) :
    orthogonalEquiv T (orthogonalEquiv (LinearIsometryEquiv.neg ℝ) a) =
      orthogonalEquiv (LinearIsometryEquiv.neg ℝ) (orthogonalEquiv T a) := by
  have h : (orthogonalEquiv (LinearIsometryEquiv.neg ℝ)).trans (orthogonalEquiv T) =
      (orthogonalEquiv T).trans (orthogonalEquiv (LinearIsometryEquiv.neg ℝ)) :=
    equiv_ext fun x => by simp
  exact DFunLike.congr_fun h a

variable {u : V}

/-- Conjugation by a normalized Majorana field reflects every label about its axis. -/
lemma carSystem_mul_carSystem_mul_carSystem (hu : ‖u‖ = 1) (x : V) :
    carSystem V u * carSystem V x * carSystem V u =
      carSystem V (reflection (ℝ ∙ u) x) := by
  have h := congrArg (· * carSystem V u) ((carSystem V).anticommutation_relation u x)
  rw [add_mul, mul_assoc (carSystem V x), (carSystem V).apply_mul_self_of_norm_eq_one hu,
    mul_one, smul_mul_assoc, one_mul, innerₗ_apply_apply] at h
  rw [reflection_singleton_apply, hu, RCLike.ofReal_one, one_pow, div_one, two_smul,
    map_sub, map_add,
    map_smul, eq_sub_iff_add_eq.mpr h, mul_smul, two_smul, Complex.coe_smul]

/-- Reflection about a line acts by conjugation with the Majorana field along the line. -/
lemma orthogonalEquiv_reflection (hu : ‖u‖ = 1) (a : CARAlgebra V) :
    orthogonalEquiv (reflection (ℝ ∙ u)) a = carSystem V u * a * carSystem V u := by
  let U : unitary (CARAlgebra V) := ⟨carSystem V u, by
    simp [Unitary.mem_iff, (carSystem V).apply_mul_self_of_norm_eq_one hu]⟩
  have he : orthogonalEquiv (reflection (ℝ ∙ u)) =
      Unitary.conjStarAlgAut ℂ (CARAlgebra V) U := by
    apply equiv_ext
    intro x
    simp [U, carSystem_mul_carSystem_mul_carSystem hu]
  simp [he, U]

/-- A hyperplane reflection combines fermion parity with conjugation by the Majorana
field normal to the hyperplane. -/
lemma orthogonalEquiv_reflection_orthogonal (hu : ‖u‖ = 1) (a : CARAlgebra V) :
    orthogonalEquiv (reflection (ℝ ∙ u)ᗮ) a =
      carSystem V u * orthogonalEquiv (LinearIsometryEquiv.neg ℝ) a * carSystem V u := by
  rw [reflection_orthogonal, orthogonalEquiv_trans, StarAlgEquiv.trans_apply,
    ← orthogonalEquiv_neg_comm, orthogonalEquiv_reflection hu]

/-- Two successive hyperplane reflections act by conjugation with a product of Majorana
fields in reverse order. -/
lemma orthogonalEquiv_reflection_orthogonal_trans {v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a : CARAlgebra V) :
    orthogonalEquiv ((reflection (ℝ ∙ u)ᗮ).trans (reflection (ℝ ∙ v)ᗮ)) a =
      (carSystem V v * carSystem V u) * a * star (carSystem V v * carSystem V u) := by
  rw [orthogonalEquiv_trans, StarAlgEquiv.trans_apply,
    orthogonalEquiv_reflection_orthogonal hv, ← orthogonalEquiv_neg_comm,
    orthogonalEquiv_reflection_orthogonal hu, orthogonalEquiv_neg_neg]
  simp [mul_assoc]

/-!

## C. Hilbert space representations

-/

variable? {H : Type} [QuantumHilbertSpace H] =>
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable? {K : Type} [QuantumHilbertSpace K] =>
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unitary implements an orthogonal change of labels exactly when it transforms
all the represented Majorana fields accordingly. -/
lemma forall_apply_eq_iff_carSystem (π : CARAlgebra V →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : CARAlgebra W →⋆ₐ[ℂ] (K →L[ℂ] K)) (U : H ≃ₗᵢ[ℂ] K) :
    (∀ a ψ, U (π a ψ) = ρ (orthogonalEquiv T a) (U ψ)) ↔
      ∀ x ψ, U (π (carSystem V x) ψ) = ρ (carSystem W (T x)) (U ψ) := by
  refine ⟨fun h x => by simpa using h (carSystem V x), fun h a ψ => ?_⟩
  have he : U.conjStarAlgEquiv.toStarAlgHom.comp π =
      ρ.comp (orthogonalEquiv T).toStarAlgHom := by
    apply hom_ext
    intro x
    ext v
    simp [h]
  simpa using DFunLike.congr_fun (DFunLike.congr_fun he a) (U ψ)

/-- In every Hilbert space representation the Majorana field along a unit vector
intertwines the representation with its reflection about that axis. -/
lemma apply_orthogonalEquiv_reflection (π : CARAlgebra V →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hu : ‖u‖ = 1) (a : CARAlgebra V) (ψ : H) :
    π (orthogonalEquiv (reflection (ℝ ∙ u)) a) (π (carSystem V u) ψ) =
      π (carSystem V u) (π a ψ) := by
  have h : π (orthogonalEquiv (reflection (ℝ ∙ u)) a) * π (carSystem V u) =
      π (carSystem V u) * π a := by
    rw [orthogonalEquiv_reflection hu, ← map_mul, mul_assoc,
      (carSystem V).apply_mul_self_of_norm_eq_one hu, mul_one, map_mul]
  exact DFunLike.congr_fun h ψ

end QuantumMechanics.CARAlgebra
