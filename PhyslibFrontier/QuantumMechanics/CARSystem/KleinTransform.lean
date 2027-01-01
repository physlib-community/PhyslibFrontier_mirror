/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.IsQuasiFree

/-!
# The Klein transformation of fermion fields

## i. Overview

Fermion fields of orthogonal labels anticommute. Let `Γ` be a self-adjoint operator that squares to
one and anticommutes with every field `B(x)`, such as the parity operator. The Klein transformation
replaces each field `B(x)` by `I Γ B(x)`, where `I` is the imaginary unit. The new fields again
obey the canonical anticommutation relations. A new field commutes with an old field of an
orthogonal label.

In a vector left unchanged by `Γ`, the new fields have the same correlations as the old ones. Hence
such a vector is quasi-free for the new fields if it is for the old ones.

## ii. Key results

- `CARSystem.kleinTransform` is the CAR system of the fields `I Γ B(x)`.
- `CARSystem.commute_apply_kleinTransform` says that an original field commutes with a transformed
  field of an orthogonal label.
- `CARSystem.IsQuasiFree.kleinTransform` says that a quasi-free vector left unchanged by `Γ` is
  also quasi-free for the new fields.

## iii. Table of contents

- A. The transformed fields
- B. Correlations

## iv. References

* Wikipedia contributors, Klein transformation (a redefinition of fields that changes whether they
  commute or anticommute), <https://en.wikipedia.org/wiki/Klein_transformation>.
  [ref: wikipedia_klein_transformation]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}

/-! ## A. The transformed fields -/

section Algebraic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (B : CARSystem g A) (Γ : A) (hs : IsSelfAdjoint Γ) (hu : Γ * Γ = 1)
  (ha : ∀ x, Γ * B x = -(B x * Γ))

include hu ha in
omit [StarModule ℂ A] in
private lemma smul_mul_apply_mul_smul_mul_apply (x y : V) :
    (I • (Γ * B x)) * (I • (Γ * B y)) = B x * B y := by
  rw [smul_mul_smul_comm, I_mul_I, neg_one_smul, mul_assoc, ← mul_assoc (B x),
    neg_eq_iff_eq_neg.1 (ha x).symm, neg_mul, mul_neg, neg_neg, mul_assoc, ← mul_assoc, hu, one_mul]

/-- The **Klein transformation** of the fields `B(x)` by a self-adjoint operator `Γ` that squares to
one and anticommutes with the fields. The new fields are `I Γ B(x)`, where `I` is the imaginary
unit. -/
def kleinTransform (hs : IsSelfAdjoint Γ) (hu : Γ * Γ = 1) (ha : ∀ x, Γ * B x = -(B x * Γ)) :
    CARSystem g A where
  toLinearMap := I • (LinearMap.mulLeft ℝ Γ).comp B.toLinearMap
  star_apply' x := by simp [star_smul, hs.star_eq, ha]
  anticommutation_relation' x y := by
    exact (congrArg₂ (· + ·) (smul_mul_apply_mul_smul_mul_apply B Γ hu ha x y)
      (smul_mul_apply_mul_smul_mul_apply B Γ hu ha y x)).trans (B.anticommutation_relation x y)

lemma kleinTransform_apply (x : V) : B.kleinTransform Γ hs hu ha x = I • (Γ * B x) := rfl

/-- The product of two Klein transformed fields is the product of the original fields. -/
lemma kleinTransform_mul_kleinTransform (x y : V) :
    B.kleinTransform Γ hs hu ha x * B.kleinTransform Γ hs hu ha y = B x * B y :=
  smul_mul_apply_mul_smul_mul_apply B Γ hu ha x y

/-- A field commutes with the Klein transform of a field of an orthogonal label. -/
lemma commute_apply_kleinTransform {x y : V} (h : g x y = 0) :
    Commute (B x) (B.kleinTransform Γ hs hu ha y) := by
  rw [kleinTransform_apply]
  refine Commute.smul_right ?_ _
  rw [commute_iff_eq, ← mul_assoc, neg_eq_iff_eq_neg.1 (ha x).symm, neg_mul,
    mul_assoc, B.apply_mul_apply_eq_neg h, mul_neg, neg_neg, mul_assoc]

/-- A product of an even number of Klein transformed fields is the product of the original fields,
and for an odd number there is an extra factor `I Γ`, with `I` the imaginary unit and `Γ` the
operator of the transformation. -/
lemma prod_map_kleinTransform (l : List V) :
    (l.map (B.kleinTransform Γ hs hu ha)).prod =
      if Even l.length then (l.map B).prod else I • (Γ * (l.map B).prod) := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => simp [kleinTransform_apply]
  | cons_cons x y l ih _ =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.even_add_one, not_not]
    rw [← mul_assoc, kleinTransform_mul_kleinTransform, ih]
    split_ifs
    · rw [mul_assoc]
    · have h : Commute (B x * B y) Γ := by
        rw [commute_iff_eq, mul_assoc, neg_eq_iff_eq_neg.1 (ha y).symm, mul_neg,
          ← mul_assoc, neg_eq_iff_eq_neg.1 (ha x).symm, neg_mul, neg_neg, mul_assoc]
      rw [mul_smul_comm, ← mul_assoc (B x * B y), h.eq, mul_assoc, mul_assoc (B x)]

end Algebraic

/-! ## B. Correlations -/

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {B : CARSystem g (H →L[ℂ] H)} {Γ : H →L[ℂ] H} (hs : IsSelfAdjoint Γ) (hu : Γ * Γ = 1)
  (ha : ∀ x, Γ * B x = -(B x * Γ)) {Ψ : H} (hΨ : Γ Ψ = Ψ)

include hΨ in
/-- In a vector left unchanged by the operator `Γ` of a Klein transformation, the transformed
fields have the same correlations as the original ones. -/
lemma inner_prod_kleinTransform (l : List V) :
    ⟪Ψ, (l.map (B.kleinTransform Γ hs hu ha)).prod Ψ⟫_ℂ = ⟪Ψ, (l.map B).prod Ψ⟫_ℂ := by
  rw [prod_map_kleinTransform]
  split_ifs with h
  · rfl
  rw [smul_apply, inner_smul_right, mul_apply_eq_comp,
    ← hs.isSymmetric.apply_clm, hΨ,
    B.inner_prod_eq_zero_of_apply_eq_self hs ha hΨ l (Nat.not_even_iff_odd.1 h), mul_zero]

include hΨ in
/-- A quasi-free vector left unchanged by the operator `Γ` of a Klein transformation is quasi-free
for the transformed fields. -/
lemma IsQuasiFree.kleinTransform (h : B.IsQuasiFree Ψ) :
    (B.kleinTransform Γ hs hu ha).IsQuasiFree Ψ where
  norm_eq_one := h.norm_eq_one
  wick_rule x l := by
    have h₂ (y : V) : (B.kleinTransform Γ hs hu ha).twoPointFunction Ψ x y =
        B.twoPointFunction Ψ x y := by
      simp only [twoPointFunction_eq_inner, ← mul_apply_eq_comp,
        kleinTransform_mul_kleinTransform]
    have hx := inner_prod_kleinTransform hs hu ha hΨ (x :: l)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at hx
    simp only [h₂, inner_prod_kleinTransform hs hu ha hΨ]
    exact hx.trans (h.wick_rule x l)

end QuantumMechanics.CARSystem
