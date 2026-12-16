/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Operator.Extend
public import PhyslibFrontier.QuantumMechanics.CARSystem.Basic
/-!

# Extension of fields from a dense set of labels

## i. Overview

Fermionic fields are often known only for convenient labels, such as finite superpositions of modes.
In a C*-algebra this is enough to fix all fields. The canonical anticommutation relations (CAR) give
`‖B(x)‖ ≤ ‖x‖`, so the fields depend continuously on their labels. Fields given on a dense set of
labels therefore extend to every label, and the extended fields satisfy the same relations.

## ii. Key results

- `CARSystem.extendOfDenseRange` : fields on a dense set of labels extend to all labels.
- `CARSystem.extendOfDenseRange_apply` : the extended fields agree with the given ones.

## iii. Table of contents

- A. Extension from a dense set of labels

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1 (representations of the CAR over a Euclidean space),
  https://arxiv.org/pdf/math-ph/0511030#page=14. [ref: derezinski2006]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open scoped InnerProductSpace

variable {W E 𝒜 : Type*} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CStarAlgebra 𝒜] {g : LinearMap.BilinForm ℝ W}
  (B : CARSystem g 𝒜) (T : W →ₗ[ℝ] E) (h : ∀ x y, g x y = ⟪T x, T y⟫_ℝ)

/-!

## A. Extension from a dense set of labels

-/

include h in
/-- The continuous extension of the field map agrees with the given fields. Here `T` identifies
their labels with vectors of a real inner product space. No field is larger than its label, so the
extension exists. -/
lemma toLinearMap_extendOfNorm_apply (hT : DenseRange T) (x : W) :
    B.toLinearMap.extendOfNorm T (T x) = B x := by
  refine LinearMap.extendOfNorm_eq hT ⟨1, fun y => ?_⟩ x
  rw [one_mul]
  refine le_of_sq_le_sq ((B.norm_apply_sq_le y).trans_eq ?_) (norm_nonneg _)
  rw [h, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- Fields given on a dense set of labels extend to every label by continuity. Here `T` embeds the
given labels densely in the real inner product space of all labels. -/
def extendOfDenseRange (hT : DenseRange T) : CARSystem (innerₗ E) 𝒜 where
  toLinearMap := B.toLinearMap.extendOfNorm T
  star_apply' x := by
    refine hT.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
    simp [B.toLinearMap_extendOfNorm_apply T h hT]
  anticommutation_relation' x y := by
    refine hT.induction_on₂ (p := fun x y => B.toLinearMap.extendOfNorm T x *
      B.toLinearMap.extendOfNorm T y + B.toLinearMap.extendOfNorm T y *
      B.toLinearMap.extendOfNorm T x = (2 * innerₗ E x y : ℂ) • 1)
      (isClosed_eq (by fun_prop) ?_) (fun v w => ?_) x y
    · simp only [innerₗ_apply_apply]
      fun_prop
    · rw [B.toLinearMap_extendOfNorm_apply T h hT, B.toLinearMap_extendOfNorm_apply T h hT,
        B.anticommutation_relation, h, innerₗ_apply_apply]

/-- The extended fields agree with the given ones. -/
@[simp]
lemma extendOfDenseRange_apply (hT : DenseRange T) (x : W) :
    B.extendOfDenseRange T h hT (T x) = B x :=
  B.toLinearMap_extendOfNorm_apply T h hT x

end QuantumMechanics.CARSystem
