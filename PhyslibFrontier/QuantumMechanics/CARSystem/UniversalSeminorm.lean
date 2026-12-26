/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import PhyslibFrontier.QuantumMechanics.CARSystem.Basic
/-!

# Universal seminorm for the canonical anticommutation relations

## i. Overview

A polynomial in Majorana fields can have different norms in different realizations.
Taking the supremum of these norms gives a bound that does not depend on a choice of
representation. This is the first step towards constructing the universal CAR algebra,
the C*-algebra of fermionic Majorana fields.

We take the supremum over CAR systems in unital C*-algebras in `Type` so that the systems
form a well-defined family. The resulting seminorm satisfies the C*-identity even before
we identify polynomials that agree in every such system.

## ii. Key results

- `CARSystem.evaluationSeminorm` : the norm of a polynomial evaluated in one CAR system.
- `CARSystem.universalSeminorm` : the supremum of these norms over all CAR systems.
- `CARSystem.norm_lift_le_universalSeminorm` : the universal seminorm bounds each evaluation norm.
- `CARSystem.universalSeminorm_le_iff` : a nonnegative bound holds for the universal seminorm
  exactly when it holds in every CAR system.
- `CARSystem.universalSeminorm_mul_le` : the universal seminorm is submultiplicative.
- `CARSystem.universalSeminorm_conjStar_mul_self` : the C*-identity for the universal seminorm.

## iii. Table of contents

- A. Universal bounds
- B. Products and adjoints

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1, equation (26) (self-adjoint fields),
  https://arxiv.org/pdf/math-ph/0511030#page=14. [ref: derezinski2006]
* Wikipedia contributors, Universal C*-algebra, section Alternative Approach (the supremum of the
  norms of a polynomial in the generators over all representations of the relations, which is a
  seminorm satisfying the C*-identity).
  <https://en.wikipedia.org/wiki/Universal_C*-algebra#Alternative_Approach>.
  [ref: wikipedia_universal_c_star_algebra]
* Wikipedia contributors, Majorana fermion, section Theory, which credits the concept to Majorana
  (1937). <https://en.wikipedia.org/wiki/Majorana_fermion#Theory>.
  [ref: wikipedia_majorana_fermion]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

open FreeAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-!

## A. Universal bounds

-/

/-- The seminorm of a field polynomial obtained by substitution in a CAR system.
Taking the supremum of these seminorms over all CAR systems gives `universalSeminorm`,
the starting point for constructing the universal CAR C*-algebra. -/
noncomputable def evaluationSeminorm
    (i : Σ (A : Type) (_ : CStarAlgebra A), CARSystem (innerₗ V) A) :
    Seminorm ℂ (FreeAlgebra ℂ V) :=
  letI := i.2.1
  (normSeminorm ℂ i.1).comp (lift ℂ (fun x => i.2.2 x)).toLinearMap

lemma bddAbove_range_evaluationSeminorm :
    BddAbove (Set.range (evaluationSeminorm (V := V))) := by
  refine Seminorm.bddAbove_range_iff.mpr fun p => ?_
  obtain ⟨C, _, h⟩ := exists_norm_lift_le.{_, 0} p
  exact ⟨C, Set.forall_mem_range.mpr fun ⟨A, inst, B⟩ => h A B⟩

/-- The supremum of the norms of a field polynomial over all CAR systems in unital
C*-algebras in `Type`. A polynomial that vanishes in every such system has seminorm zero.
This is the seminorm used to define a C*-algebra by generators and relations (Wikipedia, Universal
C*-algebra, section Alternative Approach). -/
noncomputable def universalSeminorm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Seminorm ℂ (FreeAlgebra ℂ V) :=
  ⨆ i, evaluationSeminorm i

variable (p q : FreeAlgebra ℂ V)

/-- The universal seminorm takes the supremum separately for each polynomial. -/
lemma universalSeminorm_apply :
    universalSeminorm V p = ⨆ i, evaluationSeminorm i p :=
  Seminorm.iSup_apply bddAbove_range_evaluationSeminorm

/-- In any CAR system, the norm of a field polynomial is at most its universal seminorm. -/
lemma norm_lift_le_universalSeminorm {A : Type} [inst : CStarAlgebra A]
    (B : CARSystem (innerₗ V) A) :
    ‖lift ℂ (fun x => B x) p‖ ≤ universalSeminorm V p := by
  rw [universalSeminorm_apply]
  exact le_ciSup (Seminorm.bddAbove_range_iff.mp bddAbove_range_evaluationSeminorm p)
    ⟨A, inst, B⟩

/-- A nonnegative bound is universal exactly when it holds in every CAR system. -/
lemma universalSeminorm_le_iff {C : ℝ} (hC : 0 ≤ C) :
    universalSeminorm V p ≤ C ↔ ∀ (A : Type) [CStarAlgebra A] (B : CARSystem (innerₗ V) A),
      ‖lift ℂ (fun x => B x) p‖ ≤ C := by
  refine ⟨fun h _ _ B => (norm_lift_le_universalSeminorm p B).trans h, fun h => ?_⟩
  rw [universalSeminorm_apply]
  exact Real.iSup_le (fun ⟨A, inst, B⟩ => h A B) hC

/-!

## B. Products and adjoints

-/

/-- The universal bound on a product is at most the product of the universal bounds. -/
lemma universalSeminorm_mul_le :
    universalSeminorm V (p * q) ≤ universalSeminorm V p * universalSeminorm V q := by
  apply (universalSeminorm_le_iff _ (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))).mpr
  intro A _ B
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_lift_le_universalSeminorm p B)
    (norm_lift_le_universalSeminorm q B) (norm_nonneg _) (apply_nonneg _ _))

/-- The C*-identity for polynomials in Majorana fields. -/
lemma universalSeminorm_conjStar_mul_self :
    universalSeminorm V ((conjStar p).unop * p) = universalSeminorm V p ^ 2 := by
  apply le_antisymm
  · apply (universalSeminorm_le_iff _ (sq_nonneg _)).mpr
    intro A _ B
    rw [map_mul, lift_conjStar, CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lift_le_universalSeminorm p B) _
  rw [← Real.le_sqrt (apply_nonneg _ _) (apply_nonneg _ _)]
  apply (universalSeminorm_le_iff _ (Real.sqrt_nonneg _)).mpr
  intro A _ B
  rw [Real.le_sqrt (norm_nonneg _) (apply_nonneg _ _), sq,
    ← CStarRing.norm_star_mul_self, ← lift_conjStar, ← map_mul]
  exact norm_lift_le_universalSeminorm _ B

end QuantumMechanics.CARSystem
