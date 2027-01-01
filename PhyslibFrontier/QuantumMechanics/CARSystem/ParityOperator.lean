/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.TwoPointFunction

/-!
# The fermion parity operator of finitely many modes

## i. Overview

Take finitely many fermion modes, with complex one-particle labels. Each mode has two Majorana
fields, those of a real and of an imaginary unit amplitude. Their product times `-I`, where `I` is
the imaginary unit, is the parity of the mode. It is a self-adjoint operator that squares to one.
The parities of all modes commute, and their product is the parity operator of the system. It
anticommutes with every field.

In the vacuum, multiplying the label of a field by `I` multiplies the vector the field creates
from the vacuum by `I`. The parity operator leaves the vacuum unchanged.

## ii. Key results

- `CARSystem.parityOperator` is the product of the parities of all modes.
- `CARSystem.parityOperator_mul_apply` says that it anticommutes with every field.
- `CARSystem.parityOperator_apply_eq_self_of_twoPointFunction_eq_inner` says that it leaves the
  vacuum unchanged.

## iii. Table of contents

- A. The parity of one mode
- B. The parity operator
- C. The vacuum

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and
  Anticommutation Relations, section 4.1 (the product of the fields of an orthonormal basis),
  https://arxiv.org/pdf/math-ph/0511030#page=15. [ref: derezinski2006]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace

variable {n : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (B : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n))) A)

/-! ## A. The parity of one mode -/

/-- The parity of a fermion mode, `-I` times the product of its two Majorana fields, where `I` is
the imaginary unit. -/
def modeParity (i : Fin n) : A :=
  (-I) • (B (EuclideanSpace.single i 1) * B (EuclideanSpace.single i I))

lemma modeParity_apply (i : Fin n) :
    B.modeParity i =
      (-I) • (B (EuclideanSpace.single i 1) * B (EuclideanSpace.single i I)) := rfl

/-- The two Majorana fields of a mode anticommute. -/
lemma apply_single_I_mul_apply_single_one (i : Fin n) :
    B (EuclideanSpace.single i I) * B (EuclideanSpace.single i 1) =
      -(B (EuclideanSpace.single i 1) * B (EuclideanSpace.single i I)) :=
  B.apply_mul_apply_eq_neg (by simp [PiLp.inner_apply, Complex.inner, apply_ite])

/-- The parity of a mode is self-adjoint. -/
lemma star_modeParity [StarModule ℂ A] (i : Fin n) : star (B.modeParity i) = B.modeParity i := by
  simp [modeParity, star_smul, apply_single_I_mul_apply_single_one]

/-- The parity of a mode squares to one. -/
lemma modeParity_mul_self (i : Fin n) : B.modeParity i * B.modeParity i = 1 := by
  have h₁ : B (EuclideanSpace.single i 1) * B (EuclideanSpace.single i 1) = 1 :=
    B.apply_mul_self_of_norm_eq_one (by simp)
  have h₂ : B (EuclideanSpace.single i I) * B (EuclideanSpace.single i I) = 1 :=
    B.apply_mul_self_of_norm_eq_one (by simp)
  rw [modeParity, smul_mul_smul_comm, neg_mul_neg, I_mul_I, neg_one_smul, mul_assoc,
    ← mul_assoc (B (EuclideanSpace.single i I)), apply_single_I_mul_apply_single_one, neg_mul,
    mul_neg, neg_neg, mul_assoc, h₂, mul_one, h₁]

/-- The parity of a mode commutes with the fields that have no amplitude in that mode. -/
lemma commute_modeParity_apply {i : Fin n} {x : EuclideanSpace ℂ (Fin n)} (hx : x i = 0) :
    Commute (B.modeParity i) (B x) := by
  have h (z : ℂ) : B (EuclideanSpace.single i z) * B x =
      -(B x * B (EuclideanSpace.single i z)) :=
    B.apply_mul_apply_eq_neg
      (by simp [PiLp.inner_apply, Complex.inner, apply_ite, hx])
  refine Commute.smul_left ?_ _
  rw [commute_iff_eq, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]

/-- The parities of different modes commute. -/
lemma commute_modeParity_modeParity (i j : Fin n) :
    Commute (B.modeParity i) (B.modeParity j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact ((B.commute_modeParity_apply (by simp [h.symm])).mul_right
      (B.commute_modeParity_apply (by simp [h.symm]))).symm.smul_left _ |>.symm

/-- The parity of a mode anticommutes with the fields of that mode. -/
lemma modeParity_mul_apply_single (i : Fin n) (z : ℂ) :
    B.modeParity i * B (EuclideanSpace.single i z) =
      -(B (EuclideanSpace.single i z) * B.modeParity i) := by
  have hz : EuclideanSpace.single i z =
      z.re • EuclideanSpace.single i 1 + z.im • EuclideanSpace.single i I := by
    ext j
    by_cases h : j = i <;> simp [h]
  have h₁ : B.modeParity i * B (EuclideanSpace.single i 1) =
      -(B (EuclideanSpace.single i 1) * B.modeParity i) := by
    simp only [modeParity, smul_mul_assoc, mul_smul_comm, ← smul_neg]
    rw [mul_assoc, apply_single_I_mul_apply_single_one, mul_neg]
  have h₂ : B.modeParity i * B (EuclideanSpace.single i I) =
      -(B (EuclideanSpace.single i I) * B.modeParity i) := by
    simp only [modeParity, smul_mul_assoc, mul_smul_comm, ← smul_neg]
    rw [← mul_assoc (B (EuclideanSpace.single i I)), apply_single_I_mul_apply_single_one,
      neg_mul, neg_neg]
  rw [hz, map_add, map_smul, map_smul]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h₁, h₂, smul_neg, neg_add]

/-! ## B. The parity operator -/

/-- The parity operator of finitely many fermion modes, the product of the parities of all modes. -/
def parityOperator : A := (List.ofFn fun i => B.modeParity i).prod

lemma parityOperator_eq_prod : B.parityOperator = (List.ofFn fun i => B.modeParity i).prod := rfl

private lemma commute_modeParity_prod (i : Fin n) (l : List (Fin n)) :
    Commute (B.modeParity i) (l.map B.modeParity).prod := by
  refine Commute.list_prod_right _ _ fun a ha => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  exact B.commute_modeParity_modeParity i j

private lemma prod_modeParity_mul_self (l : List (Fin n)) :
    (l.map B.modeParity).prod * (l.map B.modeParity).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, (B.commute_modeParity_prod i l).symm.mul_mul_mul_comm,
      B.modeParity_mul_self, ih, one_mul]

private lemma star_prod_modeParity [StarModule ℂ A] (l : List (Fin n)) :
    star (l.map B.modeParity).prod = (l.map B.modeParity).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, star_mul, ih, B.star_modeParity,
      (B.commute_modeParity_prod i l).eq]

/-- The parity operator squares to one. -/
lemma parityOperator_mul_self : B.parityOperator * B.parityOperator = 1 := by
  rw [parityOperator, List.ofFn_eq_map, prod_modeParity_mul_self]

/-- The parity operator is self-adjoint. -/
lemma star_parityOperator [StarModule ℂ A] : star B.parityOperator = B.parityOperator := by
  rw [parityOperator, List.ofFn_eq_map, star_prod_modeParity]

private lemma prod_modeParity_mul_apply_single (j : Fin n) (z : ℂ) (l : List (Fin n))
    (hl : l.Nodup) :
    (l.map B.modeParity).prod * B (EuclideanSpace.single j z) =
      (if j ∈ l then -1 else 1 : ℤ) •
        (B (EuclideanSpace.single j z) * (l.map B.modeParity).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, mul_assoc, ih hl, mul_smul_comm, ← mul_assoc]
    rcases eq_or_ne j i with rfl | h
    · simp [hi, modeParity_mul_apply_single, mul_assoc]
    · rw [(B.commute_modeParity_apply (i := i) (by simp [h.symm])).eq, mul_assoc]
      simp [h]

/-- The parity operator anticommutes with every field. -/
lemma parityOperator_mul_apply (x : EuclideanSpace ℂ (Fin n)) :
    B.parityOperator * B x = -(B x * B.parityOperator) := by
  have h (j : Fin n) (z : ℂ) : B.parityOperator * B (EuclideanSpace.single j z) =
      -(B (EuclideanSpace.single j z) * B.parityOperator) := by
    rw [parityOperator, List.ofFn_eq_map,
      B.prod_modeParity_mul_apply_single j z _ (List.nodup_finRange n)]
    simp
  have hx : x = ∑ j, EuclideanSpace.single j (x j) := by
    ext i
    simp [Finset.sum_apply]
  rw [hx, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h j (x j)

/-! ## C. The vacuum -/

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n))) (H →L[ℂ] H)} {Ψ : H}

/-- The parity operator leaves a vector unchanged if its two-point function is the one-particle
inner product, as in the vacuum. -/
lemma parityOperator_apply_eq_self_of_twoPointFunction_eq_inner
    (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ) :
    D.parityOperator Ψ = Ψ := by
  have h (i : Fin n) : D.modeParity i Ψ = Ψ := by
    have hI : EuclideanSpace.single i I = I • EuclideanSpace.single i (1 : ℂ) := by
      ext j
      by_cases h : j = i <;> simp [h]
    have h₁ : D (EuclideanSpace.single i 1) * D (EuclideanSpace.single i 1) = 1 :=
      D.apply_mul_self_of_norm_eq_one (by simp)
    rw [modeParity, smul_apply, mul_apply_eq_comp, hI,
      D.apply_I_smul_apply_of_twoPointFunction_eq_inner hv, map_smul, smul_smul, neg_mul, I_mul_I,
      neg_neg, one_smul, ← mul_apply_eq_comp, h₁, one_apply_eq_self]
  rw [parityOperator, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, h]

end QuantumMechanics.CARSystem
