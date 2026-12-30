/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.TwoPointFunction
public import Mathlib.Data.List.InsertIdx
/-!

# Quasi-free vectors for the canonical anticommutation relations

## i. Overview

A fermionic quasi-free state is specified by its two-point function. We use Wick's rule
in recursive form: pair the first Majorana field with each later field in turn, then
remove the pair. Each field passed on the way contributes a minus sign. The empty word
has expectation one, and the sum for a single field is empty.

## ii. Key results

- `CARSystem.IsQuasiFree` : normalisation and the signed Wick recursion.
- `CARSystem.IsQuasiFree.inner_prod_eq` : the two-point function determines all moments.
- `CARSystem.isQuasiFree_of_annihilation` : a vacuum criterion for Wick's rule.

## iii. Table of contents

- A. Wick's rule
- B. The two-point function
- C. Annihilation operators

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 10.1, definition and Theorem 42,
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Wick's rule

-/

/-- A normalised vector whose Majorana correlations obey the fermionic Wick rule.
The index of the partner in the tail counts the fields between the contracted fields. -/
structure IsQuasiFree (B : CARSystem g (H →L[ℂ] H)) (Ψ : H) : Prop where
  /-- The state vector is normalised. -/
  norm_eq_one : ‖Ψ‖ = 1
  /-- The first field contracts with each subsequent field with alternating signs. -/
  wick_rule (x : V) (l : List V) :
    ⟪Ψ, B x ((l.map B).prod Ψ)⟫_ℂ = ∑ i : Fin l.length,
      (-1 : ℂ) ^ i.val * B.twoPointFunction Ψ x l[i] *
        ⟪Ψ, ((l.eraseIdx i.val).map B).prod Ψ⟫_ℂ

variable {B : CARSystem g (H →L[ℂ] H)} {Ψ : H}

/-- The mean of every Majorana field vanishes in a quasi-free state. -/
lemma IsQuasiFree.inner_apply_eq_zero (h : B.IsQuasiFree Ψ) (x : V) :
    ⟪Ψ, B x Ψ⟫_ℂ = 0 := by
  simpa using h.wick_rule x []

/-- The four-point function of a fermionic quasi-free state has a minus sign for the
crossing pairing. -/
lemma IsQuasiFree.inner_four_apply (h : B.IsQuasiFree Ψ) (x y z w : V) :
    ⟪Ψ, B x (B y (B z (B w Ψ)))⟫_ℂ =
      B.twoPointFunction Ψ x y * B.twoPointFunction Ψ z w -
      B.twoPointFunction Ψ x z * B.twoPointFunction Ψ y w +
      B.twoPointFunction Ψ x w * B.twoPointFunction Ψ y z := by
  simpa [twoPointFunction_eq_inner, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using
    h.wick_rule x [y, z, w]

/-- All odd Majorana correlations vanish in a quasi-free state. -/
lemma IsQuasiFree.inner_prod_eq_zero_of_odd (h : B.IsQuasiFree Ψ) (l : List V)
    (hl : Odd l.length) : ⟪Ψ, (l.map B).prod Ψ⟫_ℂ = 0 := by
  match l with
  | [] => simp at hl
  | x :: l =>
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, h.wick_rule]
    apply Finset.sum_eq_zero
    intro i _
    have hi := List.length_eraseIdx_add_one i.isLt
    have ho : Odd (l.eraseIdx i.val).length := by
      obtain ⟨k, hk⟩ := hl
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    rw [h.inner_prod_eq_zero_of_odd _ ho, mul_zero]
termination_by l.length
decreasing_by simp; omega

/-- Restricting the Majorana fields along a form-preserving label map preserves quasi-freeness. -/
lemma IsQuasiFree.comp {W : Type*} [AddCommGroup W] [Module ℝ W]
    {g' : LinearMap.BilinForm ℝ W} (h : B.IsQuasiFree Ψ) (T : W →ₗ[ℝ] V)
    (hT : ∀ x y, g (T x) (T y) = g' x y) : (B.comp T hT).IsQuasiFree Ψ where
  norm_eq_one := h.norm_eq_one
  wick_rule x l := by
    have he := h.wick_rule (T x) (l.map T)
    simp only [List.map_map, List.eraseIdx_map] at he
    refine he.trans ?_
    exact Fintype.sum_equiv (finCongr (List.length_map (f := T) (as := l))) _ _
      (fun i => by simp; rfl)

variable? {K : Type*} [QuantumHilbertSpace K] =>
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Quasi-free vectors with the same two-point function agree on every field correlation. -/
lemma IsQuasiFree.inner_prod_eq {C : CARSystem g (K →L[ℂ] K)} {Φ : K}
    (h : B.IsQuasiFree Ψ) (h' : C.IsQuasiFree Φ)
    (he : ∀ x y, B.twoPointFunction Ψ x y = C.twoPointFunction Φ x y) (l : List V) :
    ⟪Ψ, (l.map B).prod Ψ⟫_ℂ = ⟪Φ, (l.map C).prod Φ⟫_ℂ := by
  match l with
  | [] => simp [inner_self_eq_norm_sq_to_K, h.norm_eq_one, h'.norm_eq_one]
  | x :: l =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, h.wick_rule,
      h'.wick_rule, he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.inner_prod_eq h' he (l.eraseIdx i.val)]
termination_by l.length
decreasing_by have := List.length_eraseIdx_add_one i.isLt; simp; omega

/-!

## B. The two-point function

-/

/-- For fixed anticommutation relations, the imaginary part of the two-point function
determines all correlations of quasi-free Majorana fields. -/
lemma IsQuasiFree.inner_prod_eq_of_im_eq {C : CARSystem g (K →L[ℂ] K)} {Φ : K}
    (h : B.IsQuasiFree Ψ) (h' : C.IsQuasiFree Φ)
    (he : ∀ x y, (B.twoPointFunction Ψ x y).im = (C.twoPointFunction Φ x y).im) (l : List V) :
    ⟪Ψ, (l.map B).prod Ψ⟫_ℂ = ⟪Φ, (l.map C).prod Φ⟫_ℂ := by
  refine h.inner_prod_eq h' (fun x y => Complex.ext ?_ (he x y)) l
  rw [B.twoPointFunction_re h.norm_eq_one, C.twoPointFunction_re h'.norm_eq_one]

/-!

## C. Annihilation operators

-/

/-- A vacuum is quasi-free if each Majorana excitation comes from the adjoint of an
annihilation operator with scalar anticommutators with all fields. -/
lemma isQuasiFree_of_annihilation (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1)
    (a : V → H →L[ℂ] H) (ha : ∀ x, a x Ψ = 0) (had : ∀ x, star (a x) Ψ = B x Ψ)
    (c : V → V → ℂ) (hc : ∀ x y, a x * B y + B y * a x = c x y • 1) :
    B.IsQuasiFree Ψ where
  norm_eq_one := h
  wick_rule x l := by
    have he (y : V) := B.twoPointFunction_of_annihilation h x y (a x) (ha x) (had x)
      (c x y) (hc x y)
    simp only [he]
    rw [← B.inner_apply_left, ← had, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, B.inner_annihilation_prod _ (ha x) _ (hc x)]

/-- If each Majorana excitation has a partner differing by a quarter turn in phase,
the vector is quasi-free with two-point function fixed by the partners. -/
lemma isQuasiFree_of_apply_eq_I_smul (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1)
    (J : V → V) (hJ : ∀ x, B (J x) Ψ = I • B x Ψ) :
    B.IsQuasiFree Ψ ∧ ∀ x y, B.twoPointFunction Ψ x y = g x y + I * g (J x) y := by
  let a (x : V) := (2 : ℂ)⁻¹ • (B x + I • B (J x))
  have ha (x : V) : a x Ψ = 0 := by simp [a, hJ, smul_smul, mul_assoc]
  have had (x : V) : star (a x) Ψ = B x Ψ := by
    simp [a, star_smul, hJ, smul_smul, mul_assoc, ← two_smul ℂ]
  have hc (x y : V) : a x * B y + B y * a x = (g x y + I * g (J x) y : ℂ) • 1 := by
    calc
      _ = (2 : ℂ)⁻¹ • ((B x * B y + B y * B x) +
          I • (B (J x) * B y + B y * B (J x))) := by
        simp only [a, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add]
        abel
      _ = _ := by
        rw [B.anticommutation_relation, B.anticommutation_relation, smul_smul,
          ← add_smul, smul_smul]
        congr 1
        ring
  exact ⟨B.isQuasiFree_of_annihilation h a ha had _ hc, fun x y =>
    B.twoPointFunction_of_annihilation h x y _ (ha x) (had x) _ (hc x y)⟩

end QuantumMechanics.CARSystem
