/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
/-!

# Comparing the ordered eigenvalues of symmetric operators

## i. Overview

This module adds to Mathlib's spectral theory of symmetric operators on a finite-dimensional inner
product space. The eigenvalues `LinearMap.IsSymmetric.eigenvalues` are in decreasing order. If the
quadratic form of one symmetric operator exceeds that of another by at most `δ` times the squared
norm, then each ordered eigenvalue of the first is at most the corresponding one of the second plus
`δ`. This is a form of Weyl's inequality.

## ii. Key results

- `LinearMap.IsSymmetric.re_inner_eq_sum_eigenvalues_mul` : the quadratic form of a symmetric
  operator in its eigenbasis.
- `LinearMap.IsSymmetric.eigenvalues_le_add_of_re_inner_le` : Weyl's inequality for ordered
  eigenvalues.

## iii. Table of contents

- A. The eigenbasis
- B. Weyl's inequality

## iv. References

* Wikipedia contributors, Weyl's inequality, section "Weyl's inequality about perturbation" (the
  inequality for ordered eigenvalues of Hermitian matrices and its corollary, spectral stability),
  <https://en.wikipedia.org/wiki/Weyl%27s_inequality#Weyl's_inequality_about_perturbation>.
  [ref: wikipedia_weyls_inequality]

-/

@[expose] public section

namespace LinearMap.IsSymmetric

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {m : ℕ} {hm : Module.finrank 𝕜 E = m}

/-! ## A. The eigenbasis -/

/-- The quadratic form of a symmetric operator is the sum of its eigenvalues times the squared
moduli of the coordinates in the eigenbasis. -/
lemma re_inner_eq_sum_eigenvalues_mul (hT : T.IsSymmetric) (hm : Module.finrank 𝕜 E = m) (x : E) :
    RCLike.re (inner 𝕜 x (T x)) =
      ∑ j, hT.eigenvalues hm j * ‖(hT.eigenvectorBasis hm).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hm).repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hm]
  simp only [RCLike.norm_sq_eq_def]
  simp only [RCLike.inner_apply, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
    sub_zero, RCLike.conj_re, RCLike.mul_im, add_zero, RCLike.conj_im, mul_neg, sub_neg_eq_add]
  ring

/-- The squared norm of a vector is the sum of the squared moduli of its coordinates in the
eigenbasis of a symmetric operator. -/
lemma norm_sq_eq_sum_norm_repr_sq (hT : T.IsSymmetric) (hm : Module.finrank 𝕜 E = m) (x : E) :
    ‖x‖ ^ 2 = ∑ j, ‖(hT.eigenvectorBasis hm).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hm).repr.norm_map, EuclideanSpace.norm_sq_eq]

/-- A vector with no components along the eigenvectors of a symmetric operator below its `i`th
eigenvalue has quadratic form at least that eigenvalue times its squared norm. -/
lemma eigenvalues_mul_norm_sq_le_re_inner (hT : T.IsSymmetric) (hm : Module.finrank 𝕜 E = m)
    (i : Fin m) {x : E} (hx : ∀ j, i < j → (hT.eigenvectorBasis hm).repr x j = 0) :
    hT.eigenvalues hm i * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (T x)) := by
  rw [re_inner_eq_sum_eigenvalues_mul hT hm, norm_sq_eq_sum_norm_repr_sq hT hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j i with hji | hij
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hm hji) (sq_nonneg _)
  · simp [hx j hij]

/-- A vector with no components along the eigenvectors of a symmetric operator above its `i`th
eigenvalue has quadratic form at most that eigenvalue times its squared norm. -/
lemma re_inner_le_eigenvalues_mul_norm_sq (hT : T.IsSymmetric) (hm : Module.finrank 𝕜 E = m)
    (i : Fin m) {x : E} (hx : ∀ j, j < i → (hT.eigenvectorBasis hm).repr x j = 0) :
    RCLike.re (inner 𝕜 x (T x)) ≤ hT.eigenvalues hm i * ‖x‖ ^ 2 := by
  rw [re_inner_eq_sum_eigenvalues_mul hT hm, norm_sq_eq_sum_norm_repr_sq hT hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt i j with hij | hji
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hm hij) (sq_nonneg _)
  · simp [hx j hji]

/-- A vector in the span of some eigenvectors of a symmetric operator has no components along the
other eigenvectors. -/
lemma repr_eq_zero_of_mem_span (hT : T.IsSymmetric) (hm : Module.finrank 𝕜 E = m) {s : Set (Fin m)}
    {y : E} (hy : y ∈ Submodule.span 𝕜 (Set.range fun j : s => (hT.eigenvectorBasis hm j : E)))
    {j : Fin m} (hj : j ∉ s) : (hT.eigenvectorBasis hm).repr y j = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨j', hj'⟩, rfl⟩ := hy
    have : j ≠ j' := fun e => hj (e ▸ hj')
    simp [this]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]

/-! ## B. Weyl's inequality -/

/-- If the quadratic form of one symmetric operator exceeds that of another by at most `δ` times
the squared norm, then each ordered eigenvalue of the first exceeds that of the second by at most
`δ`. -/
lemma eigenvalues_le_add_of_re_inner_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hm : Module.finrank 𝕜 E = m) {δ : ℝ}
    (h : ∀ x, RCLike.re (inner 𝕜 x (T x)) ≤ RCLike.re (inner 𝕜 x (S x)) + δ * ‖x‖ ^ 2)
    (i : Fin m) : hT.eigenvalues hm i ≤ hS.eigenvalues hm i + δ := by
  set b := hT.eigenvectorBasis hm
  set c := hS.eigenvectorBasis hm
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun j : Set.Iic i => (b j : E))
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun j : Set.Ici i => (c j : E))
  have hV : Module.finrank 𝕜 V = i + 1 := by
    rw [finrank_span_eq_card (b:=fun j : Set.Iic i => (b j : E))
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)]
    simp
  have hW : Module.finrank 𝕜 W = m - i := by
    rw [finrank_span_eq_card (b:=fun j : Set.Ici i => (c j : E))
      (c.orthonormal.linearIndependent.comp _ Subtype.val_injective)]
    simp
  have hpos : 0 < Module.finrank 𝕜 ↥(V ⊓ W) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h2 : Module.finrank 𝕜 ↥(V ⊔ W) ≤ m := hm ▸ Submodule.finrank_le _
    have := i.isLt
    omega
  obtain ⟨⟨x, hxV, hxW⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hxV' : ∀ j, i < j → b.repr x j = 0 := fun j hj =>
    repr_eq_zero_of_mem_span hT hm hxV fun h => hj.not_ge h
  have hxW' : ∀ j, j < i → c.repr x j = 0 := fun j hj =>
    repr_eq_zero_of_mem_span hS hm hxW fun h => hj.not_ge h
  have hxne : 0 < ‖x‖ ^ 2 := by
    have : x ≠ 0 := fun e => hx0 (Subtype.ext e)
    positivity
  have h1 := eigenvalues_mul_norm_sq_le_re_inner hT hm i hxV'
  have h2 := re_inner_le_eigenvalues_mul_norm_sq hS hm i hxW'
  have h3 := h x
  refine le_of_mul_le_mul_right ?_ hxne
  linarith

end LinearMap.IsSymmetric
