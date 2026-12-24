/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
/-!

# Symplectic bases

## i. Overview

A symplectic form on a vector space is a nondegenerate alternating bilinear form `ω`. This file
shows that on a finite-dimensional space every such form looks the same. There is a basis
`e₁, …, eₙ, f₁, …, fₙ`, called a symplectic basis or a Darboux basis, with
`ω(eᵢ, eⱼ) = ω(fᵢ, fⱼ) = 0` and `ω(eᵢ, fⱼ) = δᵢⱼ`. In particular the dimension is even.

The basis is built one pair at a time, as in Cannas da Silva, Section 1.1, and Arnold, section 41.
Choose `e ≠ 0`, and `f` with `ω(e, f) = 1`. The vectors orthogonal to both, with respect to `ω`,
form a symplectic space with two dimensions fewer.

## ii. Key results

- `LinearMap.BilinForm.IsAlt.nondegenerate_restrict_orthogonal_span_pair` : if `ω(e, f) = 1`, the
  vectors orthogonal to `e` and `f` form a symplectic space.
- `LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two` : this space has two dimensions
  fewer.
- `LinearMap.BilinForm.IsAlt.exists_symplectic_basis` : every finite-dimensional symplectic vector
  space has a symplectic basis.

## iii. Table of contents

- A. The vectors orthogonal to a pair
- B. Existence of a symplectic basis

## iv. References

* A. Cannas da Silva, Symplectic Geometry, Section 1.1 (Symplectic Linear Algebra). It builds a
  symplectic basis one pair at a time, by a skew-symmetric version of the Gram–Schmidt process.
  The proof in this file follows the same steps.
  <https://ar5iv.labs.arxiv.org/html/math/0505366#S1.SS1>. [ref: cannas_da_silva2005_symplectic]
* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., section 41 (the theorem
  that every symplectic space has a symplectic basis, proved by the same induction on the
  dimension). [ref: arnold_mechanics]
* Wikipedia contributors, Symplectic vector space, section Standard symplectic space. It states
  that every finite-dimensional symplectic vector space has a symplectic basis, also called a
  Darboux basis. It notes that the construction works over any field.
  <https://en.wikipedia.org/wiki/Symplectic_vector_space#Standard_symplectic_space>.
  [ref: wikipedia_symplectic_vector_space]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (a finite-dimensional symplectic space is identified with the sum of a
  vector space and its dual, in order to state the Stone–von Neumann theorem),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public section

namespace LinearMap.BilinForm

open Module

/-!

## A. The vectors orthogonal to a pair

-/

/-- A vector `v` is orthogonal to the span of `e` and `f`, with respect to a bilinear form `ω`,
exactly when `ω(e, v) = 0` and `ω(f, v) = 0`. -/
lemma mem_orthogonal_span_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω : LinearMap.BilinForm K V} {e f v : V} :
    v ∈ ω.orthogonal (Submodule.span K {e, f}) ↔ ω e v = 0 ∧ ω f v = 0 := by
  refine ⟨fun h => ⟨h e (Submodule.subset_span (by simp)), h f (Submodule.subset_span (by simp))⟩,
    fun h w hw => ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
  simp [h.1, h.2]

/-- Let `ω` be a nondegenerate alternating form on a finite-dimensional space, and let `e` and `f`
be vectors with `ω(e, f) = 1`. Then `ω` is also nondegenerate on the space of vectors orthogonal to
both. -/
lemma IsAlt.nondegenerate_restrict_orthogonal_span_pair {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt)
    (h : ω.Nondegenerate) {e f : V} (hef : ω e f = 1) :
    (ω.restrict (ω.orthogonal (Submodule.span K {e, f}))).Nondegenerate := by
  have hfe : ω f e = -1 := by rw [← hω.neg_eq, hef]
  have hdisj : Disjoint (Submodule.span K {e, f}) (ω.orthogonal (Submodule.span K {e, f})) := by
    refine Submodule.disjoint_def.2 fun v hv hv' => ?_
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    have := mem_orthogonal_span_pair.1 hv'
    simp_all [hω.self_eq_zero]
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hω.isRefl, orthogonal_orthogonal h hω.isRefl]
  exact ((isCompl_orthogonal_iff_disjoint hω.isRefl).2 hdisj).symm

/-- Let `ω` be a nondegenerate alternating form on a finite-dimensional space `V`, and let `e` and
`f` be vectors with `ω(e, f) = 1`. The space of vectors orthogonal to both has two dimensions fewer
than `V`. -/
lemma IsAlt.finrank_orthogonal_span_pair_add_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt)
    (h : ω.Nondegenerate) {e f : V} (hef : ω e f = 1) :
    finrank K (ω.orthogonal (Submodule.span K {e, f})) + 2 = finrank K V := by
  have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun a b hab =>
    ⟨by simpa [hω.self_eq_zero, hef] using congrArg (ω · f) hab,
      by simpa [hω.self_eq_zero, hef] using congrArg (ω e) hab⟩
  have hspan := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at hspan
  have hle := Submodule.finrank_le (Submodule.span K {e, f})
  rw [finrank_orthogonal h, hspan]
  omega

/-!

## B. Existence of a symplectic basis

-/

/-- A vector space of finite dimension `m` with a nondegenerate alternating bilinear form `ω`
contains vectors `e₁, …, eₙ` and `f₁, …, fₙ` with `m = 2n`, `ω(eᵢ, eⱼ) = ω(fᵢ, fⱼ) = 0` and
`ω(eᵢ, fⱼ) = δᵢⱼ`. The proof is by induction on the dimension. -/
lemma IsAlt.exists_symplectic_vectors {K : Type*} [Field K] (m : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ω : LinearMap.BilinForm K V), ω.IsAlt → ω.Nondegenerate → finrank K V = m →
      ∃ (n : ℕ) (e f : Fin n → V), m = 2 * n ∧ (∀ i j, ω (e i) (e j) = 0) ∧
        (∀ i j, ω (f i) (f j) = 0) ∧ ∀ i j, ω (e i) (f j) = if i = j then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ _ _ ω hω hnd hm
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, ![], ![], by simp [← hm, finrank_zero_of_subsingleton], by simp, by simp, by simp⟩
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨f, hef⟩ : ∃ f, ω e f = 1 := by
    obtain ⟨f, hf⟩ := not_forall.1 (mt (hnd.1 e) he)
    exact ⟨(ω e f)⁻¹ • f, by simp [hf]⟩
  have hdim := hω.finrank_orthogonal_span_pair_add_two hnd hef
  obtain ⟨n, e', f', hn, hee, hff, hef'⟩ := ih _ (by omega)
    (ω.orthogonal (Submodule.span K {e, f})) (ω.restrict _) (fun x => hω x)
    (hω.nondegenerate_restrict_orthogonal_span_pair hnd hef) rfl
  have he'L (i) := mem_orthogonal_span_pair.1 (e' i).2
  have hf'L (i) := mem_orthogonal_span_pair.1 (f' i).2
  have he'e (i) : ω (e' i) e = 0 := by rw [← hω.neg_eq, (he'L i).1, neg_zero]
  have he'f (i) : ω (e' i) f = 0 := by rw [← hω.neg_eq, (he'L i).2, neg_zero]
  have hf'f (i) : ω (f' i) f = 0 := by rw [← hω.neg_eq, (hf'L i).2, neg_zero]
  simp only [restrict_apply, LinearMap.domRestrict_apply] at hee hff hef'
  refine ⟨n + 1, Fin.cons e fun i => e' i, Fin.cons f fun i => f' i, by omega, ?_, ?_, ?_⟩ <;>
    intro i j <;> induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [*, hω.self_eq_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A finite-dimensional vector space with a nondegenerate alternating bilinear form `ω` has a
symplectic basis `e₁, …, eₙ, f₁, …, fₙ`, also called a Darboux basis. It satisfies
`ω(eᵢ, eⱼ) = ω(fᵢ, fⱼ) = 0` and `ω(eᵢ, fⱼ) = δᵢⱼ`. The vectors `eᵢ` are indexed by `Sum.inl i` and
the `fᵢ` by `Sum.inr i`. This is the theorem of Arnold, section 41 (see also Wikipedia, Symplectic
vector space, section Standard symplectic space). -/
lemma IsAlt.exists_symplectic_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt) (h : ω.Nondegenerate) :
    ∃ (n : ℕ) (b : Basis (Fin n ⊕ Fin n) K V),
      (∀ i j, ω (b (.inl i)) (b (.inl j)) = 0) ∧ (∀ i j, ω (b (.inr i)) (b (.inr j)) = 0) ∧
        ∀ i j, ω (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0 := by
  obtain ⟨n, e, f, hn, hee, hff, hef⟩ := IsAlt.exists_symplectic_vectors _ V ω hω h rfl
  have hli : LinearIndependent K (Sum.elim e f) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
    rintro (i | i)
    · simpa [hff, hef] using congrArg (ω · (f i)) hc
    · simpa [hee, hef] using congrArg (ω (e i)) hc
  exact ⟨n, .mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [hn, two_mul])).ge,
    by simpa using hee, by simpa using hff, by simpa using hef⟩

end LinearMap.BilinForm
