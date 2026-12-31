/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Laplacian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.Finite.Basic
/-!

# Signed incidence of internal propagators

## i. Overview

Each internal propagator measures a difference of vertex values. Choosing an order for
its ends fixes the sign of the difference. The weighted Laplacian pairs two such differences
on the same edge, so the sign drops out. To compute a principal minor we ground one vertex,
setting its value to zero. A square selection of edge rows then has nonzero determinant
exactly for a spanning tree.

## ii. Key results

- `FeynmanGraph.incidenceMatrix` : signed incidence with one row per internal edge.
- `FeynmanGraph.laplacian_eq_transpose_incidenceMatrix_mul` : weighted factorization.
- `FeynmanGraph.det_incidenceMatrix_submatrix_ne_zero_iff` : the spanning tree criterion.
- `FeynmanGraph.det_incidenceMatrix_submatrix_sq` : tree minors have square one.

## iii. Table of contents

- A. Signed incidence
- B. Weighted factorization
- C. Grounding a vertex
- D. Tree weights in the determinant expansion

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 5, eqs. (35)–(37).
  <https://arxiv.org/pdf/1002.3458#page=12>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open Matrix

namespace FeynmanGraph

variable {V E : Type*} [DecidableEq V] (G : FeynmanGraph V E) (R : Type*) [CommRing R]

/-!

## A. Signed incidence

-/

/-- The signed incidence matrix, with an arbitrary but fixed ordering of each propagator's
ends. The first end contributes one and the second minus one, so self-loops give zero rows. -/
noncomputable def incidenceMatrix : Matrix E V R :=
  Matrix.of fun e i =>
    let p := (G.ends e).out
    (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0)

lemma incidenceMatrix_apply (e : E) (i : V) :
    G.incidenceMatrix R e i = (if i = (G.ends e).out.1 then 1 else 0) -
      (if i = (G.ends e).out.2 then 1 else 0) := rfl

variable {R}

lemma map_incidenceMatrix {S : Type*} [CommRing S] (φ : R →+* S) :
    (G.incidenceMatrix R).map φ = G.incidenceMatrix S := by
  ext e i
  simp [incidenceMatrix_apply, apply_ite φ]

lemma incidenceMatrix_mulVec_apply [Fintype V] (x : V → R) (e : E) :
    (G.incidenceMatrix R *ᵥ x) e = x (G.ends e).out.1 - x (G.ends e).out.2 := by
  simp [mulVec, dotProduct, incidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib]

lemma incidenceMatrix_mulVec_eq_zero_iff [Fintype V] (x : V → R) {e : E} {a b : V}
    (h : G.ends e = s(a, b)) : (G.incidenceMatrix R *ᵥ x) e = 0 ↔ x a = x b := by
  have hp : s((G.ends e).out.1, (G.ends e).out.2) = s(a, b) :=
    (Quot.out_eq (G.ends e)).trans h
  rw [incidenceMatrix_mulVec_apply, sub_eq_zero]
  rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, eq_comm]

/-- Vanishing differences along selected propagators mean that the vertex values are constant
on each connected component of the selected graph. -/
lemma incidenceMatrix_mulVec_eq_zero_iff_reachable [Fintype V] (x : V → R) (T : Set E) :
    (∀ e ∈ T, (G.incidenceMatrix R *ᵥ x) e = 0) ↔
      ∀ a b, (G.toSimpleGraph T).Reachable a b → x a = x b := by
  constructor
  · rintro h a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨⟨e, he, hab⟩, _⟩ := (G.toSimpleGraph_adj T).mp hadj
      exact ((G.incidenceMatrix_mulVec_eq_zero_iff x hab).mp (h e he)).trans ih
  · intro h e he
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
    apply (G.incidenceMatrix_mulVec_eq_zero_iff x (a := a) (b := b) hab.symm).mpr
    by_cases hn : a = b
    · rw [hn]
    exact h a b (((G.toSimpleGraph_adj T).mpr ⟨⟨e, he, hab.symm⟩, hn⟩).reachable)

/-!

## B. Weighted factorization

-/

variable [Fintype V]

lemma sum_incidenceMatrix_row (e : E) : ∑ i, G.incidenceMatrix R e i = 0 := by
  simp [incidenceMatrix_apply, Finset.sum_sub_distrib]

omit [Fintype V] in
lemma incidenceMatrix_mul_of_ne (e : E) (w : R) {i j : V} (h : i ≠ j) :
    G.incidenceMatrix R e i * w * G.incidenceMatrix R e j =
      if G.ends e = s(i, j) then -w else 0 := by
  have hp : G.ends e = s((G.ends e).out.1, (G.ends e).out.2) := (Quot.out_eq _).symm
  have he : G.ends e = s(i, j) ↔ s((G.ends e).out.1, (G.ends e).out.2) = s(i, j) :=
    eq_iff_eq_cancel_right.mpr hp
  simp only [incidenceMatrix_apply, he, Sym2.eq_iff]
  split_ifs <;> simp
  all_goals grind

variable [Fintype E] [DecidableEq E]

lemma transpose_incidenceMatrix_mul_apply_of_ne (w : E → R) {i j : V} (h : i ≠ j) :
    ((G.incidenceMatrix R)ᵀ * diagonal w * G.incidenceMatrix R) i j = G.laplacian w i j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, incidenceMatrix_mul_of_ne _ _ _ h,
    laplacian_apply_of_ne _ _ h, Finset.sum_filter, ← Finset.sum_neg_distrib, neg_ite, neg_zero]

/-- The weighted Laplacian is the product of the transposed incidence matrix, the diagonal
matrix of propagator weights and the incidence matrix. -/
lemma laplacian_eq_transpose_incidenceMatrix_mul (w : E → R) :
    G.laplacian w = (G.incidenceMatrix R)ᵀ * diagonal w * G.incidenceMatrix R := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hs : ∑ j, ((G.incidenceMatrix R)ᵀ * diagonal w * G.incidenceMatrix R) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, sum_incidenceMatrix_row]
    have ht := (G.sum_laplacian_row w i).trans hs.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
    exact add_right_cancel (ht.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
      G.transpose_incidenceMatrix_mul_apply_of_ne w (Finset.mem_erase.mp hj).1.symm)))
  exact (G.transpose_incidenceMatrix_mul_apply_of_ne w hij).symm

/-!

## C. Grounding a vertex

-/

omit [Fintype E] [DecidableEq E] in
lemma incidenceMatrix_submatrix_mulVec (r : V) (x : V → R) (hr : x r = 0)
    {ι : Type*} (f : ι → E) (i : ι) :
    ((G.incidenceMatrix R).submatrix f (Subtype.val : {v // v ≠ r} → V) *ᵥ
      (fun v => x v.val)) i = (G.incidenceMatrix R *ᵥ x) (f i) := by
  have hs := Finset.sum_subtype (F := inferInstance) (p := fun v => v ≠ r) (Finset.univ.erase r)
    (by simp) (fun v => G.incidenceMatrix R (f i) v * x v)
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hr, mul_zero, zero_add]
  exact hs.symm

omit [Fintype E] [DecidableEq E] in
lemma incidenceMatrix_submatrix_mulVec_eq_zero_iff (r : V) (x : V → R) (hr : x r = 0)
    {ι : Type*} (f : ι → E) :
    (G.incidenceMatrix R).submatrix f (Subtype.val : {v // v ≠ r} → V) *ᵥ
      (fun v => x v.val) = 0 ↔
      ∀ a b, (G.toSimpleGraph (Set.range f)).Reachable a b → x a = x b := by
  rw [← incidenceMatrix_mulVec_eq_zero_iff_reachable, funext_iff]
  simp only [incidenceMatrix_submatrix_mulVec _ _ _ hr, Pi.zero_apply, Set.forall_mem_range]

omit [DecidableEq E] in
/-- A square minor of the signed incidence matrix formed by grounding one vertex and selecting
distinct propagators is nonzero exactly when the selected propagators form a spanning tree. -/
lemma det_incidenceMatrix_submatrix_ne_zero_iff [IsDomain R] (r : V)
    (f : {v // v ≠ r} ↪ E) :
    ((G.incidenceMatrix R).submatrix f Subtype.val).det ≠ 0 ↔
      G.IsSpanningTree (Set.range f) := by
  classical
  let T := Set.range f
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h
    apply IsSpanningTree.of_connected_of_ncard_add_one
    · have reach (a : V) : (G.toSimpleGraph T).Reachable r a := by
        by_contra ha
        let x : V → R := fun v => if (G.toSimpleGraph T).Reachable r v then 0 else 1
        have hr : x r = 0 := ite_eq_left (.refl _)
        apply h
        refine ⟨fun v => x v.val, ?_,
          (G.incidenceMatrix_submatrix_mulVec_eq_zero_iff r x hr f).mpr ?_⟩
        · intro hx
          have hn : a ≠ r := fun he => ha (he ▸ SimpleGraph.Reachable.refl _)
          exact one_ne_zero ((ite_eq_right ha).symm.trans (congrFun hx ⟨a, hn⟩) : (1 : R) = 0)
        · intro a b hab
          have he : (G.toSimpleGraph T).Reachable r a ↔ (G.toSimpleGraph T).Reachable r b :=
            ⟨fun p => p.trans hab, fun p => p.trans hab.symm⟩
          simp only [x, he]
      have : Nonempty V := ⟨r⟩
      exact ⟨fun a b => (reach a).symm.trans (reach b)⟩
    · rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun v => v = r)]
      have : Nonempty V := ⟨r⟩
      simp [Nat.sub_add_cancel (Fintype.card_pos (α := V))]
  · rintro ht ⟨y, hy, hz⟩
    let x : V → R := fun v => if h : v ≠ r then y ⟨v, h⟩ else 0
    have hr : x r = 0 := by simp [x]
    have he : (fun v : {v // v ≠ r} => x v.val) = y := by
      funext v
      simp [x, v.property]
    rw [← he, incidenceMatrix_submatrix_mulVec_eq_zero_iff _ _ _ hr] at hz
    apply hy
    rw [← he]
    exact funext fun v => (hz _ r (ht.isTree.connected v.val r)).trans hr

/-!

## D. Tree weights in the determinant expansion

-/

variable (r : V) (f : {v // v ≠ r} ↪ E)

omit [DecidableEq E] in
/-- The integer incidence minor of a spanning tree has absolute value one. -/
lemma natAbs_det_incidenceMatrix_submatrix (ht : G.IsSpanningTree (Set.range f)) :
    ((G.incidenceMatrix ℤ).submatrix f Subtype.val).det.natAbs = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  have hz : Int.castRingHom (ZMod p) ((G.incidenceMatrix ℤ).submatrix f Subtype.val).det = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hd)
  rw [RingHom.map_det_submatrix, map_incidenceMatrix] at hz
  exact (G.det_incidenceMatrix_submatrix_ne_zero_iff (R := ZMod p) r f).mpr ht hz

open Classical in
omit [DecidableEq E] in
/-- Squaring a reduced incidence minor gives the indicator of spanning trees over any
commutative coefficient ring. -/
lemma det_incidenceMatrix_submatrix_sq :
    ((G.incidenceMatrix R).submatrix f Subtype.val).det ^ 2 =
      if G.IsSpanningTree (Set.range f) then 1 else 0 := by
  have he := (Int.castRingHom R).map_det_submatrix (G.incidenceMatrix ℤ) f Subtype.val
  rw [map_incidenceMatrix] at he
  rw [← he]
  split
  · next ht =>
      rcases Int.natAbs_eq_iff.mp (G.natAbs_det_incidenceMatrix_submatrix r f ht) with h | h <;>
        simp [h]
  · next ht =>
      have hz := not_ne_iff.mp (mt (G.det_incidenceMatrix_submatrix_ne_zero_iff
        (R := ℤ) r f).mp ht)
      simp [hz]

open Classical in
/-- In the expansion of a Laplacian cofactor, a tree contributes the product of its
propagator weights and every other edge selection contributes zero. -/
lemma det_submatrix_transpose_incidenceMatrix_mul_det_submatrix (w : E → R) :
    (((G.incidenceMatrix R)ᵀ * diagonal w).submatrix Subtype.val f).det *
      ((G.incidenceMatrix R).submatrix f Subtype.val).det =
      if G.IsSpanningTree (Set.range f) then ∏ i, w (f i) else 0 := by
  have he :
      ((G.incidenceMatrix R)ᵀ * diagonal w).submatrix (Subtype.val : {v // v ≠ r} → V) f =
        ((G.incidenceMatrix R).submatrix f Subtype.val)ᵀ * diagonal (w ∘ f) := by
    ext i j
    simp [submatrix_apply, mul_diagonal]
  rw [he, det_mul, det_transpose, det_diagonal, mul_right_comm, ← sq,
    det_incidenceMatrix_submatrix_sq]
  split <;> simp

end FeynmanGraph
