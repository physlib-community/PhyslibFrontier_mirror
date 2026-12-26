/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.DeleteEdge
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.SecondSymanzikPolynomial
/-!

# Deleting an internal edge of a Feynman graph with kinematics

## i. Overview

Removing an internal propagator from a Feynman graph with kinematics keeps the same vertices,
external momenta, and masses on all remaining internal lines. Together with edge contraction, edge
deletion gives the deletion-contraction recurrence for the second Symanzik polynomial.

In this module we define `FeynmanGraph.Kinematics.deleteEdge`. We show that deleting an internal
edge leaves the cut momentum squared of any set of remaining edges unchanged, and splits the mass
term into the deleted edge's contribution plus the mass term of the deleted graph. For a
self-loop, we show that its Feynman parameter factors out of the massless second Symanzik
polynomial, and we express the full second Symanzik polynomial in terms of the deleted graph.

## ii. Key results

- `FeynmanGraph.Kinematics.deleteEdge` : the Feynman graph kinematics obtained by deleting an
  internal edge.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_deleteEdge` : the cut momentum squared of a
  set of remaining edges is unchanged when an internal edge is deleted.
- `FeynmanGraph.Kinematics.massTerm_eq_C_mass_sq_mul_X_add_rename_deleteEdge` : the mass term
  splits into the deleted edge's term plus the mass term of the deleted graph.
- `FeynmanGraph.Kinematics.masslessSecondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag` :
  for a self-loop, its Feynman parameter factors out of the massless second Symanzik polynomial.
- `FeynmanGraph.Kinematics.secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_add_of_isDiag` :
  for a self-loop, the second Symanzik polynomial is the self-loop's Feynman parameter times the
  deleted graph's second Symanzik polynomial, plus a term from the self-loop's mass.

## iii. Table of contents

- A. Deleting an internal edge
- B. General edge deletion properties
- C. Deleting a self-loop

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, deletion of an internal edge and
  the factorisation of a tadpole edge from the Symanzik polynomials.
  <https://ar5iv.labs.arxiv.org/html/1002.3458#S6>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. Deleting an internal edge

-/

variable (K) in
/-- The Feynman graph kinematics obtained by deleting an internal edge, keeping the same vertices,
external momenta, and masses on all remaining internal edges. -/
def deleteEdge (e : E) : Kinematics V {e' : E // e' ≠ e} d where
  toFeynmanGraph := K.toFeynmanGraph.deleteEdge e
  externalMomentum := K.externalMomentum
  mass e' := K.mass e'.1

/-- The underlying Feynman graph after deleting an internal edge is the deleted Feynman graph. -/
@[simp]
lemma deleteEdge_toFeynmanGraph (e : E) :
    (K.deleteEdge e).toFeynmanGraph = K.toFeynmanGraph.deleteEdge e := rfl

/-- Deleting an internal edge leaves the external momenta at all vertices unchanged. -/
@[simp]
lemma deleteEdge_externalMomentum (e : E) :
    (K.deleteEdge e).externalMomentum = K.externalMomentum := rfl

/-- The mass of each remaining internal edge is unchanged when another internal edge is
deleted. -/
@[simp]
lemma deleteEdge_mass (e : E) (e' : {e' : E // e' ≠ e}) :
    (K.deleteEdge e).mass e' = K.mass e'.1 := rfl

/-!

## B. General edge deletion properties

-/

/-- The cut momentum squared of a set of remaining internal edges is unchanged when an internal
edge is deleted. -/
lemma twoForestMomentumSquared_deleteEdge [Fintype V] (e : E) (F : Set {e' : E // e' ≠ e}) :
    (K.deleteEdge e).twoForestMomentumSquared F =
      K.twoForestMomentumSquared (Subtype.val '' F) := by
  classical
  simp only [twoForestMomentumSquared, deleteEdge_toFeynmanGraph, deleteEdge_externalMomentum,
    toSimpleGraph_deleteEdge]

/-- The mass term splits into the contribution of a chosen internal edge plus the mass term of
the graph with that edge deleted. -/
lemma massTerm_eq_C_mass_sq_mul_X_add_rename_deleteEdge [Fintype E] (e : E)
    [Fintype {e' : E // e' ≠ e}] :
    K.massTerm =
      C (K.mass e ^ 2) * X e + MvPolynomial.rename Subtype.val (K.deleteEdge e).massTerm := by
  classical
  rw [massTerm, massTerm, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  congr 1
  symm
  refine Finset.sum_nbij Subtype.val (fun e' _ => Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun e' _ => by simp)
  intro x hx
  exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩

/-- The part of the massless second Symanzik polynomial coming from spanning 2-forests that do not
contain the internal edge `e` is the Feynman parameter of `e` times the massless second Symanzik
polynomial of the graph with `e` deleted. -/
lemma sum_filter_notMem_isSpanningTwoForest_eq_X_mul_rename_deleteEdge [Fintype V] [Fintype E]
    [DecidableEq E] [DecidablePred fun F : Finset E => K.IsSpanningTwoForest (F : Set E)] (e : E)
    [Fintype {e' : E // e' ≠ e}] :
    ∑ F ∈ (Finset.univ.filter fun F : Finset E => K.IsSpanningTwoForest (F : Set E)).filter
        (fun F => e ∉ F),
        C (-K.twoForestMomentumSquared F) * ∏ x ∈ Fᶜ, (X x : MvPolynomial E ℝ) =
      X e * MvPolynomial.rename Subtype.val
        (K.deleteEdge e).masslessSecondSymanzikPolynomial := by
  classical
  rw [masslessSecondSymanzikPolynomial_eq_sum, map_sum, Finset.mul_sum]
  symm
  let emb : {e' : E // e' ≠ e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_nbij (fun F : Finset {e' : E // e' ≠ e} => F.map emb) ?_ ?_ ?_ ?_
  · intro F hF
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [emb]⟩
    rw [Finset.coe_map]
    exact (K.toFeynmanGraph.isSpanningTwoForest_deleteEdge_iff e F).mp (Finset.mem_filter.mp hF).2
  · intro F₁ _ F₂ _ heq
    exact Finset.map_injective emb heq
  · intro F hF
    obtain ⟨hF', hnot⟩ := Finset.mem_filter.mp hF
    obtain ⟨F', hF'', hmap⟩ := (Finset.mem_filter.mp hF').2.exists_deleteEdge_of_notMem hnot
    exact ⟨F', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF''⟩, hmap⟩
  · intro F _
    rw [map_mul, rename_C, map_prod]
    simp only [rename_X]
    have hnot : e ∉ Fᶜ.map emb := by simp [emb]
    have hcompl : insert e (Fᶜ.map emb) = (F.map emb)ᶜ := by
      ext x
      simp only [emb, Finset.mem_insert, Finset.mem_map, Finset.mem_compl,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x = e <;> simp [hx]
    rw [← hcompl, Finset.prod_insert hnot, Finset.prod_map, twoForestMomentumSquared_deleteEdge]
    have hcoe : Subtype.val '' (F : Set {e' : E // e' ≠ e}) = ((F.map emb : Finset E) : Set E) := by
      simp [emb, Finset.coe_map]
    rw [hcoe]
    simp only [emb, Function.Embedding.coeFn_mk]
    ring

/-!

## C. Deleting a self-loop

-/

/-- The massless second Symanzik polynomial of a graph with a self-loop is the Feynman parameter
of the self-loop times the massless second Symanzik polynomial of the graph with that self-loop
deleted. -/
lemma masslessSecondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag [Fintype V] [Fintype E]
    {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : (K.ends e).IsDiag) :
    K.masslessSecondSymanzikPolynomial =
      X e * MvPolynomial.rename Subtype.val
        (K.deleteEdge e).masslessSecondSymanzikPolynomial := by
  classical
  rw [← sum_filter_notMem_isSpanningTwoForest_eq_X_mul_rename_deleteEdge e,
    masslessSecondSymanzikPolynomial_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hF => ⟨hF, hF.notMem_of_isDiag hdiag⟩, fun ⟨hF, _⟩ => hF⟩

/-- Deleting a self-loop factors out its Feynman parameter from the second Symanzik polynomial,
leaving the deleted graph's second Symanzik polynomial plus a mass term proportional to its
first Symanzik polynomial. -/
lemma secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_add_of_isDiag [Fintype V] [Fintype E]
    {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : (K.ends e).IsDiag) :
    K.secondSymanzikPolynomial =
      X e * (MvPolynomial.rename Subtype.val (K.deleteEdge e).secondSymanzikPolynomial +
        C (K.mass e ^ 2) * X e *
          MvPolynomial.rename Subtype.val (K.deleteEdge e).firstSymanzikPolynomial) := by
  rw [secondSymanzikPolynomial, secondSymanzikPolynomial, map_add, map_mul,
    K.masslessSecondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag hdiag,
    K.toFeynmanGraph.firstSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag hdiag,
    K.massTerm_eq_C_mass_sq_mul_X_add_rename_deleteEdge e, ← deleteEdge_toFeynmanGraph]
  ring

/-- For a massless self-loop, the second Symanzik polynomial is the Feynman parameter of the
self-loop times the second Symanzik polynomial of the graph with that self-loop deleted. -/
lemma secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_of_isDiag_of_mass_eq_zero [Fintype V]
    [Fintype E] {e : E} [Fintype {e' : E // e' ≠ e}] (hdiag : (K.ends e).IsDiag)
    (hm : K.mass e = 0) :
    K.secondSymanzikPolynomial =
      X e * MvPolynomial.rename Subtype.val (K.deleteEdge e).secondSymanzikPolynomial := by
  rw [K.secondSymanzikPolynomial_eq_X_mul_rename_deleteEdge_add_of_isDiag hdiag, hm]
  simp

end FeynmanGraph.Kinematics
