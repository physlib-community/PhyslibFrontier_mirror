/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.ContractEdge
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.DeleteEdge
/-!

# Edge contraction and the second Symanzik polynomial

## i. Overview

Contraction adds the external momenta entering the merged vertices. This preserves the
momentum flowing across any cut of a spanning 2-forest containing the contracted edge.
The other spanning 2-forests contribute the deletion term. For massive propagators the
recursion also includes the mass term of the removed propagator times the original first
Symanzik polynomial. We work in units where the reference mass is one.

## ii. Key results

- `FeynmanGraph.Kinematics.contractEdge` : kinematics after contraction.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_contractEdge` : invariance of cut momentum
  squared.
- `masslessSecondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge` :
  deletion-contraction for the massless second Symanzik polynomial.
- `secondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge_add` :
  deletion-contraction including the mass correction.

## iii. Table of contents

- A. Kinematics of contraction
- B. Momentum across a cut
- C. Deletion-contraction

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 6, eq. (65).
  <https://arxiv.org/pdf/1002.3458#page=20>. [ref: bogner_weinzierl_2010]
* Bogner and Weinzierl, Feynman graph polynomials, section 4, eq. (28).
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open MvPolynomial

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} [Fintype V] (K : Kinematics V E d)

/-!

## A. Kinematics of contraction

-/

open Classical in
/-- Contract an internal edge, summing the external momenta at identified vertices and
keeping the masses of all remaining propagators. -/
noncomputable def contractEdge (e : E) :
    Kinematics (Quot (K.contractEdgeRel e)) {e' : E // e' ≠ e} d where
  toFeynmanGraph := K.toFeynmanGraph.contractEdge e
  externalMomentum q := ∑ v ∈ {v : V | Quot.mk (K.contractEdgeRel e) v = q}, K.externalMomentum v
  mass e' := K.mass e'.1

@[simp]
lemma contractEdge_toFeynmanGraph (e : E) :
    (K.contractEdge e).toFeynmanGraph = K.toFeynmanGraph.contractEdge e := rfl

@[simp]
lemma contractEdge_mass (e : E) (x : {x : E // x ≠ e}) :
    (K.contractEdge e).mass x = K.mass x.val := rfl

lemma massTerm_contractEdge (e : E) [Fintype {x : E // x ≠ e}] :
    (K.contractEdge e).massTerm = (K.deleteEdge e).massTerm := rfl

/-- The total external momentum entering a set of contracted vertices equals that entering
all their original vertices. -/
lemma sum_externalMomentum_contractEdge (e : E) (s : Finset (Quot (K.contractEdgeRel e)))
    [DecidableEq (Quot (K.contractEdgeRel e))] :
    ∑ q ∈ s, (K.contractEdge e).externalMomentum q =
      ∑ v ∈ Finset.univ.filter (fun v => Quot.mk (K.contractEdgeRel e) v ∈ s),
        K.externalMomentum v := by
  classical
  simp only [contractEdge, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [eq_comm]

/-- Contraction preserves total external momentum. -/
lemma sum_univ_externalMomentum_contractEdge (e : E) [Fintype (Quot (K.contractEdgeRel e))] :
    ∑ q, (K.contractEdge e).externalMomentum q = ∑ v, K.externalMomentum v := by
  classical
  simp [sum_externalMomentum_contractEdge]

/-!

## B. Momentum across a cut

-/

variable {K} {e : E} [Fintype (Quot (K.contractEdgeRel e))]

/-- Contracting an edge of a spanning 2-forest preserves its cut momentum squared. -/
lemma twoForestMomentumSquared_contractEdge (hdiag : ¬ (K.ends e).IsDiag) [Finite E]
    {F : Set {x : E // x ≠ e}} (hF : (K.contractEdge e).IsSpanningTwoForest F) :
    (K.contractEdge e).twoForestMomentumSquared F =
      K.twoForestMomentumSquared (insert e (Subtype.val '' F)) := by
  classical
  have h := (isSpanningTwoForest_contractEdge_iff hdiag F).mp hF
  obtain ⟨v⟩ := h.nontrivial.to_nonempty
  have hr (u : V) : ((K.contractEdge e).toSimpleGraph F).Reachable (Quot.mk _ u) (Quot.mk _ v) ↔
      (K.toSimpleGraph (insert e (Subtype.val '' F))).Reachable u v :=
    ⟨fun r => reachable_toSimpleGraph_of_reachable_toSimpleGraph_contractEdge hdiag r rfl rfl,
      reachable_toSimpleGraph_contractEdge_of_reachable_toSimpleGraph⟩
  rw [twoForestMomentumSquared_eq_neg_minkowskiProduct hF (Quot.mk _ v),
    twoForestMomentumSquared_eq_neg_minkowskiProduct h v,
    sum_externalMomentum_contractEdge, sum_externalMomentum_contractEdge]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]

/-!

## C. Deletion-contraction

-/

variable [Fintype E] [Fintype {x : E // x ≠ e}]

/-- Spanning 2-forests containing a non-self-loop edge contribute the massless second
Symanzik polynomial of the contracted graph. -/
lemma sum_filter_mem_isSpanningTwoForest_eq_rename_contractEdge [DecidableEq E]
    [DecidablePred fun F : Finset E => K.IsSpanningTwoForest (F : Set E)]
    (hdiag : ¬ (K.ends e).IsDiag) :
    ∑ F ∈ (Finset.univ.filter fun F : Finset E => K.IsSpanningTwoForest (F : Set E)).filter
        (fun F => e ∈ F),
        C (-K.twoForestMomentumSquared F) * ∏ x ∈ Fᶜ, (X x : MvPolynomial E ℝ) =
      MvPolynomial.rename Subtype.val (K.contractEdge e).masslessSecondSymanzikPolynomial := by
  classical
  rw [masslessSecondSymanzikPolynomial_eq_sum, map_sum]
  symm
  let emb : {e' : E // e' ≠ e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_nbij (fun T : Finset {e' : E // e' ≠ e} => insert e (T.map emb))
    ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_insert_self e _⟩
    rw [Finset.coe_insert, Finset.coe_map]
    exact (isSpanningTwoForest_contractEdge_iff hdiag T).mp (Finset.mem_filter.mp hT).2
  · intro T₁ _ T₂ _ heq
    have h1 : e ∉ T₁.map emb := by simp [emb]
    have h2 : e ∉ T₂.map emb := by simp [emb]
    have hmap : T₁.map emb = T₂.map emb := by
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun S => S.erase e) heq
    exact Finset.map_injective emb hmap
  · intro T hT
    obtain ⟨hT', heT⟩ := Finset.mem_filter.mp hT
    obtain ⟨T', hT'', hins⟩ := (Finset.mem_filter.mp hT').2.exists_contractEdge_of_mem hdiag heT
    exact ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT''⟩, hins⟩
  · intro T hT
    rw [map_mul, rename_C, map_prod, twoForestMomentumSquared_contractEdge hdiag
      (Finset.mem_filter.mp hT).2, Finset.coe_insert, Finset.coe_map]
    simp only [rename_X]
    have hcompl : Tᶜ.map emb = (insert e (T.map emb))ᶜ := by
      ext x
      simp only [emb, Finset.mem_map, Finset.mem_compl, Finset.mem_insert,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x = e <;> simp [hx]
    rw [← hcompl, Finset.prod_map]
    rfl

/-- The massless second Symanzik polynomial satisfies deletion-contraction at any
non-self-loop edge. -/
lemma masslessSecondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge
    (hdiag : ¬ (K.ends e).IsDiag) :
    K.masslessSecondSymanzikPolynomial =
      MvPolynomial.rename Subtype.val (K.contractEdge e).masslessSecondSymanzikPolynomial +
        X e * MvPolynomial.rename Subtype.val
          (K.deleteEdge e).masslessSecondSymanzikPolynomial := by
  classical
  rw [masslessSecondSymanzikPolynomial_eq_sum]
  let forests := Finset.univ.filter fun F : Finset E => K.IsSpanningTwoForest (F : Set E)
  rw [← Finset.sum_filter_add_sum_filter_not forests (fun F => e ∈ F),
    sum_filter_mem_isSpanningTwoForest_eq_rename_contractEdge hdiag,
    sum_filter_notMem_isSpanningTwoForest_eq_X_mul_rename_deleteEdge e]

/-- Deletion-contraction for the second Symanzik polynomial at a non-self-loop edge includes
a correction proportional to the squared mass of that propagator. -/
lemma secondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge_add
    (hdiag : ¬ (K.ends e).IsDiag) :
    K.secondSymanzikPolynomial =
      MvPolynomial.rename Subtype.val (K.contractEdge e).secondSymanzikPolynomial +
        X e * MvPolynomial.rename Subtype.val (K.deleteEdge e).secondSymanzikPolynomial +
        C (K.mass e ^ 2) * X e * K.firstSymanzikPolynomial := by
  simp only [secondSymanzikPolynomial, map_add, map_mul, contractEdge_toFeynmanGraph,
    deleteEdge_toFeynmanGraph, massTerm_contractEdge]
  rw [masslessSecondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge hdiag,
    firstSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge hdiag,
    massTerm_eq_C_mass_sq_mul_X_add_rename_deleteEdge e]
  ring

/-- The second Symanzik polynomial satisfies uncorrected deletion-contraction at a massless
non-self-loop edge even if other propagators are massive. -/
lemma secondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge_of_mass_eq_zero
    (hdiag : ¬ (K.ends e).IsDiag) (hm : K.mass e = 0) :
    K.secondSymanzikPolynomial =
      MvPolynomial.rename Subtype.val (K.contractEdge e).secondSymanzikPolynomial +
        X e * MvPolynomial.rename Subtype.val (K.deleteEdge e).secondSymanzikPolynomial := by
  rw [secondSymanzikPolynomial_eq_rename_contractEdge_add_X_mul_rename_deleteEdge_add hdiag]
  simp [hm]

end FeynmanGraph.Kinematics
