/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Kinematics.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.FeynmanDiagrams.FeynmanGraph.Cycle
/-!

# Cut momentum squared of a spanning 2-forest

## i. Overview

A spanning 2-forest of a Feynman graph partitions the vertices into two connected pieces. The
external momentum flowing across the cut between the two pieces appears in the second Symanzik
polynomial through its Minkowski square.

In this module we define `FeynmanGraph.Kinematics.twoForestMomentumSquared` symmetrically as minus
one half of the sum of Minkowski inner products of external momenta at vertices in different
connected pieces. For a spanning 2-forest, this equals minus the Minkowski inner product of the
total external momenta entering the two pieces. Under overall momentum conservation, it equals the
Minkowski square of the total external momentum entering either piece. When external momentum
enters at only two vertices, the cut momentum squared vanishes for a spanning 2-forest joining
them. The cut momentum squared vanishes for zero external momenta. It is invariant under
simultaneous Lorentz transformations.

## ii. Key results

- `FeynmanGraph.Kinematics.twoForestMomentumSquared` : the squared external momentum flowing
  across the cut of a spanning 2-forest.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_eq_neg_minkowskiProduct` : for a spanning
  2-forest, the cut momentum squared equals minus the Minkowski inner product of the total
  external momenta entering the two connected pieces.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_eq_minkowskiProduct_self` : under overall
  momentum conservation, the cut momentum squared equals the Minkowski square of the total
  external momentum entering the connected piece of any vertex.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_eq_ite_reachable` : when external momentum
  enters at only two vertices, the cut momentum squared vanishes for the spanning 2-forests
  joining them, and is otherwise minus the Minkowski product of their momenta.
- `FeynmanGraph.Kinematics.twoForestMomentumSquared_lorentz_smul` : the cut momentum squared is
  invariant under simultaneous Lorentz transformations of all external momenta.

## iii. Table of contents

- A. External momentum squared across a spanning 2-forest
- B. Two-vertex graphs

## iv. References

* Bogner and Weinzierl, Feynman graph polynomials, section 4, eqs. (29)–(30), the squared
  momentum flowing through the cut lines of a spanning 2-forest.
  <https://arxiv.org/pdf/1002.3458#page=10>. [ref: bogner_weinzierl_2010]

-/

@[expose] public section

open scoped Lorentz.Vector

namespace FeynmanGraph.Kinematics

variable {V E : Type*} {d : ℕ} {K : Kinematics V E d}

/-!

## A. External momentum squared across a spanning 2-forest

-/

variable (K) in
open Classical in
/-- The squared external momentum flowing across the cut of a spanning 2-forest. It is defined as
minus one half of the sum of the Minkowski products of the external momenta at pairs of vertices in
different pieces. When the external momenta are conserved, it equals the Minkowski square of the
total momentum entering either piece. -/
noncomputable def twoForestMomentumSquared [Fintype V] (F : Set E) : ℝ :=
  -(1 / 2 : ℝ) * ∑ u : V,
    ∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable u w},
      ⟪K.externalMomentum u, K.externalMomentum w⟫ₘ

/-- For a spanning 2-forest, the cut momentum squared equals minus the Minkowski inner product of
the total external momenta entering the two connected pieces. -/
lemma twoForestMomentumSquared_eq_neg_minkowskiProduct [Fintype V] {F : Set E}
    (hF : K.IsSpanningTwoForest F) (v : V)
    [DecidablePred fun u : V => (K.toSimpleGraph F).Reachable u v] :
    K.twoForestMomentumSquared F =
      -⟪∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v}, K.externalMomentum u,
        ∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable w v}, K.externalMomentum w⟫ₘ := by
  rw [twoForestMomentumSquared]
  have hsum :
      (open Classical in
        ∑ u : V, ∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable u w},
          ⟪K.externalMomentum u, K.externalMomentum w⟫ₘ) =
      (∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v},
        ∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable w v},
          ⟪K.externalMomentum u, K.externalMomentum w⟫ₘ) +
      (∑ u ∈ {u : V | ¬ (K.toSimpleGraph F).Reachable u v},
        ∑ w ∈ {w : V | (K.toSimpleGraph F).Reachable w v},
          ⟪K.externalMomentum u, K.externalMomentum w⟫ₘ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : V => (K.toSimpleGraph F).Reachable u v)]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
      have huv : (K.toSimpleGraph F).Reachable u v := (Finset.mem_filter.mp hu).2
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact not_congr ⟨fun h => h.symm.trans huv, fun h => huv.trans h.symm⟩
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
      have huv : ¬ (K.toSimpleGraph F).Reachable u v := (Finset.mem_filter.mp hu).2
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by_contra fun hwv => h (hF.reachable_toSimpleGraph_of_not_reachable huv hwv),
        fun hwv huw => huv (huw.trans hwv)⟩
  rw [hsum]
  simp_rw [← map_sum, Lorentz.Vector.minkowskiProduct_symm (K.externalMomentum _), ← map_sum]
  rw [Lorentz.Vector.minkowskiProduct_symm
    (∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable w v}, K.externalMomentum w)]
  ring

/-- Under overall momentum conservation, the cut momentum squared of a spanning 2-forest equals
the Minkowski square of the total external momentum entering the connected piece of any vertex. -/
lemma twoForestMomentumSquared_eq_minkowskiProduct_self [Fintype V] {F : Set E}
    (hF : K.IsSpanningTwoForest F) (hp : ∑ u : V, K.externalMomentum u = 0) (v : V)
    [DecidablePred fun u : V => (K.toSimpleGraph F).Reachable u v] :
    K.twoForestMomentumSquared F =
      ⟪∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v}, K.externalMomentum u,
        ∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v}, K.externalMomentum u⟫ₘ := by
  have hpart : (∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v}, K.externalMomentum u) +
      (∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable w v}, K.externalMomentum w) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hp]
  have hneg : (∑ w ∈ {w : V | ¬ (K.toSimpleGraph F).Reachable w v}, K.externalMomentum w) =
      -(∑ u ∈ {u : V | (K.toSimpleGraph F).Reachable u v}, K.externalMomentum u) :=
    eq_neg_of_add_eq_zero_right hpart
  rw [K.twoForestMomentumSquared_eq_neg_minkowskiProduct hF v, hneg, map_neg, neg_neg]

/-- When external momentum enters a Feynman graph at only two vertices, the cut momentum squared
of a spanning 2-forest is zero if the spanning 2-forest joins the two vertices, and minus the
Minkowski product of their external momenta if it does not. -/
lemma twoForestMomentumSquared_eq_ite_reachable [Fintype V] [DecidableEq V] {F : Set E}
    (hF : K.IsSpanningTwoForest F) {a b : V} (hab : a ≠ b)
    (hp : ∀ v, v ≠ a → v ≠ b → K.externalMomentum v = 0)
    [Decidable ((K.toSimpleGraph F).Reachable a b)] :
    K.twoForestMomentumSquared F = if (K.toSimpleGraph F).Reachable a b then 0
      else -⟪K.externalMomentum a, K.externalMomentum b⟫ₘ := by
  classical
  have hsplit : ∀ v, K.externalMomentum v = (if v = a then K.externalMomentum a else 0) +
      (if v = b then K.externalMomentum b else 0) := by
    intro v
    by_cases hva : v = a
    · subst hva
      simp [hab]
    by_cases hvb : v = b
    · subst hvb
      simp [hva]
    simp [hva, hvb, hp v hva hvb]
  have hsum : ∀ s : Finset V, ∑ u ∈ s, K.externalMomentum u =
      (if a ∈ s then K.externalMomentum a else 0) +
        (if b ∈ s then K.externalMomentum b else 0) := by
    intro s
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
  rw [K.twoForestMomentumSquared_eq_neg_minkowskiProduct hF a, hsum, hsum]
  by_cases hr : (K.toSimpleGraph F).Reachable a b
  · simp [hr, hr.symm]
  · have hr' : ¬ (K.toSimpleGraph F).Reachable b a := fun h => hr h.symm
    simp [hr, hr']

/-- The cut momentum squared vanishes when all external momenta are zero. -/
lemma twoForestMomentumSquared_eq_zero_of_externalMomentum_eq_zero [Fintype V] (F : Set E)
    (hp : K.externalMomentum = 0) :
    K.twoForestMomentumSquared F = 0 := by
  classical
  simp [twoForestMomentumSquared, hp]

/-- The cut momentum squared is invariant under simultaneous Lorentz transformations of all
external momenta. -/
lemma twoForestMomentumSquared_lorentz_smul [Fintype V] (F : Set E) (Λ : LorentzGroup d) :
    ({ K with externalMomentum := fun v => Λ • K.externalMomentum v }).twoForestMomentumSquared F =
      K.twoForestMomentumSquared F := by
  classical
  simp only [twoForestMomentumSquared, Lorentz.Vector.minkowskiProduct_invariant]

/-!

## B. Two-vertex graphs

-/

/-- Cutting every propagator of a two-vertex graph gives minus the Minkowski
product of the two incoming momenta as the squared cut momentum. -/
lemma twoForestMomentumSquared_empty {B : Kinematics (Fin 2) E d}
    (hf : B.IsSpanningTwoForest ∅) :
    B.twoForestMomentumSquared ∅ = -⟪B.externalMomentum 0, B.externalMomentum 1⟫ₘ := by
  classical
  have hg : B.toSimpleGraph ∅ = ⊥ := by
    ext i j
    simp [toSimpleGraph_adj]
  rw [B.twoForestMomentumSquared_eq_neg_minkowskiProduct hf 0]
  simp [Finset.sum_filter, Fin.sum_univ_two, hg, SimpleGraph.reachable_bot]

variable {B : Kinematics (Fin 2) (Fin 2) d}

/-- The squared cut momentum of a bubble is minus the Minkowski product of the two
incoming external momenta. -/
lemma twoForestMomentumSquared_empty_of_cycle_two (h : B.toFeynmanGraph = cycle 2) :
    B.twoForestMomentumSquared ∅ = -⟪B.externalMomentum 0, B.externalMomentum 1⟫ₘ := by
  classical
  have hf : B.IsSpanningTwoForest ∅ := by
    simpa [h, isSpanningTwoForest_cycle_iff] using
      (show (cycle 2).IsSpanningTwoForest (↑(∅ : Finset (Fin 2))) by
        rw [isSpanningTwoForest_cycle_iff]; simp)
  exact twoForestMomentumSquared_empty hf

end FeynmanGraph.Kinematics
