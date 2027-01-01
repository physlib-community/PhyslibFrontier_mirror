/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!

# Counting connected sets of vertices

## i. Overview

A finite connected set of `n` vertices can be visited by a closed walk of length `2 (n - 1)`.
The walk goes along each edge of a spanning tree and back. In a graph whose degrees are at most
`Δ`, there are at most `Δ ^ m` walks of length `m` from a vertex. Hence at most
`Δ ^ (2 (n - 1))` connected sets of `n` vertices contain a given vertex.

## ii. Key results

- `SimpleGraph.exists_walk_support_toFinset_eq` : a closed walk visiting a connected set.
- `SimpleGraph.card_le_pow_of_forall_mem_preconnected` : the number of connected sets of a given
  size containing a vertex grows at most exponentially with the size.

## iii. Table of contents

- A. Walks visiting a connected set
- B. Counting walks and connected sets

## iv. References

- No references.

-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-! ## A. Walks visiting a connected set -/

/-- A finite connected set of vertices containing `v` is visited by a closed walk from `v` whose
length is twice one less than the number of vertices. -/
lemma exists_walk_support_toFinset_eq {s : Finset V} {v : V} (hv : v ∈ s)
    (hs : (G.induce (s : Set V)).Preconnected) :
    ∃ w : G.Walk v v, w.length = 2 * (s.card - 1) ∧ w.support.toFinset = s := by
  have key : ∀ n < s.card, ∃ t ⊆ s, v ∈ t ∧ t.card = n + 1 ∧
      ∃ w : G.Walk v v, w.length = 2 * n ∧ w.support.toFinset = t := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨{v}, by simpa, by simp, by simp, .nil, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, hts, hvt, htc, w, hwl, hws⟩ := ih (by omega)
      obtain ⟨a, hat, b, hbs, hbt, hab⟩ : ∃ a ∈ t, ∃ b ∈ s, b ∉ t ∧ G.Adj a b := by
        obtain ⟨c, hcs, hct⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show t.card < s.card by omega)
        obtain ⟨p⟩ := hs ⟨v, hv⟩ ⟨c, hcs⟩
        obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart {y | y.1 ∈ t} hvt hct
        exact ⟨_, h₁, _, d.snd.2, h₂, d.adj⟩
      have haw : a ∈ w.support := by rwa [← List.mem_toFinset, hws]
      refine ⟨insert b t, Finset.insert_subset hbs hts, Finset.mem_insert_of_mem hvt,
        by rw [Finset.card_insert_of_notMem hbt, htc],
        (w.takeUntil a haw).append (.cons hab (.cons hab.symm (w.dropUntil a haw))), ?_, ?_⟩
      · have := congrArg Walk.length (w.take_spec haw)
        simp only [Walk.length_append, Walk.length_cons] at this ⊢
        omega
      · ext y
        have hy : y ∈ t ↔ y ∈ (w.takeUntil a haw).support ∨ y ∈ (w.dropUntil a haw).support := by
          rw [← Walk.mem_support_append_iff, w.take_spec haw, ← hws, List.mem_toFinset]
        have ha : y = a → y ∈ (w.dropUntil a haw).support := fun h => by
          rw [h]
          exact Walk.start_mem_support _
        simp only [List.mem_toFinset, Finset.mem_insert, Walk.mem_support_append_iff,
          Walk.support_cons, List.mem_cons, hy]
        tauto
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨v, hv⟩
  obtain ⟨t, hts, -, htc, w, hwl, hws⟩ := key (s.card - 1) (by omega)
  exact ⟨w, hwl, hws.trans (Finset.eq_of_subset_of_card_le hts (by omega))⟩

/-! ## B. Counting walks and connected sets -/

variable [G.LocallyFinite] {Δ : ℕ}

/-- If every degree is at most `Δ`, the walks of length `n` from a vertex visit at most `Δ ^ n`
different lists of vertices. -/
lemma exists_card_le_pow_forall_support_mem (hΔ : ∀ v, G.degree v ≤ Δ) (n : ℕ) (v : V) :
    ∃ P : Finset (List V), P.card ≤ Δ ^ n ∧
      ∀ u (w : G.Walk v u), w.length = n → w.support ∈ P := by
  induction n generalizing v with
  | zero =>
    refine ⟨{[v]}, by simp, fun u w hw => ?_⟩
    cases w <;> simp at hw ⊢
  | succ n ih =>
    choose P hP hmem using ih
    refine ⟨(G.neighborFinset v).biUnion fun a => (P a).image (v :: ·), ?_, fun u w hw => ?_⟩
    · rw [pow_succ']
      exact (Finset.card_biUnion_le_card_mul _ _ _ fun a _ =>
        Finset.card_image_le.trans (hP a)).trans (Nat.mul_le_mul_right _ (hΔ v))
    · cases w with
      | nil => simp at hw
      | cons h p =>
        exact Finset.mem_biUnion.2 ⟨_, (G.mem_neighborFinset _ _).2 h,
          Finset.mem_image_of_mem _ (hmem _ _ p (by simpa using hw))⟩

/-- If every degree is at most `Δ`, at most `Δ ^ (2 (n - 1))` connected sets of `n` vertices
contain a given vertex. -/
lemma card_le_pow_of_forall_mem_preconnected (hΔ : ∀ v, G.degree v ≤ Δ) {n : ℕ} (v : V)
    (F : Finset (Finset V))
    (hF : ∀ s ∈ F, v ∈ s ∧ s.card = n ∧ (G.induce (s : Set V)).Preconnected) :
    F.card ≤ Δ ^ (2 * (n - 1)) := by
  obtain ⟨P, hP, hmem⟩ := exists_card_le_pow_forall_support_mem hΔ (2 * (n - 1)) v
  refine (Finset.card_le_card (t := P.image List.toFinset) fun s hs => ?_).trans
    (Finset.card_image_le.trans hP)
  obtain ⟨hv, hn, hc⟩ := hF s hs
  obtain ⟨w, hwl, hws⟩ := exists_walk_support_toFinset_eq hv hc
  exact Finset.mem_image.2 ⟨_, hmem _ w (hn ▸ hwl), hws⟩

end SimpleGraph
