/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.ChronologicalFuture
/-!

# Axioms for the causal order of special relativity

## i. Overview

In this module we write down axioms for cause and effect in special relativity, as sentences of
the causal language. Every axiom is a piece of data, `causal.Axiom.sentence`, and the set of all of
them is `causalTheory`. A spacetime `M` satisfies the axioms when `M ⊨ causalTheory`. The axioms
say the following.

- The causal order is a partial order. In particular there are no causal loops.
- If `q` is in the causal future of `p`, then a light signal from `p` can be reflected at some
  event so that it arrives at `q`.
- If everything in the chronological future of `q` is also in that of `p`, then `q` is in the
  causal future of `p`.

We then derive results from the axioms alone, so they hold in every spacetime that satisfies them.
No event is in its own chronological future. If a signal travels from `p` to `q`, then another one
from `q` to `r`, and one of the two is slower than light, then `r` is in the chronological future of
`p`. A set of events with these properties, and a causal order which is a partial order, is what
Kronheimer and Penrose call a causal space.

Moreover, any one of the causal order, the light cones and the chronological order determines the
other two. So a bijection of events which preserves one of them, in both directions, preserves all
three. The theorem of Alexandrov and Zeeman says which bijections of Minkowski spacetime do this.
With at least two dimensions of space, they are the combinations of an orthochronous Lorentz
transformation, a dilation by a positive factor and a translation. These combinations, and the
theorem itself, are in
`PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslation`.

Minkowski spacetime satisfies the axioms when it has at least one dimension of space. This is
proved in `PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure`. The axioms do not
single out Minkowski spacetime. For example, they say nothing about its dimension.

## ii. Key results

- `FirstOrder.Language.causalTheory` : the axioms, as a set of sentences of the causal language.
- `FirstOrder.Language.causalTheory.mem_chronologicalFuture_of_mem_causalFuture_left`,
  `FirstOrder.Language.causalTheory.mem_chronologicalFuture_of_mem_causalFuture_right` : two
  successive signals, one of them slower than light, lead into the chronological future.
- `FirstOrder.Language.causalTheory.mem_causalFuture_iff_exists_mem_futureLightCone` : light signals
  determine the causal order.
- `FirstOrder.Language.causalTheory.mem_causalFuture_iff_chronologicalFuture_subset` : the
  chronological order determines the causal order.
- `FirstOrder.Language.causalTheory.forall_map_mem_causalFuture_iff_futureLightCone`,
  `FirstOrder.Language.causalTheory.forall_map_mem_causalFuture_iff_chronologicalFuture` : a
  bijection preserves one of the three relations if and only if it preserves the others.

## iii. Table of contents

- A. The axioms
- B. The causal order
- C. Light signals
- D. The chronological order
- E. Each of the three relations determines the others

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]
* García-Parrado & Senovilla, Causal structures and causal boundaries, definition 3.1. This
  is the definition of a causal space given by Kronheimer and Penrose.
  <https://ar5iv.labs.arxiv.org/html/gr-qc/0501069#S3.Thmdefi1>. [ref: garciaparrado_senovilla_2005]

-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-!

## A. The axioms

-/

/-- The names of the axioms for the causal order of special relativity. -/
inductive causal.Axiom
  /-- Every event is in its own causal future. -/
  | reflexivity
  /-- Two events which are each in the causal future of the other are the same event. -/
  | noCausalLoops
  /-- A cause of a cause is a cause. -/
  | transitivity
  /-- Causally related events are joined by a reflected light signal. -/
  | reflectedLightSignal
  /-- If the chronological future of one event is contained in that of another event, then the first
  event is in the causal future of the second. -/
  | chronologicalFutureSubset

open causal in
/-- The axioms for the causal order of special relativity, as sentences of the causal language. -/
def causal.Axiom.sentence : causal.Axiom → Language.causal.Sentence
  | .reflexivity => causalFutureSymbol.reflexive
  | .noCausalLoops => causalFutureSymbol.antisymmetric
  | .transitivity => causalFutureSymbol.transitive
  | .reflectedLightSignal => ∀' ∀' (causalFutureFormula (.inr 0) (.inr 1) ⟹
      ∃' (futureLightConeFormula (.inr 0) (.inr 2) ⊓ futureLightConeFormula (.inr 2) (.inr 1)))
  | .chronologicalFutureSubset => ∀' ∀' ((∀' (chronologicalFutureFormula (.inr 1) (.inr 2) ⟹
      chronologicalFutureFormula (.inr 0) (.inr 2))) ⟹ causalFutureFormula (.inr 0) (.inr 1))

/-- The axioms for the causal order of special relativity, as a set of sentences of the causal
language. They say that the causal order is a partial order, that causally related events are
joined by a reflected light signal, and that the chronological order determines the causal order.

Results derived from `causalTheory` hold in every spacetime which satisfies the axioms. Minkowski
spacetime with at least one dimension of space is one of them. The axioms do not single it out, so
they are not a complete set of axioms for special relativity. -/
def causalTheory : Language.causal.Theory := Set.range causal.Axiom.sentence

namespace causalTheory

open causal

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- What it means for a spacetime to satisfy the axioms. -/
lemma model_iff : M ⊨ causalTheory ↔
    (∀ p : M, p ∈ causalFuture p) ∧
    (∀ p q : M, q ∈ causalFuture p → p ∈ causalFuture q → p = q) ∧
    (∀ p q r : M, q ∈ causalFuture p → r ∈ causalFuture q → r ∈ causalFuture p) ∧
    (∀ p q : M, q ∈ causalFuture p → ∃ r ∈ futureLightCone p, q ∈ futureLightCone r) ∧
    (∀ p q : M, chronologicalFuture q ⊆ chronologicalFuture p → q ∈ causalFuture p) := by
  have h : M ⊨ causalTheory ↔ ∀ a : causal.Axiom, M ⊨ a.sentence := by
    simp [causalTheory, Theory.model_iff]
  have hlight : M ⊨ causal.Axiom.reflectedLightSignal.sentence ↔ ∀ p q : M, q ∈ causalFuture p →
      ∃ r ∈ futureLightCone p, q ∈ futureLightCone r := by
    simp [causal.Axiom.sentence, Sentence.Realize, Formula.Realize, Fin.snoc]
  have hchron : M ⊨ causal.Axiom.chronologicalFutureSubset.sentence ↔ ∀ p q : M,
      chronologicalFuture q ⊆ chronologicalFuture p → q ∈ causalFuture p := by
    simp [causal.Axiom.sentence, Sentence.Realize, Formula.Realize, Fin.snoc, Set.subset_def]
  rw [h, ← hlight, ← hchron]
  simp only [mem_causalFuture_iff_relMap]
  constructor
  · intro h
    exact ⟨(Relations.realize_reflexive.mp (h .reflexivity)).refl,
      (Relations.realize_antisymmetric.mp (h .noCausalLoops)).antisymm,
      (Relations.realize_transitive.mp (h .transitivity)).trans, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ (_ | _ | _ | _ | _)
    exacts [Relations.realize_reflexive.mpr ⟨h1⟩, Relations.realize_antisymmetric.mpr ⟨h2⟩,
      Relations.realize_transitive.mpr ⟨h3⟩, h4, h5]

variable [hM : M ⊨ causalTheory] {p q r : M}

/-!

## B. The causal order

-/

/-- Every event is in its own causal future. -/
lemma mem_causalFuture_self (p : M) : p ∈ causalFuture p := (model_iff.mp hM).1 p

/-- Two events which are each in the causal future of the other are the same event. So there are
no causal loops. -/
lemma eq_of_mem_causalFuture (hpq : q ∈ causalFuture p) (hqp : p ∈ causalFuture q) : p = q :=
  (model_iff.mp hM).2.1 p q hpq hqp

/-- If `q` is in the causal future of `p`, and `r` is in the causal future of `q`, then `r` is in
the causal future of `p`. -/
lemma mem_causalFuture_trans (hpq : q ∈ causalFuture p) (hqr : r ∈ causalFuture q) :
    r ∈ causalFuture p := (model_iff.mp hM).2.2.1 p q r hpq hqr

/-!

## C. Light signals

-/

/-- If `q` is in the causal future of `p`, then a light signal from `p` can be reflected at some
event `r` so that it arrives at `q`. -/
lemma exists_mem_futureLightCone_of_mem_causalFuture (hpq : q ∈ causalFuture p) :
    ∃ r ∈ futureLightCone p, q ∈ futureLightCone r := (model_iff.mp hM).2.2.2.1 p q hpq

/-- Every event is on its own future light cone. -/
lemma mem_futureLightCone_self (p : M) : p ∈ futureLightCone p := by
  refine mem_futureLightCone_iff.mpr ⟨mem_causalFuture_self p, fun r s hr hs => Or.inl ?_⟩
  rw [← eq_of_mem_causalFuture hr.1 hr.2, ← eq_of_mem_causalFuture hs.1 hs.2]
  exact mem_causalFuture_self p

/-- A light signal from `p` to `q` reaches every event causally between them. -/
lemma mem_futureLightCone_of_mem_causalFuture_left (hpq : q ∈ futureLightCone p)
    (hpr : r ∈ causalFuture p) (hrq : q ∈ causalFuture r) : r ∈ futureLightCone p := by
  rw [mem_futureLightCone_iff] at hpq ⊢
  exact ⟨hpr, fun a b ha hb => hpq.2 a b ⟨ha.1, mem_causalFuture_trans ha.2 hrq⟩
    ⟨hb.1, mem_causalFuture_trans hb.2 hrq⟩⟩

/-- A light signal from `p` to `q` continues to `q` from every event causally between them. -/
lemma mem_futureLightCone_of_mem_causalFuture_right (hpq : q ∈ futureLightCone p)
    (hpr : r ∈ causalFuture p) (hrq : q ∈ causalFuture r) : q ∈ futureLightCone r := by
  rw [mem_futureLightCone_iff] at hpq ⊢
  exact ⟨hrq, fun a b ha hb => hpq.2 a b ⟨mem_causalFuture_trans hpr ha.1, ha.2⟩
    ⟨mem_causalFuture_trans hpr hb.1, hb.2⟩⟩

/-!

## D. The chronological order

-/

/-- No event is in its own chronological future. -/
lemma notMem_chronologicalFuture_self (p : M) : p ∉ chronologicalFuture p :=
  fun h => (mem_chronologicalFuture_iff.mp h).2 (mem_futureLightCone_self p)

/-- If `q` is in the causal future of `p`, and `r` is in the chronological future of `q`, then `r`
is in the chronological future of `p`. -/
lemma mem_chronologicalFuture_of_mem_causalFuture_left (hpq : q ∈ causalFuture p)
    (hqr : r ∈ chronologicalFuture q) : r ∈ chronologicalFuture p := by
  rw [mem_chronologicalFuture_iff] at hqr ⊢
  exact ⟨mem_causalFuture_trans hpq hqr.1,
    fun h => hqr.2 (mem_futureLightCone_of_mem_causalFuture_right h hpq hqr.1)⟩

/-- If `q` is in the chronological future of `p`, and `r` is in the causal future of `q`, then `r`
is in the chronological future of `p`. -/
lemma mem_chronologicalFuture_of_mem_causalFuture_right (hpq : q ∈ chronologicalFuture p)
    (hqr : r ∈ causalFuture q) : r ∈ chronologicalFuture p := by
  rw [mem_chronologicalFuture_iff] at hpq ⊢
  exact ⟨mem_causalFuture_trans hpq.1 hqr,
    fun h => hpq.2 (mem_futureLightCone_of_mem_causalFuture_left h hpq.1 hqr)⟩

/-- If `q` is in the chronological future of `p`, and `r` is in that of `q`, then `r` is in the
chronological future of `p`. -/
lemma mem_chronologicalFuture_trans (hpq : q ∈ chronologicalFuture p)
    (hqr : r ∈ chronologicalFuture q) : r ∈ chronologicalFuture p :=
  mem_chronologicalFuture_of_mem_causalFuture_left (mem_chronologicalFuture_iff.mp hpq).1 hqr

/-!

## E. Each of the three relations determines the others

-/

/-- The event `q` is in the causal future of `p` if and only if a light signal from `p` can be
reflected so that it arrives at `q`. So light signals determine the causal order. -/
lemma mem_causalFuture_iff_exists_mem_futureLightCone :
    q ∈ causalFuture p ↔ ∃ r ∈ futureLightCone p, q ∈ futureLightCone r :=
  ⟨exists_mem_futureLightCone_of_mem_causalFuture, fun ⟨_, hpr, hrq⟩ =>
    mem_causalFuture_trans (mem_futureLightCone_iff.mp hpr).1 (mem_futureLightCone_iff.mp hrq).1⟩

/-- The event `q` is in the causal future of `p` if and only if the chronological future of `q` is
contained in that of `p`. So the chronological order determines the causal order. -/
lemma mem_causalFuture_iff_chronologicalFuture_subset :
    q ∈ causalFuture p ↔ chronologicalFuture q ⊆ chronologicalFuture p :=
  ⟨fun hpq _ hqr => mem_chronologicalFuture_of_mem_causalFuture_left hpq hqr,
    (model_iff.mp hM).2.2.2.2 p q⟩

variable [hN : N ⊨ causalTheory]

/-- A bijection between spacetimes preserves the causal order if and only if it preserves light
cones. -/
lemma forall_map_mem_causalFuture_iff_futureLightCone (e : M ≃ N) :
    (∀ p q, e q ∈ causalFuture (e p) ↔ q ∈ causalFuture p) ↔
      ∀ p q, e q ∈ futureLightCone (e p) ↔ q ∈ futureLightCone p := by
  refine ⟨fun h p q => map_mem_futureLightCone_iff (equivOfCausalFuture e h), fun h p q => ?_⟩
  simp_rw [mem_causalFuture_iff_exists_mem_futureLightCone, e.surjective.exists, h]

/-- A bijection between spacetimes preserves the causal order if and only if it preserves the
chronological order. -/
lemma forall_map_mem_causalFuture_iff_chronologicalFuture (e : M ≃ N) :
    (∀ p q, e q ∈ causalFuture (e p) ↔ q ∈ causalFuture p) ↔
      ∀ p q, e q ∈ chronologicalFuture (e p) ↔ q ∈ chronologicalFuture p := by
  refine ⟨fun h p q => map_mem_chronologicalFuture_iff (equivOfCausalFuture e h), fun h p q => ?_⟩
  simp_rw [mem_causalFuture_iff_chronologicalFuture_subset, Set.subset_def, e.surjective.forall, h]

end causalTheory

end FirstOrder.Language
