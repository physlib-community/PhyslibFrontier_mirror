/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.FinCases
/-!

# The causal language

## i. Overview

In special relativity one can ask which statements about events need only the notion of cause and
effect. To make this question precise we need to treat statements as mathematical objects. In this
module we define the language in which they are written, the causal language. Its single
primitive statement says that the event `q` is in the causal future of the event `p`. All other
statements are built from it with "and", "or", "not", "for all events" and "there is an event".

We use the first-order languages of Mathlib. A statement is then a piece of data (a formula), and
it is separate from its meaning in a given spacetime. A spacetime is any set of events `M` with a
relation that interprets the primitive statement. Such an `M` is a `Language.causal.Structure`.

Mathlib's language of orders, `FirstOrder.Language.order`, also has a single relation between two
objects. We follow its design, but use a separate language because its symbol stands for a `≤` on
the objects. For events the symbol should stand for cause and effect, and not for some other order
on their coordinates.

An isomorphism of spacetimes `M ≃[Language.causal] N` is a bijection which preserves the causal
order in both directions. It preserves the truth of every formula.

## ii. Key results

- `FirstOrder.Language.causal` : the language with the causal order as its only primitive statement.
- `FirstOrder.Language.causal.causalFuture` : the causal future of an event in any spacetime.
- `FirstOrder.Language.causal.realize_map_pair_iff` : isomorphisms preserve every statement about
  two events.
- `FirstOrder.Language.causal.equivOfCausalFuture` : a bijection which preserves the causal order is
  an isomorphism of spacetimes.

## iii. Table of contents

- A. The language
- B. The causal future
- C. Isomorphisms of spacetimes

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure

/-!

## A. The language

-/

/-- The primitive statements of the causal language. There is only one. It says that the second of
two events is in the causal future of the first. -/
inductive causalRel : ℕ → Type
  | causalFuture : causalRel 2

/-- The causal language, the first-order language whose only primitive statement is that one event
is in the causal future of another.

It turns statements about cause and effect into mathematical objects. Axioms can then be written
down as data. One can also ask which other notions the causal order determines. The light cones are
an example, because they can be expressed in this language. -/
protected def causal : Language := ⟨fun _ => Empty, causalRel⟩

namespace causal

instance : Language.causal.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The symbol of the causal language for "the second event is in the causal future of the
first". -/
def causalFutureSymbol : Language.causal.Relations 2 := causalRel.causalFuture

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-!

## B. The causal future

-/

/-- The causal future of an event `p`, the set of events which a signal from `p` can reach. -/
def causalFuture (p : M) : Set M :=
  {q | RelMap causalFutureSymbol ![p, q]}

/-- The causal future is the interpretation of the primitive statement of the causal language. -/
lemma mem_causalFuture_iff_relMap {p q : M} :
    q ∈ causalFuture p ↔ RelMap causalFutureSymbol ![p, q] := Iff.rfl

/-- The formula stating that the event `j` is in the causal future of the event `i`. Here `i` and
`j` are variables. Each is either free, or introduced by "for all events" or "there is an
event". -/
def causalFutureFormula {α : Type*} {n : ℕ} (i j : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  causalFutureSymbol.boundedFormula₂ (Term.var i) (Term.var j)

/-- The formula for the causal future has the intended meaning in every spacetime. -/
@[simp]
lemma realize_causalFutureFormula {α : Type*} {n : ℕ} (i j : α ⊕ Fin n) (v : α → M)
    (xs : Fin n → M) : (causalFutureFormula i j).Realize v xs ↔
      Sum.elim v xs j ∈ causalFuture (Sum.elim v xs i) := by
  simp [causalFutureFormula, mem_causalFuture_iff_relMap]

/-!

## C. Isomorphisms of spacetimes

-/

/-- An isomorphism of spacetimes preserves every statement about two events. -/
lemma realize_map_pair_iff (g : M ≃[Language.causal] N) (φ : Language.causal.Formula (Fin 2))
    (p q : M) : φ.Realize ![g p, g q] ↔ φ.Realize ![p, q] := by
  rw [← StrongHomClass.realize_formula g φ]
  congr! 1
  ext i
  fin_cases i <;> rfl

/-- An isomorphism of spacetimes preserves causal futures. -/
@[simp]
lemma map_mem_causalFuture_iff (g : M ≃[Language.causal] N) {p q : M} :
    g q ∈ causalFuture (g p) ↔ q ∈ causalFuture p := by
  simpa [Formula.Realize] using
    realize_map_pair_iff g (causalFutureFormula (Sum.inl 0) (Sum.inl 1)) p q

/-- A bijection which preserves the causal order in both directions, as an isomorphism of
spacetimes. -/
def equivOfCausalFuture (e : M ≃ N)
    (h : ∀ p q, e q ∈ causalFuture (e p) ↔ q ∈ causalFuture p) : M ≃[Language.causal] N where
  toEquiv := e
  map_rel' := by
    rintro _ ⟨⟩ x
    have hx : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    have hex : e ∘ x = ![e (x 0), e (x 1)] := by
      ext i
      fin_cases i <;> rfl
    have h01 := h (x 0) (x 1)
    rw [mem_causalFuture_iff_relMap, mem_causalFuture_iff_relMap, ← hx, ← hex] at h01
    exact h01

/-- The isomorphism `equivOfCausalFuture` acts as the bijection it is made from. -/
@[simp]
lemma equivOfCausalFuture_apply (e : M ≃ N)
    (h : ∀ p q, e q ∈ causalFuture (e p) ↔ q ∈ causalFuture p) (p : M) :
    equivOfCausalFuture e h p = e p := rfl

end causal

end FirstOrder.Language
