/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.EqualLightDisplacements
/-!

# Equal lightlike displacements of either direction in the causal language

## i. Overview

The causal test for equal light displacements only covers nontrivial signals which travel to the
future. To build the comparison of arbitrary displacements we also need signals which travel to
the past, and the trivial signal which does not move. We allow these by reading a signal from `p`
to `q` backwards when `p` is on the future light cone of `q`, and by allowing both displacements
to vanish.

In Minkowski spacetime with at least two spatial dimensions the resulting causal formula holds
exactly when both displacements are equal and lightlike.

## ii. Key results

- `realize_equalSignedLightDisplacementsFormula` : the causal order expresses the comparison of
  lightlike displacements of either direction.
- `map_equalSignedLightDisplacements_iff` : causal isomorphisms preserve the comparison of
  lightlike displacements.
- `equalSignedLightDisplacements_iff` : in at least two spatial dimensions the causal test for
  equal lightlike displacements holds exactly when the first displacement is lightlike and the
  second displacement equals it.

## iii. Table of contents

- A. Comparison of lightlike displacements
- B. Lightlike displacements in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime

/-!

## A. Comparison of lightlike displacements

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- The causal test for equal lightlike displacements from `p` to `q` and from `r` to `s`.
Either both displacements vanish, or both are nonzero light signals in the same direction of
time, possibly reading the signals backwards. -/
def EqualSignedLightDisplacements (p q r s : M) : Prop :=
  (q = p ∧ s = r) ∨ EqualLightDisplacements p q r s ∨ EqualLightDisplacements q p s r

lemma equalSignedLightDisplacements_iff_or {p q r s : M} : EqualSignedLightDisplacements p q r s ↔
    (q = p ∧ s = r) ∨ EqualLightDisplacements p q r s ∨ EqualLightDisplacements q p s r :=
  Iff.rfl

/-- The first-order test for equal lightlike displacements of either direction. -/
def equalSignedLightDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  ((Term.var q).bdEqual (Term.var p) ⊓ (Term.var s).bdEqual (Term.var r)) ⊔
    (equalLightDisplacementsFormula p q r s ⊔ equalLightDisplacementsFormula q p s r)

@[simp]
lemma realize_equalSignedLightDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (equalSignedLightDisplacementsFormula p q r s).Realize v xs ↔
      EqualSignedLightDisplacements (Sum.elim v xs p) (Sum.elim v xs q) (Sum.elim v xs r)
        (Sum.elim v xs s) := by
  simp [equalSignedLightDisplacementsFormula, equalSignedLightDisplacements_iff_or]

/-- Causal isomorphisms preserve the test for equal lightlike displacements. -/
@[simp]
lemma map_equalSignedLightDisplacements_iff (g : M ≃[Language.causal] N) {p q r s : M} :
    EqualSignedLightDisplacements (g p) (g q) (g r) (g s) ↔
      EqualSignedLightDisplacements p q r s := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, s])
    (equalSignedLightDisplacementsFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Lightlike displacements in Minkowski spacetime

-/

variable {d : ℕ} {p q r s : SpaceTime (d + 2)}

/-- In at least two spatial dimensions the causal test for equal lightlike displacements holds
exactly when the first displacement is lightlike and the second displacement equals it. -/
lemma equalSignedLightDisplacements_iff :
    EqualSignedLightDisplacements p q r s ↔ ⟪q - p, q - p⟫ₘ = 0 ∧ s - r = q - p := by
  constructor
  · rintro (⟨rfl, rfl⟩ | h | h)
    · simp
    · rw [equalLightDisplacements_iff] at h
      exact ⟨(mem_futureLightConeBoundary_iff.mp h.1).1, h.2.2⟩
    · rw [equalLightDisplacements_iff] at h
      refine ⟨?_, by rw [← neg_sub r s, h.2.2, neg_sub]⟩
      rw [← minkowskiProduct_sub_sub_self_comm]
      exact (mem_futureLightConeBoundary_iff.mp h.1).1
  · rintro ⟨hn, he⟩
    by_cases hq : q = p
    · subst hq
      exact Or.inl ⟨rfl, by simpa [sub_eq_zero] using he⟩
    · refine Or.inr ?_
      rcases mem_futureLightConeBoundary_or_mem_iff.mpr hn with h | h
      · exact Or.inl (equalLightDisplacements_iff.mpr ⟨h, hq, he⟩)
      · exact Or.inr (equalLightDisplacements_iff.mpr
          ⟨h, fun e => hq e.symm, by rw [← neg_sub s r, he, neg_sub]⟩)

end FirstOrder.Language.causal
