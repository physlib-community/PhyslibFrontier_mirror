/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.EqualSignedLightDisplacements
/-!

# Equal displacements in the causal language

## i. Overview

Every displacement is a sum of two lightlike displacements, each pointing to the future or to the
past. We call two displacements equal in the causal language if they can be split in this way
into two equal pairs of lightlike displacements. Here the splitting of the first displacement
uses one intermediate event, and that of the second uses another.

In Minkowski spacetime with at least two spatial dimensions this causal comparison detects equality
of the four-displacements. So the causal order alone defines the translations of spacetime, and
hence its affine structure, without a choice of coordinates or units.

## ii. Key results

- `realize_equalDisplacementsFormula` : a first-order formula expresses the causal test for equal
  displacements.
- `map_equalDisplacements_iff` : causal isomorphisms preserve the causal test for equal
  displacements.
- `equalDisplacements_iff` : in at least two spatial dimensions the causal test for equal
  displacements holds exactly when the four-displacements are equal.
- `existsUnique_equalDisplacements` : in at least two spatial dimensions every displacement has
  exactly one copy starting at any given event, according to the causal test for equal
  displacements.

## iii. Table of contents

- A. Comparison of displacements
- B. Displacements in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_smul₂)

/-!

## A. Comparison of displacements

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- The causal test for equal displacements from `p` to `q` and from `r` to `s`. It splits each
displacement into two lightlike displacements, with intermediate events `a` and `b`. -/
def EqualDisplacements (p q r s : M) : Prop :=
  ∃ a b, EqualSignedLightDisplacements p a r b ∧ EqualSignedLightDisplacements a q b s

lemma equalDisplacements_iff_exists {p q r s : M} : EqualDisplacements p q r s ↔
    ∃ a b, EqualSignedLightDisplacements p a r b ∧ EqualSignedLightDisplacements a q b s :=
  Iff.rfl

/-- The first-order test for equal displacements, with two bound events which split each
displacement into two lightlike displacements. -/
def equalDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let lift (i : α ⊕ Fin n) := (i.map id Fin.castSucc).map id Fin.castSucc
  let a : α ⊕ Fin (n + 2) := .inr (Fin.last n).castSucc
  let b : α ⊕ Fin (n + 2) := .inr (Fin.last (n + 1))
  ∃' ∃' (equalSignedLightDisplacementsFormula (lift p) a (lift r) b ⊓
    equalSignedLightDisplacementsFormula a (lift q) b (lift s))

@[simp]
lemma realize_equalDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (equalDisplacementsFormula p q r s).Realize v xs ↔
      EqualDisplacements (Sum.elim v xs p) (Sum.elim v xs q) (Sum.elim v xs r)
        (Sum.elim v xs s) := by
  simp [equalDisplacementsFormula, equalDisplacements_iff_exists, Sum.elim_map,
    ← Function.comp_assoc, Fin.snoc_comp_castSucc]

/-- Causal isomorphisms preserve the causal test for equal displacements. -/
@[simp]
lemma map_equalDisplacements_iff (g : M ≃[Language.causal] N) {p q r s : M} :
    EqualDisplacements (g p) (g q) (g r) (g s) ↔ EqualDisplacements p q r s := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, s])
    (equalDisplacementsFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Displacements in Minkowski spacetime

-/

variable {d : ℕ} {p q r s : SpaceTime (d + 2)}

/-- In at least two spatial dimensions the displacements which pass the causal test for equal
displacements are equal. -/
lemma EqualDisplacements.sub_eq_sub (h : EqualDisplacements p q r s) : s - r = q - p := by
  obtain ⟨a, b, h1, h2⟩ := h
  rw [equalSignedLightDisplacements_iff] at h1 h2
  rw [← sub_add_sub_cancel s b r, ← sub_add_sub_cancel q a p, h1.2, h2.2]

/-- In at least two spatial dimensions the causal test for equal displacements holds exactly
when the four-displacements are equal. -/
lemma equalDisplacements_iff : EqualDisplacements p q r s ↔ s - r = q - p := by
  refine ⟨EqualDisplacements.sub_eq_sub, fun h => ?_⟩
  obtain ⟨u, v, ⟨hu, _⟩, ⟨hv, _⟩, a, b, hab⟩ :=
    exists_eq_smul_add_smul_mem_futureLightConeBoundary (q - p)
  refine ⟨p + a • u, r + a • u, ?_, ?_⟩ <;> rw [equalSignedLightDisplacements_iff]
  · refine ⟨?_, by simp⟩
    rw [add_sub_cancel_left, map_smul₂, map_smul,
      minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hu]
    simp
  · have hq : q - (p + a • u) = b • v := by rw [← sub_sub, hab, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · rw [hq, map_smul₂, map_smul,
        minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv]
      simp
    · rw [hq, ← sub_sub, h, hab, add_sub_cancel_left]

/-- In at least two spatial dimensions every displacement has exactly one copy starting at any
given event, according to the causal test for equal displacements. -/
lemma existsUnique_equalDisplacements (p q r : SpaceTime (d + 2)) :
    ∃! s, EqualDisplacements p q r s := by
  refine ⟨r + (q - p), equalDisplacements_iff.mpr (by simp),
    fun s (hs : EqualDisplacements p q r s) => ?_⟩
  rw [← hs.sub_eq_sub]
  abel

/-- In at least two spatial dimensions the causal test for equal displacements is symmetric under
interchanging the two displacements. -/
lemma equalDisplacements_comm : EqualDisplacements p q r s ↔ EqualDisplacements r s p q := by
  rw [equalDisplacements_iff, equalDisplacements_iff, eq_comm]

/-- In at least two spatial dimensions the displacement from `p` to `q` equals that from `r` to
`s` exactly when the displacement from `p` to `r` equals that from `q` to `s`, by the causal test
for equal displacements. -/
lemma equalDisplacements_swap : EqualDisplacements p q r s ↔ EqualDisplacements p r q s := by
  rw [equalDisplacements_iff, equalDisplacements_iff]
  constructor <;> intro h <;> linear_combination (norm := abel) h

end FirstOrder.Language.causal
