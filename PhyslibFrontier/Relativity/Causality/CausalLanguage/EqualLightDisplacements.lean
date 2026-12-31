/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CommonWavefronts
import PhyslibFrontier.Mathematics.ForMathlib.Data.Sum.Basic
/-!

# Equal light displacements in the causal language

## i. Overview

Two emissions separated by a timelike interval cannot lie on a common plane wavefront.
To compare arbitrary light signals we introduce a third signal. We compare each original
signal with the third between common wavefronts. The two comparisons may use different
wavefront directions.

In Minkowski spacetime with at least two spatial dimensions the resulting causal formula
expresses equality of future-directed nonzero lightlike displacements. Thus we can copy a
light signal to any emission event and determine its new reception uniquely. In particular
we can continue a signal along its own ray by an equal displacement, giving an affine
midpoint test on light rays.

## ii. Key results

- `realize_equalLightDisplacementsFormula` : two comparisons with an intermediate signal
  are expressible in the causal language.
- `equalLightDisplacements_iff` : in at least two spatial dimensions the causal test detects
  equal nonzero future-directed lightlike displacements.
- `existsUnique_equalLightDisplacements` : in at least two spatial dimensions each new
  emission event determines a unique copy of a nontrivial light signal.
- `equalLightDisplacements_iff_add_eq_add` : in at least two spatial dimensions the causal
  test on consecutive light signals detects the affine midpoint.

## iii. Table of contents

- A. Comparison through an intermediate signal
- B. Transport of light signals in Minkowski spacetime

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_sub₂ map_smul₂)

/-!

## A. Comparison through an intermediate signal

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- The causal test for equal displacements of light signals from `p` to `q` and from
`r` to `s`. An intermediate signal from `x` to `y` allows comparison even for timelike
separated emissions. -/
def EqualLightDisplacements (p q r s : M) : Prop :=
  ∃ x y, CommonWavefronts p q x y ∧ CommonWavefronts r s x y

lemma equalLightDisplacements_iff_exists_commonWavefronts {p q r s : M} :
    EqualLightDisplacements p q r s ↔
      ∃ x y, CommonWavefronts p q x y ∧ CommonWavefronts r s x y := Iff.rfl

/-- The first-order test for equal light displacements with two bound events for the
intermediate signal. -/
def equalLightDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let lift (i : α ⊕ Fin n) := (i.map id Fin.castSucc).map id Fin.castSucc
  let x : α ⊕ Fin (n + 2) := .inr (Fin.last n).castSucc
  let y : α ⊕ Fin (n + 2) := .inr (Fin.last (n + 1))
  ∃' ∃' (commonWavefrontsFormula (lift p) (lift q) x y ⊓
    commonWavefrontsFormula (lift r) (lift s) x y)

@[simp]
lemma realize_equalLightDisplacementsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (equalLightDisplacementsFormula p q r s).Realize v xs ↔
      EqualLightDisplacements (Sum.elim v xs p) (Sum.elim v xs q) (Sum.elim v xs r)
        (Sum.elim v xs s) := by
  simp [equalLightDisplacementsFormula, equalLightDisplacements_iff_exists_commonWavefronts,
    Sum.elim_map_apply, ← Function.comp_assoc, Fin.snoc_comp_castSucc]

/-- Causal isomorphisms preserve the test for equal light displacements. -/
@[simp]
lemma map_equalLightDisplacements_iff (g : M ≃[Language.causal] N) {p q r s : M} :
    EqualLightDisplacements (g p) (g q) (g r) (g s) ↔ EqualLightDisplacements p q r s := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, s])
    (equalLightDisplacementsFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Transport of light signals in Minkowski spacetime

-/

variable {d : ℕ}

/-- In positive spatial dimension light signals passing the causal test for equal light
displacements have equal displacements. -/
lemma EqualLightDisplacements.sub_eq_sub {p q r s : SpaceTime (d + 1)}
    (h : EqualLightDisplacements p q r s) : s - r = q - p := by
  obtain ⟨x, y, hp, hr⟩ := equalLightDisplacements_iff_exists_commonWavefronts.mp h
  exact hr.sub_eq_sub.symm.trans hp.sub_eq_sub

variable {p q r s : SpaceTime (d + 2)}

/-- In at least two spatial dimensions every translate of a nontrivial light signal passes
the causal test for equal displacements. -/
lemma equalLightDisplacements_add_sub (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p)
    (r : SpaceTime (d + 2)) : EqualLightDisplacements p q r (r + (q - p)) := by
  have hw : q - p ∈ futureLightConeBoundary 0 := by
    simpa [mem_futureLightConeBoundary_iff] using hp
  have hw0 := sub_ne_zero.mpr hq
  obtain ⟨u, hu, hu0, hwu, _⟩ := exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero
    hw hw0 hw hw0
  obtain ⟨v, hv, _, huv, hwv⟩ := exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero
    hu hu0 hw hw0
  let x := p + (⟪r - p, v⟫ₘ / ⟪u, v⟫ₘ) • u
  have hx : ⟪x - p, u⟫ₘ = 0 := by
    rw [add_sub_cancel_left, map_smul₂, minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary
      hu, smul_eq_mul, mul_zero]
  have hx' : ⟪x - r, v⟫ₘ = 0 := by
    rw [← sub_sub_sub_cancel_right x r p, map_sub₂, add_sub_cancel_left, map_smul₂,
      smul_eq_mul, div_mul_cancel₀ _ huv, sub_self]
  rw [equalLightDisplacements_iff_exists_commonWavefronts]
  refine ⟨x, _, commonWavefronts_add_sub hp hq hu hwu hx, ?_⟩
  have hr := add_mem_futureLightConeBoundary hw r
  have hs : r + (q - p) ≠ r := by simpa using hw0
  simpa only [add_sub_cancel_left] using
    commonWavefronts_add_sub hr hs hv (by rwa [add_sub_cancel_left]) hx'

/-- In at least two spatial dimensions the causal comparison via an intermediate signal
characterizes pairs of nontrivial light signals with equal displacements. -/
lemma equalLightDisplacements_iff : EqualLightDisplacements p q r s ↔
    q ∈ futureLightConeBoundary p ∧ q ≠ p ∧ s - r = q - p := by
  constructor
  · intro h
    obtain ⟨x, y, hx, _⟩ := equalLightDisplacements_iff_exists_commonWavefronts.mp h
    have hp := (commonWavefronts_iff.mp hx).1
    rw [parallelLightSignals_iff, futureLightCone_eq] at hp
    exact ⟨hp.1, hp.2.1, h.sub_eq_sub⟩
  · rintro ⟨hp, hq, he⟩
    simpa only [← he, add_sub_cancel] using equalLightDisplacements_add_sub hp hq r

/-- In at least two spatial dimensions a nontrivial light signal has a unique copy from
any emission event according to the causal test for equal light displacements. -/
lemma existsUnique_equalLightDisplacements (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p)
    (r : SpaceTime (d + 2)) : ∃! s, EqualLightDisplacements p q r s := by
  refine ⟨_, equalLightDisplacements_add_sub hp hq r, fun s hs => ?_⟩
  rw [← hs.sub_eq_sub, add_sub_cancel]

/-- In at least two spatial dimensions a nontrivial light signal and its continuation pass
the causal test for equal light displacements exactly when the first reception is the midpoint. -/
lemma equalLightDisplacements_iff_add_eq_add (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p) :
    EqualLightDisplacements p q q s ↔ p + s = q + q := by
  rw [equalLightDisplacements_iff, and_iff_right hp, and_iff_right hq]
  constructor <;> intro h <;> linear_combination (norm := abel) h

end FirstOrder.Language.causal
