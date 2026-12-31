/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.TranslatedNullHyperplane
import PhyslibFrontier.Mathematics.ForMathlib.Data.Sum.Basic
/-!

# Parallel light signals between common wavefronts

## i. Overview

Two parallel light signals can be compared if their emissions lie on one plane wavefront
and their receptions on another wavefront of the same plane wave. We require distinct
wavefronts so that the signals cross them rather than travel along them.

In Minkowski spacetime of positive spatial dimension this comparison implies equality of
four-displacements. Conversely, for equal light displacements it suffices to find a common
wavefront through the emissions transverse to the signals.

## ii. Key results

- `realize_commonWavefrontsFormula` : the causal order expresses the comparison of parallel
  light signals between common wavefronts.
- `CommonWavefronts.sub_eq_sub` : in positive spatial dimension parallel signals between
  common wavefronts have equal displacements.
- `commonWavefronts_add_sub` : in positive spatial dimension a transverse wavefront through
  both emissions allows comparison of a light signal with its translate.

## iii. Table of contents

- A. Comparing parallel signals
- B. Equality of light displacements

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime
open ContinuousLinearMap (map_add₂ map_sub₂ map_smul₂)

/-!

## A. Comparing parallel signals

-/

variable {M N : Type*} [Language.causal.Structure M] [Language.causal.Structure N]

/-- Parallel signals from `p` to `q` and from `r` to `s` between two common wavefronts.
The auxiliary signal from `p` to `a` specifies the wavefront direction for comparing
light displacements without a clock. -/
def CommonWavefronts (p q r s : M) : Prop :=
  ParallelLightSignals p q r s ∧ ∃ a, a ∈ futureLightCone p ∧ a ≠ p ∧
    q ∉ nullHyperplane p a ∧ r ∈ nullHyperplane p a ∧ s ∈ translatedNullHyperplane p a q

lemma commonWavefronts_iff {p q r s : M} : CommonWavefronts p q r s ↔
    ParallelLightSignals p q r s ∧ ∃ a, a ∈ futureLightCone p ∧ a ≠ p ∧
      q ∉ nullHyperplane p a ∧ r ∈ nullHyperplane p a ∧ s ∈ translatedNullHyperplane p a q :=
  Iff.rfl

/-- The causal formula comparing parallel light signals between common wavefronts. -/
def commonWavefrontsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n) :
    Language.causal.BoundedFormula α n :=
  let lift (i : α ⊕ Fin n) := i.map id Fin.castSucc
  let a : α ⊕ Fin (n + 1) := .inr (Fin.last n)
  let plane := nullHyperplaneFormula (lift p) a
  parallelLightSignalsFormula p q r s ⊓ ∃' (futureLightConeFormula (lift p) a ⊓
    (∼((Term.var a).bdEqual (Term.var (lift p))) ⊓ (∼(plane (lift q)) ⊓
      (plane (lift r) ⊓ translatedNullHyperplaneFormula (lift p) a (lift q) (lift s)))))

@[simp]
lemma realize_commonWavefrontsFormula {α : Type*} {n : ℕ} (p q r s : α ⊕ Fin n)
    (v : α → M) (xs : Fin n → M) : (commonWavefrontsFormula p q r s).Realize v xs ↔
      CommonWavefronts (Sum.elim v xs p) (Sum.elim v xs q) (Sum.elim v xs r)
        (Sum.elim v xs s) := by
  simp [commonWavefrontsFormula, commonWavefronts_iff, Sum.elim_map_apply,
    Fin.snoc_comp_castSucc]

/-- Causal isomorphisms preserve the comparison of parallel signals between wavefronts. -/
@[simp]
lemma map_commonWavefronts_iff (g : M ≃[Language.causal] N) {p q r s : M} :
    CommonWavefronts (g p) (g q) (g r) (g s) ↔ CommonWavefronts p q r s := by
  have h := StrongHomClass.realize_formula g (v := ![p, q, r, s])
    (commonWavefrontsFormula (.inl 0) (.inl 1) (.inl 2) (.inl 3))
  simpa [Formula.Realize] using h

/-!

## B. Equality of light displacements

-/

variable {d : ℕ} {p q r s : SpaceTime (d + 1)}

/-- Parallel signals crossing the same two wavefronts have equal four-displacements. -/
lemma CommonWavefronts.sub_eq_sub (h : CommonWavefronts p q r s) : s - r = q - p := by
  obtain ⟨hp, a, ha, hap, hn, hr, hs⟩ := commonWavefronts_iff.mp h
  rw [futureLightCone_eq] at ha
  rw [SpaceTime.mem_nullHyperplane_iff ha hap] at hn hr
  rw [mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero ha hap] at hs
  obtain ⟨c, hc⟩ := hp.exists_sub_eq_smul_sub
  have he : ⟪s - r, a - p⟫ₘ = ⟪q - p, a - p⟫ₘ := by
    rw [show s - r = (q - p) - (r - p) + (s - q) by abel, map_add₂, map_sub₂,
      hr, sub_zero, hs, add_zero]
  rw [hc, map_smul₂, smul_eq_mul, mul_eq_right₀ hn] at he
  rw [hc, he, one_smul]

/-- A wavefront through both emissions transverse to a light signal lets us compare
that signal with its translate. -/
lemma commonWavefronts_add_sub (hp : q ∈ futureLightConeBoundary p) (hq : q ≠ p)
    {u : SpaceTime (d + 1)} (hu : u ∈ futureLightConeBoundary 0)
    (hn : ⟪q - p, u⟫ₘ ≠ 0) (hr : ⟪r - p, u⟫ₘ = 0) :
    CommonWavefronts p q r (r + (q - p)) := by
  have ha := add_mem_futureLightConeBoundary hu p
  have hap : p + u ≠ p := by
    have hu0 : u ≠ 0 := by rintro rfl; simp at hn
    simpa using hu0
  rw [commonWavefronts_iff]
  refine ⟨parallelLightSignals_add_sub hp hq r, p + u, by rwa [futureLightCone_eq], hap, ?_⟩
  rw [SpaceTime.mem_nullHyperplane_iff ha hap, SpaceTime.mem_nullHyperplane_iff ha hap,
    mem_translatedNullHyperplane_iff_minkowskiProduct_sub_sub_eq_zero ha hap,
    add_sub_cancel_left, show r + (q - p) - q = r - p by abel]
  exact ⟨hn, hr, hr⟩

end FirstOrder.Language.causal
