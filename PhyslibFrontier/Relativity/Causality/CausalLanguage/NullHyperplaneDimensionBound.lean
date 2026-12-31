/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
/-!

# Measuring spacetime dimension with light signals

## i. Overview

How many light rays through a single event are needed for their null hyperplanes to intersect
only at that event? The question makes sense in the causal language because both the light cone
and the null hyperplane of a light ray are defined by causal order alone.

In Minkowski spacetime with at least one spatial dimension the minimum is the dimension of
spacetime, counting time as well as space. Each null hyperplane imposes one linear constraint.
Conversely, we can choose a basis of future-directed lightlike vectors as the ray directions.
This gives a family of causal sentences testing upper bounds on dimension.

## ii. Key results

- `nullHyperplaneDimensionBound` : a causal sentence asking for a given number of light rays
  whose null hyperplanes intersect only at the common emission event.
- `spaceTime_realize_nullHyperplaneDimensionBound_iff` : in positive spatial dimension the
  sentence holds exactly when the number of rays is at least the spacetime dimension.

## iii. Table of contents

- A. A sentence about intersecting null hyperplanes
- B. Null hyperplanes in Minkowski spacetime
- C. Measuring the spacetime dimension

## iv. References

-/

@[expose] public section

namespace FirstOrder.Language.causal

open FirstOrder Lorentz.Vector SpaceTime

/-!

## A. A sentence about intersecting null hyperplanes

-/

/-- A causal test for an upper bound on spacetime dimension. A flash emits `n` light signals
whose null hyperplanes have no common event other than the emission event. Repeated directions
are allowed. -/
noncomputable def nullHyperplaneDimensionBound (n : ℕ) : Language.causal.Sentence :=
  let p : Empty ⊕ Fin (n + 1) := .inr (Fin.last n)
  let q (i : Fin n) : Empty ⊕ Fin (n + 1) := .inr i.castSucc
  let x : Empty ⊕ Fin (n + 2) := .inr (Fin.last (n + 1))
  let lift (j : Empty ⊕ Fin (n + 1)) := j.map id Fin.castSucc
  BoundedFormula.exs ((BoundedFormula.iInf fun i => futureLightConeFormula p (q i) ⊓
    ∼((Term.var (q i)).bdEqual (Term.var p))) ⊓
    ∀' ((BoundedFormula.iInf fun i => nullHyperplaneFormula (lift p) (lift (q i)) x) ⟹
      (Term.var x).bdEqual (Term.var (lift p))))

variable {M : Type*} [Language.causal.Structure M] {n m d : ℕ}

/-- The dimension test asks for light signals from one event whose null hyperplanes have
no other common event. -/
lemma realize_nullHyperplaneDimensionBound_iff :
    M ⊨ nullHyperplaneDimensionBound n ↔ ∃ (p : M) (q : Fin n → M),
      (∀ i, q i ∈ futureLightCone p ∧ q i ≠ p) ∧
      ∀ x, (∀ i, x ∈ nullHyperplane p (q i)) → x = p := by
  simp only [nullHyperplaneDimensionBound, Sentence.Realize, BoundedFormula.realize_exs,
    BoundedFormula.realize_inf, BoundedFormula.realize_iInf, realize_futureLightConeFormula,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_nullHyperplaneFormula,
    Sum.map_inr, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, ne_eq]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v (Fin.last n), fun i => v i.castSucc, hv⟩
  · rintro ⟨p, q, hq⟩
    exact ⟨Fin.snoc q p, by simpa using hq⟩

/-- If a positive number of light signals suffices to isolate their emission event by
intersecting their null hyperplanes, so does any larger number. -/
lemma realize_nullHyperplaneDimensionBound_of_le (h : M ⊨ nullHyperplaneDimensionBound n)
    (hn : 0 < n) (hle : n ≤ m) : M ⊨ nullHyperplaneDimensionBound m := by
  obtain ⟨p, q, hq, hx⟩ := realize_nullHyperplaneDimensionBound_iff.mp h
  let f (i : Fin m) : Fin n := if hi : i.val < n then ⟨i.val, hi⟩ else ⟨0, hn⟩
  refine realize_nullHyperplaneDimensionBound_iff.mpr
    ⟨p, q ∘ f, fun i => hq _, fun x h => hx x fun i => ?_⟩
  simpa [f] using h (Fin.castLE hle i)

/-!

## B. Null hyperplanes in Minkowski spacetime

-/

/-- In Minkowski spacetime with positive spatial dimension light signals can isolate
their emission event by intersecting their null hyperplanes exactly when the same number of
future-directed lightlike vectors can have no nonzero common orthogonal vector. -/
lemma spaceTime_realize_nullHyperplaneDimensionBound_iff_exists_mem_futureLightConeBoundary :
    SpaceTime (d + 1) ⊨ nullHyperplaneDimensionBound n ↔
      ∃ w : Fin n → SpaceTime (d + 1),
        (∀ i, w i ∈ futureLightConeBoundary 0 ∧ w i ≠ 0) ∧
        ∀ x, (∀ i, ⟪x, w i⟫ₘ = 0) → x = 0 := by
  rw [realize_nullHyperplaneDimensionBound_iff]
  simp only [futureLightCone_eq]
  constructor
  · rintro ⟨p, q, hq, hx⟩
    refine ⟨fun i => q i - p, fun i => ⟨?_, sub_ne_zero.mpr (hq i).2⟩, fun x h => ?_⟩
    · rw [mem_futureLightConeBoundary_zero_iff, ← mem_futureLightConeBoundary_iff]
      exact (hq i).1
    · have he := hx (x + p) fun i => (SpaceTime.mem_nullHyperplane_iff (hq i).1
        (hq i).2).mpr (by rw [add_sub_cancel_right]; exact h i)
      exact add_right_cancel (he.trans (zero_add p).symm)
  · rintro ⟨w, hw, hx⟩
    refine ⟨0, w, hw, fun x h => hx x fun i => ?_⟩
    simpa using (SpaceTime.mem_nullHyperplane_iff (hw i).1 (hw i).2).mp (h i)

/-!

## C. Measuring the spacetime dimension

-/

/-- In positive spatial dimension at least as many null hyperplanes as spacetime dimensions
are needed to isolate one event in Minkowski spacetime. -/
lemma le_of_spaceTime_realize_nullHyperplaneDimensionBound
    (h : SpaceTime (d + 1) ⊨ nullHyperplaneDimensionBound n) : d + 2 ≤ n := by
  obtain ⟨w, _, hw⟩ :=
    spaceTime_realize_nullHyperplaneDimensionBound_iff_exists_mem_futureLightConeBoundary.mp h
  let f : SpaceTime (d + 1) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (minkowskiProduct (w i)).toLinearMap
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hw x fun i => by rw [minkowskiProduct_symm]; exact congrFun hx i
  have hr := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi, Module.finrank_eq_card_basis basis, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hr
  omega

/-- In positive spatial dimension one null hyperplane per spacetime dimension suffices
to isolate one event in Minkowski spacetime. -/
lemma spaceTime_realize_nullHyperplaneDimensionBound (d : ℕ) :
    SpaceTime (d + 1) ⊨ nullHyperplaneDimensionBound (d + 2) := by
  obtain ⟨b, hb⟩ := exists_basis_mem_futureLightConeBoundary d
  refine spaceTime_realize_nullHyperplaneDimensionBound_iff_exists_mem_futureLightConeBoundary.mpr
    ⟨b, fun i => ⟨hb i, b.ne_zero i⟩, fun x hx => ?_⟩
  have h : (minkowskiProduct x).toLinearMap = 0 := b.ext fun i => hx i
  exact (minkowskiProduct_eq_zero_forall_iff x).mp fun y => DFunLike.congr_fun h y

/-- In Minkowski spacetime with positive spatial dimension light signals can isolate
their emission event by intersecting their null hyperplanes exactly when their number is at
least the spacetime dimension. -/
lemma spaceTime_realize_nullHyperplaneDimensionBound_iff :
    SpaceTime (d + 1) ⊨ nullHyperplaneDimensionBound n ↔ d + 2 ≤ n :=
  ⟨le_of_spaceTime_realize_nullHyperplaneDimensionBound,
    realize_nullHyperplaneDimensionBound_of_le (spaceTime_realize_nullHyperplaneDimensionBound d)
      (by omega)⟩

end FirstOrder.Language.causal
