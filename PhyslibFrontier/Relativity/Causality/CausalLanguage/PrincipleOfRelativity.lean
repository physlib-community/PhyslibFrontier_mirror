/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Special.ProperTime
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslation
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.LightConeReparametrization
/-!

# The principle of relativity in the causal language

## i. Overview

By the principle of relativity, the laws of physics do not single out an event, a state of inertial
motion or a direction of space. In the causal language this becomes a precise statement about
formulas. In this module we find everything that a causal formula can say about one or two events
of Minkowski spacetime.

A formula about one event is true for every event or for none. So no event is special.

A formula about two events `p` and `q` can only depend on their causal relation. This consists of
the directions in which signals can travel between them, and of whether a light signal connects
them. The reason is that an orthochronous Lorentz transformation, a dilation and a translation map
`p` and `q` to any other pair of events with the same causal relation. With at least one dimension
of space the converse also holds. Two pairs of events satisfy the same formulas only if such a
transformation maps one pair to the other.

Two familiar notions can therefore not be expressed by cause and effect alone. The first is the
proper time between two events, because cause and effect do not fix a unit of time. The second is
absolute simultaneity, because all pairs of spacelike separated events satisfy the same formulas.

For triples there is a further obstruction in one spatial dimension. Even the midpoint of a
segment of an inertial worldline cannot be identified by a causal formula.

## ii. Key results

- `SpaceTime.realize_const_iff` : a causal formula about one event is true for every event or for
  none.
- `SpaceTime.realize_pair_iff_of_causallyFollows_iff` : a causal formula about two events depends
  only on their causal relation.
- `SpaceTime.forall_realize_pair_iff_iff_exists_dilationLorentzTranslation` : with at least one
  dimension of space, two pairs of events satisfy the same causal formulas if and only if a
  `dilationLorentzTranslation` maps one pair to the other.
- `SpaceTime.not_exists_formula_realize_iff_properTimeBetween_eq` : no causal formula expresses that
  a given positive proper time passes between two events.
- `SpaceTime.not_exists_formula_realize_iff_time_eq` : with at least one dimension of space, no
  causal formula expresses that two events are simultaneous.
- `SpaceTime.not_exists_formula_realize_iff_add_eq_add_of_mem_interiorFutureLightCone` :
  the causal language cannot define timelike midpoints in one spatial dimension.

## iii. Table of contents

- A. Formulas about one event
- B. Formulas about two events
- C. Proper time cannot be expressed
- D. Absolute simultaneity cannot be expressed
- E. Timelike midpoints in one spatial dimension

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 3, for the principle of
  relativity.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S3>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.3. Proposition 12
  there says that no admissible simultaneity structure is invariant under the inhomogeneous proper
  orthochronous Lorentz group.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS3>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. Formulas about one event

-/

/-- A causal formula about a single event is true for every event or for none. So cause and effect
do not single out an event of Minkowski spacetime. -/
lemma realize_const_iff {α : Type*} (φ : Language.causal.Formula α) (p q : SpaceTime d) :
    φ.Realize (fun _ => p) ↔ φ.Realize (fun _ => q) := by
  simpa using (realize_add_right_iff φ (q - p) fun _ => p).symm

/-!

## B. Formulas about two events

-/

/-- A causal formula about two events depends only on their causal relation. If signals can travel
between two pairs of events in the same directions, and light signals connect both pairs or neither,
then the formula is true for both pairs or for neither. -/
lemma realize_pair_iff_of_causallyFollows_iff (φ : Language.causal.Formula (Fin 2))
    {p q p' q' : SpaceTime d}
    (hpq : causallyFollows p q ↔ causallyFollows p' q')
    (hqp : causallyFollows q p ↔ causallyFollows q' p')
    (hlight : ⟪q - p, q - p⟫ₘ = 0 ↔ ⟪q' - p', q' - p'⟫ₘ = 0) :
    φ.Realize ![p, q] ↔ φ.Realize ![p', q'] := by
  obtain ⟨c, hc, Λ, hΛ, a, rfl, rfl⟩ :=
    exists_dilationLorentzTranslation_apply_eq_and_apply_eq hpq hqp hlight
  exact (realize_map_pair_iff _ φ p q).symm

/-- A causal formula which is true for one pair of events, with the second in the chronological
future of the first, is true for all such pairs. -/
lemma realize_pair_iff_of_mem_interiorFutureLightCone (φ : Language.causal.Formula (Fin 2))
    {p q p' q' : SpaceTime d} (h : q ∈ interiorFutureLightCone p)
    (h' : q' ∈ interiorFutureLightCone p') : φ.Realize ![p, q] ↔ φ.Realize ![p', q'] := by
  have hrel {x y : SpaceTime d} (hxy : y ∈ interiorFutureLightCone x) :
      causallyFollows x y ∧ ¬ causallyFollows y x ∧ ⟪y - x, y - x⟫ₘ ≠ 0 := by
    have h0 := (mem_interiorFutureLightCone_iff.mp hxy).1.ne'
    refine ⟨causallyFollows_iff.mpr (Or.inl hxy), fun hyx => h0 ?_, h0⟩
    rw [causallyFollows_antisymm (causallyFollows_iff.mpr (Or.inl hxy)) hyx, sub_self, map_zero]
  obtain ⟨h1, h2, h3⟩ := hrel h
  obtain ⟨h1', h2', h3'⟩ := hrel h'
  exact realize_pair_iff_of_causallyFollows_iff φ (iff_of_true h1 h1') (iff_of_false h2 h2')
    (iff_of_false h3 h3')

/-- A causal formula which is true for one pair of events which are not causally related is true for
all such pairs. The vector between such events is spacelike. -/
lemma realize_pair_iff_of_not_causallyRelated (φ : Language.causal.Formula (Fin 2))
    {p q p' q' : SpaceTime d} (h : ¬ causallyRelated p q) (h' : ¬ causallyRelated p' q') :
    φ.Realize ![p, q] ↔ φ.Realize ![p', q'] := by
  have h0 := minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated.mpr h
  have h0' := minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated.mpr h'
  rw [causallyRelated_iff, not_or] at h h'
  exact realize_pair_iff_of_causallyFollows_iff φ (iff_of_false h.1 h'.1) (iff_of_false h.2 h'.2)
    (iff_of_false h0.ne h0'.ne)

/-- Two pairs of events satisfy the same causal formulas if and only if an orthochronous Lorentz
transformation, followed by a dilation and a translation, maps one pair to the other. This needs at
least one dimension of space. -/
lemma forall_realize_pair_iff_iff_exists_dilationLorentzTranslation
    {p q p' q' : SpaceTime (d + 1)} :
    (∀ φ : Language.causal.Formula (Fin 2), φ.Realize ![p, q] ↔ φ.Realize ![p', q']) ↔
      ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup (d + 1)) (hΛ : LorentzGroup.IsOrthochronous Λ)
        (a : SpaceTime (d + 1)), dilationLorentzTranslation hc hΛ a p = p' ∧
          dilationLorentzTranslation hc hΛ a q = q' := by
  refine ⟨fun h => ?_, ?_⟩
  · have hcausal (i j : Fin 2) := h (causalFutureFormula (Sum.inl i) (Sum.inl j))
    have hlight (i j : Fin 2) := h (futureLightConeFormula (Sum.inl i) (Sum.inl j))
    simp only [Formula.Realize, realize_causalFutureFormula, realize_futureLightConeFormula,
      Sum.elim_inl, mem_causalFuture_iff, futureLightCone_eq] at hcausal hlight
    refine exists_dilationLorentzTranslation_apply_eq_and_apply_eq (hcausal 0 1) (hcausal 1 0) ?_
    rw [← mem_futureLightConeBoundary_or_mem_iff, ← mem_futureLightConeBoundary_or_mem_iff]
    exact or_congr (hlight 0 1) (hlight 1 0)
  · rintro ⟨c, hc, Λ, hΛ, a, rfl, rfl⟩ φ
    exact (realize_map_pair_iff _ φ p q).symm

/-!

## C. Proper time cannot be expressed

-/

/-- No causal formula about two events says that the proper time between them is a given positive
number `τ`. So cause and effect do not fix a unit of time. -/
lemma not_exists_formula_realize_iff_properTimeBetween_eq (c : SpeedOfLight) {τ : ℝ}
    (hτ : 0 < τ) : ¬ ∃ φ : Language.causal.Formula (Fin 2), ∀ p q : SpaceTime d,
      φ.Realize ![p, q] ↔ properTimeBetween c p q = τ := by
  rintro ⟨φ, hφ⟩
  have hclock {t : ℝ} (ht : 0 < t) :
      (c * t) • basis (Sum.inl 0) ∈ interiorFutureLightCone (0 : SpaceTime d) ∧
        properTimeBetween c (0 : SpaceTime d) ((c * t) • basis (Sum.inl 0)) = t := by
    have hct := mul_pos c.val_pos ht
    refine ⟨by simpa using add_smul_basis_mem_interiorFutureLightCone (0 : SpaceTime d) hct, ?_⟩
    rw [properTimeBetween_eq_sqrt, sub_zero, minkowskiProduct_smul_self,
      minkowskiProduct_basis_inl_self, mul_one, Real.sqrt_sq hct.le,
      mul_div_cancel_left₀ _ c.val_ne_zero]
  obtain ⟨h1, h1'⟩ := hclock hτ
  obtain ⟨h2, h2'⟩ := hclock (mul_pos two_pos hτ)
  have h := (hφ _ _).mp ((realize_pair_iff_of_mem_interiorFutureLightCone φ h1 h2).mp
    ((hφ _ _).mpr h1'))
  linarith

/-!

## D. Absolute simultaneity cannot be expressed

-/

/-- No causal formula about two events says that they happen at the same time. So cause and effect
do not determine an absolute simultaneity. This needs at least one dimension of space. -/
lemma not_exists_formula_realize_iff_time_eq (c : SpeedOfLight) :
    ¬ ∃ φ : Language.causal.Formula (Fin 2), ∀ p q : SpaceTime (d + 1),
      φ.Realize ![p, q] ↔ time c p = time c q := by
  rintro ⟨φ, hφ⟩
  have hspacelike {t : ℝ} (ht : t ^ 2 < 1) : ¬ causallyRelated (0 : SpaceTime (d + 1))
      (t • basis (Sum.inl 0) + basis (Sum.inr 0)) := by
    rw [← minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated, sub_zero,
      minkowskiProduct_self_eq_sq_sub]
    simpa [timeComponent_add, timeComponent_smul, spatialPart_add, spatialPart_smul,
      spatialPart_basis_inl, spatialPart_basis_inr] using ht
  have h := (hφ _ _).mp ((realize_pair_iff_of_not_causallyRelated φ
    (hspacelike (t := 0) (by norm_num)) (hspacelike (t := 1 / 2) (by norm_num))).mp
      ((hφ _ _).mpr (by ext; simp [basis_apply])))
  simpa [basis_apply] using congrArg Time.val h

/-!

## E. Timelike midpoints in one spatial dimension

-/

/-- In one spatial dimension no causal formula recognizes the midpoint of every timelike
segment. -/
lemma not_exists_formula_realize_iff_add_eq_add_of_mem_interiorFutureLightCone :
    ¬ ∃ φ : Language.causal.Formula (Fin 3), ∀ p q m : SpaceTime 1,
      q ∈ interiorFutureLightCone p → (φ.Realize ![p, q, m] ↔ p + q = m + m) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨k, p, q, m, hq, hm, hne⟩ := exists_lightConeReparametrization_not_preserving_midpoint
  let e := lightConeReparametrization k k
  have hv : e ∘ ![p, q, m] = ![e p, e q, e m] := by
    funext i
    fin_cases i <;> rfl
  apply hne
  apply (hφ _ _ _ ((map_mem_interiorFutureLightCone_iff e).mpr hq)).mp
  rw [← hv]
  exact (StrongHomClass.realize_formula e φ).mpr ((hφ _ _ _ hq).mpr hm)

end SpaceTime
