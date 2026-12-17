/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalTheory
public import PhyslibFrontier.Relativity.Causality.CausallyRelated
/-!

# The causal structure of Minkowski spacetime

## i. Overview

In this module we interpret the causal language in Physlib's Minkowski spacetime, `SpaceTime d`.
The primitive statement "`q` is in the causal future of `p`" is interpreted as `causallyFollows`.

The light cone and the chronological future are defined in the causal language from the causal
order alone. We show that in Minkowski spacetime they are the usual ones. These are given by the
sign of the Minkowski product together with the direction of time.

We then show that Minkowski spacetime satisfies the axioms of `causalTheory`. So everything derived
from these axioms holds in Minkowski spacetime.

Both results need at least one dimension of space, so they are stated for `SpaceTime (d + 1)`.
Without space there are no light signals, and any two events are causally related.

Finally we connect the causal language to Physlib's `LorentzGroup`. Translations and orthochronous
Lorentz transformations preserve the truth of every causal statement. These symmetries express the
homogeneity of spacetime and the principle of relativity.

## ii. Key results

- `SpaceTime.causalStructure` : the causal language interpreted in Minkowski spacetime.
- `SpaceTime.futureLightCone_eq`, `SpaceTime.chronologicalFuture_eq` : the light cone and the
  chronological future of the causal language are the usual ones.
- `SpaceTime.model_causalTheory` : Minkowski spacetime satisfies the causal axioms.
- `SpaceTime.realize_add_right_iff`, `SpaceTime.realize_lorentzGroup_smul_iff` : translations and
  orthochronous Lorentz transformations preserve every causal statement.

## iii. Table of contents

- A. The interpretation of the causal language
- B. The light cone and the chronological future
- C. Minkowski spacetime satisfies the axioms
- D. Translations and Lorentz transformations

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 3, for homogeneity and
  the principle of relativity.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S3>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The interpretation of the causal language

-/

/-- The causal language interpreted in Minkowski spacetime: an event `q` is in the causal future
of an event `p` if the vector from `p` to `q` is timelike or lightlike, and does not point to the
past. -/
instance causalStructure : Language.causal.Structure (SpaceTime d) where
  RelMap | .causalFuture => fun x => causallyFollows (x 0) (x 1)

/-- The causal future in the causal language is Physlib's `causallyFollows`. -/
lemma mem_causalFuture_iff {p q : SpaceTime d} : q ∈ causalFuture p ↔ causallyFollows p q :=
  Iff.rfl

/-!

## B. The light cone and the chronological future

-/

/-- The light cone defined from the causal order alone is the usual future light cone of Minkowski
spacetime. -/
lemma futureLightCone_eq (p : SpaceTime (d + 1)) :
    futureLightCone p = futureLightConeBoundary p := by
  ext q
  simp only [mem_futureLightCone_iff, mem_causalFuture_iff, ← causallyRelated_iff,
    mem_futureLightConeBoundary_iff_forall_causallyFollows]

/-- The chronological future defined from the causal order alone is the interior of the usual
future light cone of Minkowski spacetime. -/
lemma chronologicalFuture_eq (p : SpaceTime (d + 1)) :
    chronologicalFuture p = interiorFutureLightCone p := by
  ext q
  rw [mem_interiorFutureLightCone_iff_causallyFollows_and_notMem, mem_chronologicalFuture_iff,
    mem_causalFuture_iff, futureLightCone_eq]

/-!

## C. Minkowski spacetime satisfies the axioms

-/

/-- Minkowski spacetime with at least one dimension of space satisfies the causal axioms. -/
instance model_causalTheory : SpaceTime (d + 1) ⊨ causalTheory := by
  rw [causalTheory.model_iff]
  simp only [mem_causalFuture_iff]
  refine ⟨causallyFollows_refl, fun _ _ => causallyFollows_antisymm,
    fun _ _ _ => causallyFollows_trans, fun p q hpq => ?_, fun p q hpq => ?_⟩
  · simp_rw [futureLightCone_eq]
    exact exists_mem_futureLightConeBoundary_of_causallyFollows hpq
  · rw [chronologicalFuture_eq, chronologicalFuture_eq] at hpq
    exact causallyFollows_of_interiorFutureLightCone_subset hpq

/-!

## D. Translations and Lorentz transformations

-/

/-- Homogeneity of spacetime: a causal statement about any events stays true, or stays false, when
all the events are translated by the same vector `a`. -/
lemma realize_add_right_iff {α : Type*} (φ : Language.causal.Formula α) (a : SpaceTime d)
    (v : α → SpaceTime d) : φ.Realize (fun i => v i + a) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (Equiv.addRight a) fun _ _ => by
    simp only [Equiv.coe_addRight, mem_causalFuture_iff, causallyFollows_add_right_iff]) φ

/-- The principle of relativity for the causal order: a causal statement about any events stays
true, or stays false, when an orthochronous Lorentz transformation acts on all the events. -/
lemma realize_lorentzGroup_smul_iff {α : Type*} (φ : Language.causal.Formula α)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (v : α → SpaceTime d) :
    φ.Realize (fun i => Λ • v i) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (MulAction.toPerm Λ) fun _ _ => by
    simp only [MulAction.toPerm_apply, mem_causalFuture_iff,
      causallyFollows_lorentzGroup_smul_iff hΛ]) φ

end SpaceTime
