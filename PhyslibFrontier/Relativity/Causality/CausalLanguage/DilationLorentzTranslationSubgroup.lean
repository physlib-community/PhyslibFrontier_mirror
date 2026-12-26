/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslation
/-!

# The orthochronous Poincaré group with dilations

## i. Overview

The automorphisms of the causal order of Minkowski spacetime are the bijections which preserve
cause and effect in both directions. They form a group under composition, and each of them is a
symmetry of every statement of the causal language.

Physics knows some of these symmetries. An orthochronous Lorentz transformation, followed by a
dilation by a positive factor and a translation, preserves cause and effect. Each is a Poincaré
transformation between two inertial observers, combined with a change of the units of length and
time. In this module we collect them into a subgroup of the group of all automorphisms, the
orthochronous Poincaré group with dilations.

With at least two dimensions of space this subgroup is the whole group. This is the theorem of
Alexandrov and Zeeman, stated for groups. So the symmetry group of cause and effect is the
orthochronous Poincaré group with dilations. With a single dimension of space the theorem fails,
and there are other automorphisms (Giulini, section 5.2). These are not formalized here.

## ii. Key results

- `SpaceTime.dilationLorentzTranslationSubgroup` : the orthochronous Poincaré group with dilations,
  as a subgroup of the automorphisms of the causal order.
- `SpaceTime.mem_dilationLorentzTranslationSubgroup_iff` : an automorphism of the causal order lies
  in the orthochronous Poincaré group with dilations if and only if it is an orthochronous Lorentz
  transformation, followed by a dilation and a translation.
- `SpaceTime.dilationLorentzTranslationSubgroup_eq_top` : with at least two dimensions of space,
  every automorphism of the causal order lies in the orthochronous Poincaré group with dilations.

## iii. Table of contents

- A. The subgroup
- B. The symmetry group of cause and effect

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]
* E. C. Zeeman, Causality Implies the Lorentz Group, J. Math. Phys. 5 (1964), 490–493. The
  abstract states the theorem for the group of all automorphisms of the causal order.
  <https://doi.org/10.1063/1.1704140>. [ref: zeeman_1964]

-/

@[expose] public section

open FirstOrder Language Language.causal

namespace SpaceTime

/-!

## A. The subgroup

-/

/-- The orthochronous Poincaré group with dilations, as a subgroup of the automorphisms of the
causal order. Its elements are the orthochronous Lorentz transformations, each followed by a
dilation by a positive factor and a translation.

We need it to compare the symmetries of cause and effect known from physics with all of them. -/
def dilationLorentzTranslationSubgroup (d : ℕ) :
    Subgroup (SpaceTime d ≃[Language.causal] SpaceTime d) where
  carrier := {g | ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup d)
    (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d), g = dilationLorentzTranslation hc hΛ a}
  mul_mem' := by
    rintro _ _ ⟨c, hc, Λ, hΛ, a, rfl⟩ ⟨c', hc', Λ', hΛ', a', rfl⟩
    exact ⟨_, _, _, _, _, dilationLorentzTranslation_mul_dilationLorentzTranslation hc hc' hΛ hΛ'⟩
  one_mem' := ⟨1, one_pos, 1, LorentzGroup.id_isOrthochronous, 0,
    dilationLorentzTranslation_one.symm⟩
  inv_mem' := by
    rintro _ ⟨c, hc, Λ, hΛ, a, rfl⟩
    exact ⟨_, _, _, _, _, inv_dilationLorentzTranslation hc hΛ⟩

variable {d : ℕ}

/-- An automorphism of the causal order lies in the orthochronous Poincaré group with dilations if
and only if it is an orthochronous Lorentz transformation, followed by a dilation by a positive
factor and a translation. -/
lemma mem_dilationLorentzTranslationSubgroup_iff
    {g : SpaceTime d ≃[Language.causal] SpaceTime d} :
    g ∈ dilationLorentzTranslationSubgroup d ↔
      ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ)
        (a : SpaceTime d), g = dilationLorentzTranslation hc hΛ a := Iff.rfl

/-- Every orthochronous Lorentz transformation, followed by a dilation by a positive factor and a
translation, lies in the orthochronous Poincaré group with dilations. -/
lemma dilationLorentzTranslation_mem_dilationLorentzTranslationSubgroup {c : ℝ} (hc : 0 < c)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d) :
    dilationLorentzTranslation hc hΛ a ∈ dilationLorentzTranslationSubgroup d :=
  mem_dilationLorentzTranslationSubgroup_iff.mpr ⟨c, hc, Λ, hΛ, a, rfl⟩

/-!

## B. The symmetry group of cause and effect

-/

/-- With at least two dimensions of space, the orthochronous Poincaré group with dilations is the
group of all automorphisms of the causal order. This is the theorem of Alexandrov and Zeeman,
`alexandrov_zeeman_theorem`, stated for groups. -/
lemma dilationLorentzTranslationSubgroup_eq_top :
    dilationLorentzTranslationSubgroup (d + 2) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.mpr fun g =>
    mem_dilationLorentzTranslationSubgroup_iff.mpr (alexandrov_zeeman_theorem g)

end SpaceTime
