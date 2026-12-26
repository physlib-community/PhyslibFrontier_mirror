/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslationSubgroup
/-!

# The orthochronous Poincaré group

## i. Overview

The automorphisms of the causal order are the symmetries of cause and effect. They include changes
of the units of length and time, which no statement of the causal language can detect. A clock can
detect them. Clocks and rulers measure the Minkowski interval between two events.

In this module we define the orthochronous Poincaré group as the group of automorphisms of the
causal order which preserve the Minkowski interval between any two events. We then derive its usual
form. Its elements are exactly the orthochronous Lorentz transformations, each followed by a
translation. This holds in every dimension of space. It does not need the theorem of Alexandrov and
Zeeman, and no linearity or continuity is assumed.

So the orthochronous Poincaré group is the part of the orthochronous Poincaré group with dilations
in which the dilation factor is one.

## ii. Key results

- `SpaceTime.orthochronousPoincareSubgroup` : the orthochronous Poincaré group, the automorphisms of
  the causal order which preserve the Minkowski interval.
- `SpaceTime.dilationLorentzTranslation_mem_orthochronousPoincareSubgroup_iff` : an orthochronous
  Lorentz transformation, followed by a dilation and a translation, preserves the Minkowski interval
  if and only if the dilation factor is one.
- `SpaceTime.mem_orthochronousPoincareSubgroup_iff_exists_eq_dilationLorentzTranslation` : an
  automorphism of the causal order preserves the Minkowski interval if and only if it is an
  orthochronous Lorentz transformation followed by a translation.
- `SpaceTime.orthochronousPoincareSubgroup_le_dilationLorentzTranslationSubgroup` : the
  orthochronous Poincaré group lies in the orthochronous Poincaré group with dilations.

## iii. Table of contents

- A. The subgroup
- B. The form of its elements

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.1, for the Minkowski
  interval and the Poincaré group.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS1>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The subgroup

-/

/-- The orthochronous Poincaré group, as a subgroup of the automorphisms of the causal order. Its
elements preserve the Minkowski interval between any two events, as well as cause and effect. -/
def orthochronousPoincareSubgroup (d : ℕ) :
    Subgroup (SpaceTime d ≃[Language.causal] SpaceTime d) where
  carrier := {g | ∀ p q : SpaceTime d, ⟪g p - g q, g p - g q⟫ₘ = ⟪p - q, p - q⟫ₘ}
  mul_mem' {g h} hg hh p q := by
    rw [FirstOrder.Language.Equiv.mul_apply, FirstOrder.Language.Equiv.mul_apply, hg, hh]
  one_mem' p q := by simp
  inv_mem' {g} hg p q := by
    rw [← hg (g⁻¹ p) (g⁻¹ q), FirstOrder.Language.Equiv.apply_inv_self,
      FirstOrder.Language.Equiv.apply_inv_self]

/-- An automorphism of the causal order lies in the orthochronous Poincaré group if and only if it
preserves the Minkowski interval between any two events. -/
lemma mem_orthochronousPoincareSubgroup_iff {g : SpaceTime d ≃[Language.causal] SpaceTime d} :
    g ∈ orthochronousPoincareSubgroup d ↔
      ∀ p q : SpaceTime d, ⟪g p - g q, g p - g q⟫ₘ = ⟪p - q, p - q⟫ₘ := Iff.rfl

/-!

## B. The form of its elements

-/

/-- An orthochronous Lorentz transformation, followed by a dilation by a positive factor and a
translation, preserves the Minkowski interval between any two events if and only if the factor is
one. -/
lemma dilationLorentzTranslation_mem_orthochronousPoincareSubgroup_iff {c : ℝ} (hc : 0 < c)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d) :
    dilationLorentzTranslation hc hΛ a ∈ orthochronousPoincareSubgroup d ↔ c = 1 := by
  have h (p q : SpaceTime d) :
      ⟪dilationLorentzTranslation hc hΛ a p - dilationLorentzTranslation hc hΛ a q,
        dilationLorentzTranslation hc hΛ a p - dilationLorentzTranslation hc hΛ a q⟫ₘ =
        c ^ 2 * ⟪p - q, p - q⟫ₘ := by
    rw [dilationLorentzTranslation_apply, dilationLorentzTranslation_apply,
      add_sub_add_right_eq_sub, ← _root_.smul_sub, ← Lorentz.Vector.smul_sub,
      minkowskiProduct_smul_self, minkowskiProduct_invariant]
  simp only [mem_orthochronousPoincareSubgroup_iff, h]
  refine ⟨fun hmem => ?_, fun hc1 p q => by rw [hc1, one_pow, one_mul]⟩
  have h1 := hmem (basis (Sum.inl 0)) 0
  rw [sub_zero, minkowskiProduct_basis_inl_self, mul_one] at h1
  exact (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).mp h1

/-- An automorphism of the causal order preserves the Minkowski interval between any two events if
and only if it is an orthochronous Lorentz transformation followed by a translation. This holds in
every dimension of space. -/
lemma mem_orthochronousPoincareSubgroup_iff_exists_eq_dilationLorentzTranslation
    {g : SpaceTime d ≃[Language.causal] SpaceTime d} :
    g ∈ orthochronousPoincareSubgroup d ↔
      ∃ (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d),
        g = dilationLorentzTranslation one_pos hΛ a := by
  refine ⟨fun hg => ?_, ?_⟩
  · obtain ⟨Λ, hΛ⟩ :=
      exists_forall_eq_smul_add_of_surjective_of_minkowskiProduct_sub_sub_self_eq
        g.toEquiv.surjective (mem_orthochronousPoincareSubgroup_iff.mp hg)
    have h (p : SpaceTime d) : g p = (1 : ℝ) • Λ • p + g 0 := by
      rw [one_smul]
      exact hΛ p
    have hΛo := isOrthochronous_of_forall_map_eq_smul_smul_add one_pos h
    exact ⟨Λ, hΛo, g 0, FirstOrder.Language.Equiv.ext fun p =>
      (h p).trans (dilationLorentzTranslation_apply one_pos hΛo p).symm⟩
  · rintro ⟨Λ, hΛ, a, rfl⟩
    exact (dilationLorentzTranslation_mem_orthochronousPoincareSubgroup_iff one_pos hΛ a).mpr rfl

/-- The orthochronous Poincaré group lies in the orthochronous Poincaré group with dilations. -/
lemma orthochronousPoincareSubgroup_le_dilationLorentzTranslationSubgroup :
    orthochronousPoincareSubgroup d ≤ dilationLorentzTranslationSubgroup d := fun g hg => by
  obtain ⟨Λ, hΛ, a, rfl⟩ :=
    mem_orthochronousPoincareSubgroup_iff_exists_eq_dilationLorentzTranslation.mp hg
  exact dilationLorentzTranslation_mem_dilationLorentzTranslationSubgroup one_pos hΛ a

end SpaceTime
