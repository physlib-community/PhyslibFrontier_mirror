/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
public import PhyslibFrontier.Mathematics.ForMathlib.ModelTheory.Automorphism
import PhyslibFrontier.Relativity.LorentzGroup.Orthochronous.Orbit
/-!

# Dilations, Lorentz transformations and translations

## i. Overview

An automorphism of the causal order is a bijection of spacetime which preserves cause and effect in
both directions. In the causal language it is an isomorphism from Minkowski spacetime to itself. No
continuity or linearity is assumed.

In this module we write down the automorphisms which are known from physics. They combine an
orthochronous Lorentz transformation `Λ`, a dilation by a positive factor `c`, and a translation by
a vector `a`. An event `p` is mapped to `c • Λ • p + a`. The Lorentz transformation and the
translation together are a Poincaré transformation, which relates two inertial observers. The
dilation is a change of the units of length and time. Cause and effect cannot detect it.

The automorphisms of the causal order form a group under composition. Composing two of the
automorphisms above gives another one. Its dilation is the product of the two dilations, and its
Lorentz transformation is the product of the two Lorentz transformations. The inverse of each is
also of this form. So together they form a subgroup, the orthochronous Poincaré group with
dilations. It is `SpaceTime.dilationLorentzTranslationSubgroup`, in
`PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslationSubgroup`.

We then ask which pairs of events these automorphisms relate. Two pairs of events have the same
causal relation if signals can travel between them in the same directions, and if light signals
connect both pairs or neither. We show that some `dilationLorentzTranslation` then maps one pair to
the other. This holds in every dimension of space.

With at least two dimensions of space there are no other automorphisms. This is the theorem of
Alexandrov and Zeeman, which we prove at the end of this module. So cause and effect alone determine
the Lorentz transformations, up to translations and a change of units. The steps of the proof, for
an automorphism which fixes the origin, are in
`PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure`. With a single dimension of
space the theorem fails.

## ii. Key results

- `SpaceTime.dilationLorentzTranslation` : the automorphism of the causal order made from a
  dilation, an orthochronous Lorentz transformation and a translation.
- `SpaceTime.dilationLorentzTranslation_inj` : two automorphisms of the form
  `dilationLorentzTranslation` are equal if and only if their dilations, their Lorentz
  transformations and their translations are equal.
- `SpaceTime.dilationLorentzTranslation_mul_dilationLorentzTranslation` : the composition of two
  automorphisms of the form `dilationLorentzTranslation` is again of this form.
- `SpaceTime.inv_dilationLorentzTranslation` : the inverse of an automorphism of the form
  `dilationLorentzTranslation` is again of this form.
- `SpaceTime.exists_dilationLorentzTranslation_apply_eq_and_apply_eq` : if two pairs of events have
  the same causal relation, then a `dilationLorentzTranslation` maps one pair to the other.
- `SpaceTime.alexandrov_zeeman_theorem` : the theorem of Alexandrov and Zeeman. With at least two
  dimensions of space, every automorphism of the causal order is of the form
  `dilationLorentzTranslation`.

## iii. Table of contents

- A. The combined transformation
- B. Composition and inverses
- C. Pairs of events with the same causal relation
- D. The theorem of Alexandrov and Zeeman

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]
* E. C. Zeeman, Causality Implies the Lorentz Group, J. Math. Phys. 5 (1964), 490–493. The
  theorem is the subject of the whole paper. <https://doi.org/10.1063/1.1704140>. [ref: zeeman_1964]
* S. Foldes, Remarks on antichains in the causality order of space-time, section 4. It gives another
  proof of the theorem. It credits the first proof to Alexandrov and a later, independent proof to
  Zeeman. <https://ar5iv.labs.arxiv.org/html/1206.4376#S4>. [ref: foldes_2012]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The combined transformation

-/

/-- The automorphism of the causal order which applies the orthochronous Lorentz transformation `Λ`,
then rescales by the positive factor `c`, and then translates by the vector `a`.

These are the symmetries of cause and effect which are known from physics. Each is a Poincaré
transformation between two inertial observers, combined with a change of the units of length and
time. We need them
to state the theorem of Alexandrov and Zeeman, `alexandrov_zeeman_theorem`. It says that with at
least two dimensions of space every automorphism of the causal order has this form. The
combined transformation has no single standard name, so the name lists its three parts. -/
noncomputable def dilationLorentzTranslation {c : ℝ} (hc : 0 < c) {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d) :
    SpaceTime d ≃[Language.causal] SpaceTime d :=
  equivOfCausalFuture (((MulAction.toPerm Λ).trans
    (LinearEquiv.smulOfNeZero ℝ (SpaceTime d) c hc.ne').toEquiv).trans (Equiv.addRight a))
    fun p q => by
      simp [mem_causalFuture_iff, causallyFollows_add_right_iff, causallyFollows_smul_iff hc,
        causallyFollows_lorentzGroup_smul_iff hΛ]

variable {c c' : ℝ} {Λ Λ' : LorentzGroup d} {a a' : SpaceTime d}

/-- The action of the automorphism `dilationLorentzTranslation` on an event. -/
@[simp]
lemma dilationLorentzTranslation_apply (hc : 0 < c) (hΛ : LorentzGroup.IsOrthochronous Λ)
    (p : SpaceTime d) : dilationLorentzTranslation hc hΛ a p = c • Λ • p + a := rfl

/-- A Lorentz transformation followed by a positive dilation and a translation multiplies
squared spacetime intervals by the square of the dilation factor. -/
lemma minkowskiProduct_dilationLorentzTranslation_sub_self (hc : 0 < c)
    (hΛ : LorentzGroup.IsOrthochronous Λ) (p q : SpaceTime d) :
    ⟪dilationLorentzTranslation hc hΛ a p - dilationLorentzTranslation hc hΛ a q,
      dilationLorentzTranslation hc hΛ a p - dilationLorentzTranslation hc hΛ a q⟫ₘ =
      c ^ 2 * ⟪p - q, p - q⟫ₘ := by
  rw [dilationLorentzTranslation_apply, dilationLorentzTranslation_apply,
    add_sub_add_right_eq_sub, ← _root_.smul_sub, ← Lorentz.Vector.smul_sub,
    minkowskiProduct_smul_self, minkowskiProduct_invariant]

/-- A dilation, an orthochronous Lorentz transformation and a translation together determine the
automorphism `dilationLorentzTranslation`. Conversely, the automorphism determines each of them. -/
lemma dilationLorentzTranslation_inj (hc : 0 < c) (hc' : 0 < c')
    (hΛ : LorentzGroup.IsOrthochronous Λ) (hΛ' : LorentzGroup.IsOrthochronous Λ') :
    dilationLorentzTranslation hc hΛ a = dilationLorentzTranslation hc' hΛ' a' ↔
      c = c' ∧ Λ = Λ' ∧ a = a' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have happ (p : SpaceTime d) : c • Λ • p + a = c' • Λ' • p + a' := by
    simpa using DFunLike.congr_fun h p
  have ha : a = a' := by simpa [Lorentz.Vector.smul_zero] using happ 0
  subst ha
  have hlin (p : SpaceTime d) : c • Λ • p = c' • Λ' • p := add_right_cancel (happ p)
  have hcc : c = c' := by
    have h1 := congrArg (fun q => ⟪q, q⟫ₘ) (hlin (basis (Sum.inl 0)))
    simp only [minkowskiProduct_smul_self, minkowskiProduct_invariant] at h1
    exact (sq_eq_sq₀ hc.le hc'.le).mp (by simpa using h1)
  subst hcc
  exact ⟨rfl, LorentzGroup.eq_of_action_vector_eq fun p =>
    smul_right_injective _ hc.ne' (hlin p), rfl⟩

/-!

## B. Composition and inverses

-/

/-- The automorphism with dilation `1`, the identity Lorentz transformation and translation `0` is
the identity. -/
lemma dilationLorentzTranslation_one :
    dilationLorentzTranslation one_pos (LorentzGroup.id_isOrthochronous (d := d)) 0 = 1 :=
  FirstOrder.Language.Equiv.ext fun p => by simp

/-- Applying `dilationLorentzTranslation hc' hΛ' a'` and then `dilationLorentzTranslation hc hΛ a`
gives the automorphism with dilation `c * c'`, Lorentz transformation `Λ * Λ'` and translation
`c • Λ • a' + a`. -/
lemma dilationLorentzTranslation_mul_dilationLorentzTranslation (hc : 0 < c) (hc' : 0 < c')
    (hΛ : LorentzGroup.IsOrthochronous Λ) (hΛ' : LorentzGroup.IsOrthochronous Λ') :
    dilationLorentzTranslation hc hΛ a * dilationLorentzTranslation hc' hΛ' a' =
      dilationLorentzTranslation (mul_pos hc hc') (LorentzGroup.isOrthochronous_mul hΛ hΛ')
        (c • Λ • a' + a) :=
  FirstOrder.Language.Equiv.ext fun p => by
    simp [mul_smul, smul_add, add_assoc, smul_comm Λ c']

/-- The inverse of `dilationLorentzTranslation hc hΛ a` is the automorphism with dilation `c⁻¹`,
Lorentz transformation `Λ⁻¹` and translation `-(c⁻¹ • Λ⁻¹ • a)`. -/
lemma inv_dilationLorentzTranslation (hc : 0 < c) (hΛ : LorentzGroup.IsOrthochronous Λ) :
    (dilationLorentzTranslation hc hΛ a)⁻¹ =
      dilationLorentzTranslation (inv_pos.mpr hc) (LorentzGroup.isOrthochronous_inv_iff.mpr hΛ)
        (-(c⁻¹ • Λ⁻¹ • a)) := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, dilationLorentzTranslation_mul_dilationLorentzTranslation,
    add_neg_cancel, ← dilationLorentzTranslation_one]
  simp [inv_mul_cancel₀ hc.ne']

/-!

## C. Pairs of events with the same causal relation

-/

/-- If an orthochronous Lorentz transformation and a dilation map the vector from `p` to `q` to the
vector from `p'` to `q'`, then together with a translation they map `p` to `p'` and `q` to `q'`. -/
lemma dilationLorentzTranslation_apply_eq_and_apply_eq_of_smul_smul_sub_eq
    {p q p' q' : SpaceTime d} (hc : 0 < c) (hΛ : LorentzGroup.IsOrthochronous Λ)
    (h : c • Λ • (q - p) = q' - p') :
    dilationLorentzTranslation hc hΛ (p' - c • Λ • p) p = p' ∧
      dilationLorentzTranslation hc hΛ (p' - c • Λ • p) q = q' := by
  rw [Lorentz.Vector.smul_sub, _root_.smul_sub, sub_eq_sub_iff_add_eq_add] at h
  refine ⟨add_sub_cancel _ _, ?_⟩
  rw [dilationLorentzTranslation_apply, add_sub, h, add_sub_cancel_right]

/-- Suppose that a signal can travel from an event `p` to a different event `q`, and from `p'` to a
different event `q'`. If both signals must travel at the speed of light, or neither, then a
`dilationLorentzTranslation` maps `p` to `p'` and `q` to `q'`. -/
lemma exists_dilationLorentzTranslation_apply_eq_and_apply_eq_of_causallyFollows
    {p q p' q' : SpaceTime d} (hpq : causallyFollows p q) (hne : p ≠ q)
    (hpq' : causallyFollows p' q') (hne' : p' ≠ q')
    (hlight : ⟪q - p, q - p⟫ₘ = 0 ↔ ⟪q' - p', q' - p'⟫ₘ = 0) :
    ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ)
      (a : SpaceTime d), dilationLorentzTranslation hc hΛ a p = p' ∧
        dilationLorentzTranslation hc hΛ a q = q' := by
  have hfuture {x y : SpaceTime d} (h : causallyFollows x y) (hxy : x ≠ y) :
      0 ≤ ⟪y - x, y - x⟫ₘ ∧ 0 < (y - x).timeComponent := by
    obtain ⟨h1, h2⟩ := causallyFollows_zero_iff.mp (causallyFollows_zero_sub h)
    exact ⟨h1, h2.lt_of_ne' fun h0 => hxy (sub_eq_zero.mp
      (eq_zero_of_minkowskiProduct_self_nonneg_of_timeComponent_eq_zero h1 h0)).symm⟩
  obtain ⟨h1, h2⟩ := hfuture hpq hne
  obtain ⟨h1', h2'⟩ := hfuture hpq' hne'
  obtain ⟨c, hc, Λ, hΛ, h⟩ :=
    LorentzGroup.exists_pos_isOrthochronous_smul_smul_eq_of_timeComponent_pos h1 h1' hlight h2 h2'
  exact ⟨c, hc, Λ, hΛ, _,
    dilationLorentzTranslation_apply_eq_and_apply_eq_of_smul_smul_sub_eq hc hΛ h⟩

/-- Two pairs of events have the same causal relation if signals can travel between them in the same
directions, and if light signals connect both pairs or neither. Then a `dilationLorentzTranslation`
maps the first pair to the second. This holds in every dimension of space. -/
lemma exists_dilationLorentzTranslation_apply_eq_and_apply_eq {p q p' q' : SpaceTime d}
    (hpq : causallyFollows p q ↔ causallyFollows p' q')
    (hqp : causallyFollows q p ↔ causallyFollows q' p')
    (hlight : ⟪q - p, q - p⟫ₘ = 0 ↔ ⟪q' - p', q' - p'⟫ₘ = 0) :
    ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ)
      (a : SpaceTime d), dilationLorentzTranslation hc hΛ a p = p' ∧
        dilationLorentzTranslation hc hΛ a q = q' := by
  have heq {x y : SpaceTime d} : x = y ↔ causallyFollows x y ∧ causallyFollows y x :=
    ⟨by rintro rfl; exact ⟨causallyFollows_refl x, causallyFollows_refl x⟩,
      fun h => causallyFollows_antisymm h.1 h.2⟩
  have hne : p = q ↔ p' = q' := by rw [heq, heq, hpq, hqp]
  by_cases h0 : p = q
  · obtain rfl := h0
    obtain rfl := hne.mp rfl
    exact ⟨1, one_pos, 1, LorentzGroup.id_isOrthochronous, _,
      dilationLorentzTranslation_apply_eq_and_apply_eq_of_smul_smul_sub_eq _ _ (by simp)⟩
  by_cases h1 : causallyFollows p q
  · exact exists_dilationLorentzTranslation_apply_eq_and_apply_eq_of_causallyFollows h1 h0
      (hpq.mp h1) (hne.not.mp h0) hlight
  by_cases h2 : causallyFollows q p
  · obtain ⟨c, hc, Λ, hΛ, a, hq, hp⟩ :=
      exists_dilationLorentzTranslation_apply_eq_and_apply_eq_of_causallyFollows h2 (Ne.symm h0)
        (hqp.mp h2) (Ne.symm (hne.not.mp h0)) (by
          rwa [minkowskiProduct_sub_sub_self_comm p, minkowskiProduct_sub_sub_self_comm p'])
    exact ⟨c, hc, Λ, hΛ, a, hp, hq⟩
  obtain ⟨c, hc, Λ, hΛ, h⟩ :=
    LorentzGroup.exists_pos_isOrthochronous_smul_smul_eq_of_minkowskiProduct_self_neg
      (minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated.mpr
        (causallyRelated_iff.not.mpr (not_or.mpr ⟨h1, h2⟩)))
      (minkowskiProduct_sub_sub_self_neg_iff_not_causallyRelated.mpr
        (causallyRelated_iff.not.mpr (not_or.mpr ⟨hpq.not.mp h1, hqp.not.mp h2⟩)))
  exact ⟨c, hc, Λ, hΛ, _,
    dilationLorentzTranslation_apply_eq_and_apply_eq_of_smul_smul_sub_eq hc hΛ h⟩

/-!

## D. The theorem of Alexandrov and Zeeman

-/

/-- The theorem of Alexandrov and Zeeman. With at least two dimensions of space, every automorphism
of the causal order of Minkowski spacetime is an orthochronous Lorentz transformation, followed by a
dilation by a positive factor and a translation. Neither continuity nor linearity is assumed. This
is Theorem 4 in section 5.2 of Giulini. It was first proved by Alexandrov and then, independently,
by Zeeman in "Causality Implies the Lorentz Group" (1964).

The translation is the image of the origin. Undoing it gives an automorphism which fixes the
origin, and this is a Lorentz transformation followed by a dilation, by
`exists_pos_isOrthochronous_forall_map_eq_smul_smul`. -/
lemma alexandrov_zeeman_theorem
    (g : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2)) :
    ∃ (c : ℝ) (hc : 0 < c) (Λ : LorentzGroup (d + 2)) (hΛ : LorentzGroup.IsOrthochronous Λ)
      (a : SpaceTime (d + 2)), g = dilationLorentzTranslation hc hΛ a := by
  let g₀ := equivOfCausalFuture (g.toEquiv.trans (Equiv.subRight (g 0))) fun p q => by
    simp only [Equiv.trans_apply, Equiv.subRight_apply, mem_causalFuture_iff, sub_eq_add_neg,
      causallyFollows_add_right_iff]
    exact map_mem_causalFuture_iff g
  obtain ⟨c, hc, Λ, hΛ, hg⟩ := exists_pos_isOrthochronous_forall_map_eq_smul_smul (g := g₀)
    (sub_self (g 0))
  refine ⟨c, hc, Λ, hΛ, g 0, FirstOrder.Language.Equiv.ext fun p => ?_⟩
  rw [dilationLorentzTranslation_apply, ← hg]
  exact (sub_add_cancel (g p) (g 0)).symm

end SpaceTime
