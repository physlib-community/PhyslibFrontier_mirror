/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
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
- `SpaceTime.alexandrov_zeeman_theorem` : the theorem of Alexandrov and Zeeman. With at least two
  dimensions of space, every automorphism of the causal order is of the form
  `dilationLorentzTranslation`.

## iii. Table of contents

- A. The combined transformation
- B. The theorem of Alexandrov and Zeeman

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

## B. The theorem of Alexandrov and Zeeman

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
