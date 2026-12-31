/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Order.Hom.Prod
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.LightConeReparametrization
/-!

# Causal automorphisms in one spatial dimension

## i. Overview

In one dimension of space the two directions of light propagation can be interchanged by
spatial reflection. In light cone coordinates this reflection simply swaps the coordinates.
It conjugates an independent reparametrization of the two coordinates to the reparametrization
with the two increasing bijections interchanged.

Unlike in higher dimensions, causal automorphisms need not be affine. We classify them all
by allowing arbitrary increasing bijections on the two light cone coordinates and an optional
spatial reflection. The choice of whether to reflect and the two bijections are unique.

This gives a criterion for two configurations of events to be related by a causal automorphism.
The same choice of reflection and reparametrizations must work for all the events at once.
Such configurations satisfy the same formulas of the causal language.

## ii. Key results

- `SpaceTime.lightConeSwap` : spatial reflection as a causal automorphism in one spatial dimension.
- `SpaceTime.lightConeSwap_mul_lightConeReparametrization` : spatial reflection interchanges
  the roles of the two reparametrizations in one spatial dimension.
- `SpaceTime.exists_eq_lightConeReparametrization_or_eq_mul_lightConeSwap` : every causal
  automorphism in one spatial dimension reparametrizes the two light cone coordinates
  independently after an optional spatial reflection.
- `SpaceTime.lightConeReparametrization_ne_mul_lightConeSwap` : no independent
  reparametrization of light cone coordinates includes a spatial reflection.
- `SpaceTime.exists_map_eq_iff_lightConeCoordinates` : two configurations in one spatial
  dimension are related by a causal automorphism exactly when their light cone coordinates
  agree up to independent increasing bijections and an optional swap.
- `SpaceTime.realize_iff_of_lightConeCoordinates` : in one spatial dimension independent
  increasing bijections and a swap of light cone coordinates preserve all causal formulas.

## iii. Table of contents

- A. Spatial reflection
- B. Classification and uniqueness
- C. Configurations of events

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2, for the
  contrast with higher dimensions. <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>.
  [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

/-!

## A. Spatial reflection

-/

/-- Spatial reflection in one spatial dimension, used to exchange the two light directions
in the classification of causal automorphisms. -/
noncomputable def lightConeSwap : SpaceTime 1 ≃[Language.causal] SpaceTime 1 :=
  equivOfCausalFuture (lightConeCoordinates.toEquiv.trans
    ((Equiv.prodComm ℝ ℝ).trans lightConeCoordinates.symm.toEquiv)) fun p q => by
      simp only [mem_causalFuture_iff, causallyFollows_iff_lightConeCoordinates_le,
        Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply,
        Equiv.prodComm_apply, Prod.le_def, Prod.fst_swap, Prod.snd_swap, and_comm]

lemma lightConeSwap_apply (p : SpaceTime 1) :
    lightConeSwap p = lightConeCoordinates.symm (lightConeCoordinates p).swap := rfl

@[simp]
lemma lightConeCoordinates_lightConeSwap (p : SpaceTime 1) :
    lightConeCoordinates (lightConeSwap p) = (lightConeCoordinates p).swap := by
  rw [lightConeSwap_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma lightConeSwap_mul_self : lightConeSwap * lightConeSwap = 1 := by
  ext p : 1
  apply lightConeCoordinates.injective
  simp

/-- In one spatial dimension moving spatial reflection past a reparametrization exchanges
the increasing bijections of the two light cone coordinates. -/
lemma lightConeSwap_mul_lightConeReparametrization (f g : ℝ ≃o ℝ) :
    lightConeSwap * lightConeReparametrization f g =
      lightConeReparametrization g f * lightConeSwap := by
  ext p : 1
  apply lightConeCoordinates.injective
  simp

/-!

## B. Classification and uniqueness

-/

/-- Every causal automorphism in one dimension of space acts by independent increasing
bijections of light cone coordinates after an optional spatial reflection. -/
lemma exists_eq_lightConeReparametrization_or_eq_mul_lightConeSwap
    (e : SpaceTime 1 ≃[Language.causal] SpaceTime 1) :
    ∃ f g, e = lightConeReparametrization f g ∨
      e = lightConeReparametrization f g * lightConeSwap := by
  let l := lightConeCoordinates
  let k : ℝ × ℝ ≃o ℝ × ℝ := {
    toEquiv := l.symm.toEquiv.trans (e.toEquiv.trans l.toEquiv)
    map_rel_iff' := by
      intro p q
      have h := map_mem_causalFuture_iff e (p := l.symm p) (q := l.symm q)
      simp only [mem_causalFuture_iff, causallyFollows_iff_lightConeCoordinates_le,
        l, LinearEquiv.apply_symm_apply] at h
      exact h }
  have hk (p : SpaceTime 1) : lightConeCoordinates (e p) = k (lightConeCoordinates p) := by
    suffices l (e p) = l (e (l.symm (l p))) from this
    rw [LinearEquiv.symm_apply_apply]
  rcases k.exists_eq_prodCongr_or_eq_prodComm_trans with ⟨f, g, h⟩ | ⟨f, g, h⟩
  · refine ⟨f, g, Or.inl ?_⟩
    ext p : 1
    apply lightConeCoordinates.injective
    rw [hk, h, lightConeCoordinates_lightConeReparametrization]
    rfl
  · refine ⟨f, g, Or.inr ?_⟩
    ext p : 1
    apply lightConeCoordinates.injective
    rw [hk, h, Language.Equiv.mul_apply, lightConeCoordinates_lightConeReparametrization,
      lightConeCoordinates_lightConeSwap]
    rfl

/-- A spatial reflection followed by independent increasing changes of light cone coordinates
cannot act by independent increasing changes alone. -/
lemma lightConeReparametrization_ne_mul_lightConeSwap (f g f' g' : ℝ ≃o ℝ) :
    lightConeReparametrization f g ≠ lightConeReparametrization f' g' * lightConeSwap := by
  intro h
  have he (x : ℝ) : f x = f' 0 := by
    simpa using congrArg (fun e : SpaceTime 1 ≃[Language.causal] SpaceTime 1 =>
      (lightConeCoordinates (e (lightConeCoordinates.symm (x, 0)))).1) h
  exact zero_ne_one (f.injective ((he 0).trans (he 1).symm))

/-!

## C. Configurations of events

-/

variable {ι : Type*} {p q : ι → SpaceTime 1}

/-- In one spatial dimension a causal automorphism relates two configurations exactly when
independent increasing bijections relate their light cone coordinates up to a swap. -/
lemma exists_map_eq_iff_lightConeCoordinates :
    (∃ e : SpaceTime 1 ≃[Language.causal] SpaceTime 1, ∀ i, e (p i) = q i) ↔
    ∃ f g : ℝ ≃o ℝ,
      (∀ i, lightConeCoordinates (q i) = (f.prodCongr g) (lightConeCoordinates (p i))) ∨
      (∀ i, lightConeCoordinates (q i) = (f.prodCongr g) (lightConeCoordinates (p i)).swap) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, g, rfl | rfl⟩ := exists_eq_lightConeReparametrization_or_eq_mul_lightConeSwap e
    · refine ⟨f, g, Or.inl fun i => ?_⟩
      rw [← he, lightConeCoordinates_lightConeReparametrization]
      rfl
    · refine ⟨f, g, Or.inr fun i => ?_⟩
      rw [← he, Language.Equiv.mul_apply, lightConeCoordinates_lightConeReparametrization,
        lightConeCoordinates_lightConeSwap]
      rfl
  · rintro ⟨f, g, h | h⟩
    · refine ⟨lightConeReparametrization f g, fun i => lightConeCoordinates.injective ?_⟩
      rw [h, lightConeCoordinates_lightConeReparametrization]
      rfl
    · refine ⟨lightConeReparametrization f g * lightConeSwap, fun i =>
        lightConeCoordinates.injective ?_⟩
      rw [h, Language.Equiv.mul_apply, lightConeCoordinates_lightConeReparametrization,
        lightConeCoordinates_lightConeSwap]
      rfl

/-- In one spatial dimension a common reparametrization of light cone coordinates with an
optional swap preserves every causal formula about a configuration of events. -/
lemma realize_iff_of_lightConeCoordinates (φ : Language.causal.Formula ι) (f g : ℝ ≃o ℝ)
    (h : (∀ i, lightConeCoordinates (q i) = (f.prodCongr g) (lightConeCoordinates (p i))) ∨
      (∀ i, lightConeCoordinates (q i) = (f.prodCongr g) (lightConeCoordinates (p i)).swap)) :
    φ.Realize p ↔ φ.Realize q := by
  obtain ⟨e, he⟩ := (exists_map_eq_iff_lightConeCoordinates (p := p) (q := q)).mpr ⟨f, g, h⟩
  rw [← StrongHomClass.realize_formula e φ, show e ∘ p = q from funext he]

end SpaceTime
