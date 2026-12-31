/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.ModelTheory.Automorphism
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalStructure
public import PhyslibFrontier.Relativity.Causality.LightConeCoordinates
/-!

# Reparametrizing light cone coordinates

## i. Overview

In one spatial dimension we can reparametrize the two light cone coordinates independently.
Any increasing bijection of each coordinate preserves the causal order in both directions.
Thus even a nonlinear change of coordinates can preserve every formula of the causal language.

In particular we can stretch the positive half of each coordinate axis while leaving the
negative half fixed. This changes the midpoint of a time interval on the worldline of an
observer at rest. The consequence for formulas about three
events is developed in `PrincipleOfRelativity`.

## ii. Key results

- `SpaceTime.lightConeReparametrization` : independent increasing bijections of the two light
  cone coordinates give a causal automorphism in one spatial dimension.
- `SpaceTime.lightConeReparametrization_injective2` : the two coordinate maps are unique.
- `SpaceTime.exists_lightConeReparametrization_not_preserving_midpoint` : in one
  spatial dimension a causal automorphism can fail to preserve a timelike midpoint.

## iii. Table of contents

- A. Independent changes of light cone coordinates
- B. Timelike midpoints

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

/-!

## A. Independent changes of light cone coordinates

-/

/-- The causal automorphism obtained by reparametrizing each light cone coordinate by an
increasing bijection in one spatial dimension. This allows nonlinear symmetries of the causal
language to be compared with Lorentz transformations and dilations. -/
noncomputable def lightConeReparametrization (f g : ℝ ≃o ℝ) :
    SpaceTime 1 ≃[Language.causal] SpaceTime 1 :=
  equivOfCausalFuture (lightConeCoordinates.toEquiv.trans
    ((f.prodCongr g).toEquiv.trans lightConeCoordinates.symm.toEquiv)) fun p q => by
      simp only [mem_causalFuture_iff, causallyFollows_iff_lightConeCoordinates_le,
        Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply,
        OrderIso.coe_toEquiv, OrderIso.le_iff_le]

variable (f g : ℝ ≃o ℝ)

lemma lightConeReparametrization_apply (p : SpaceTime 1) :
    lightConeReparametrization f g p = lightConeCoordinates.symm
      (f (lightConeCoordinates p).1, g (lightConeCoordinates p).2) := rfl

@[simp]
lemma lightConeCoordinates_lightConeReparametrization (p : SpaceTime 1) :
    lightConeCoordinates (lightConeReparametrization f g p) =
      (f (lightConeCoordinates p).1, g (lightConeCoordinates p).2) := by
  rw [lightConeReparametrization_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma lightConeReparametrization_lightConeCoordinates_symm_apply (z : ℝ × ℝ) :
    lightConeReparametrization f g (lightConeCoordinates.symm z) =
      lightConeCoordinates.symm (f z.1, g z.2) := by
  rw [lightConeReparametrization_apply, LinearEquiv.apply_symm_apply]

/-- An independent reparametrization of light cone coordinates determines both coordinate maps. -/
lemma lightConeReparametrization_injective2 : Function.Injective2 lightConeReparametrization := by
  intro f f' g g' h
  have he (x : ℝ) : (f x, g x) = (f' x, g' x) := by
    simpa using congrArg (fun e : SpaceTime 1 ≃[Language.causal] SpaceTime 1 =>
      lightConeCoordinates (e (lightConeCoordinates.symm (x, x)))) h
  exact ⟨OrderIso.ext $ funext fun x => congrArg Prod.fst (he x),
    OrderIso.ext $ funext fun x => congrArg Prod.snd (he x)⟩

/-- Composing reparametrizations of light cone coordinates amounts to composing the
increasing bijections separately in each coordinate. -/
lemma lightConeReparametrization_mul_lightConeReparametrization (f' g' : ℝ ≃o ℝ) :
    lightConeReparametrization f g * lightConeReparametrization f' g' =
      lightConeReparametrization (f'.trans f) (g'.trans g) := by
  ext p : 1
  apply lightConeCoordinates.injective
  simp

/-- The inverse reparametrization uses the inverse bijection in each light cone coordinate. -/
lemma inv_lightConeReparametrization :
    (lightConeReparametrization f g)⁻¹ = lightConeReparametrization f.symm g.symm := by
  apply inv_eq_of_mul_eq_one_right
  rw [lightConeReparametrization_mul_lightConeReparametrization]
  ext p : 1
  apply lightConeCoordinates.injective
  simp

/-!

## B. Timelike midpoints

-/

/-- In one spatial dimension some causal automorphism fails to preserve the midpoint of
some timelike segment. -/
lemma exists_lightConeReparametrization_not_preserving_midpoint :
    ∃ (k : ℝ ≃o ℝ) (p q m : SpaceTime 1),
      let e := lightConeReparametrization k k
      q ∈ interiorFutureLightCone p ∧ p + q = m + m ∧ e p + e q ≠ e m + e m := by
  let h : ℝ → ℝ := fun x => max x (2 * x)
  have hm : StrictMono h := by
    intro x y hxy
    exact max_lt (lt_max_of_lt_left hxy) (lt_max_of_lt_right (by linarith))
  have hs : Function.Surjective h := by
    intro y
    rcases le_total y 0 with hy | hy
    · exact ⟨y, max_eq_left (by linarith)⟩
    · exact ⟨y / 2, (max_eq_right (by linarith)).trans (by ring)⟩
  let k := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono h hm) hs
  have hk (x : ℝ) : k x = max x (2 * x) := rfl
  let t := fun x : ℝ => lightConeCoordinates.symm (x, x)
  refine ⟨k, t (-1), t 1, t 0, ?_, ?_, ?_⟩
  · rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt]
    simp only [t, lightConeCoordinates_symm_apply,
      spatialPart_ofTemporalComponent_add_ofSpatialComponent,
      timeComponent_ofTemporalComponent_add_ofSpatialComponent]
    norm_num
  · apply lightConeCoordinates.injective
    simp [t]
  · intro he
    have he' := congrArg (fun v => (lightConeCoordinates v).1) he
    norm_num [map_add, t, hk, max_def] at he'

end SpaceTime
