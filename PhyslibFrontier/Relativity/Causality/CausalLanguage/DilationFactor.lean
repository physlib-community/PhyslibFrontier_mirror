/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Physlib.Relativity.Special.ProperTime
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.OrthochronousPoincareSubgroup
/-!

# The dilation factor of a symmetry of the causal order

## i. Overview

The causal order of Minkowski spacetime fixes no unit of time. In the orthochronous Poincaré
group with dilations, each symmetry rescales all inertial clocks by the same positive factor.
The factor multiplies under composition. It can be measured with any one clock that records a
positive elapsed time. Ratios of elapsed times are independent of the factor.

The transformations that preserve the reading of one such clock form the orthochronous Poincaré
group. The quotient by this group is the multiplicative group of positive real numbers.

## ii. Key results

- `SpaceTime.dilationFactor` : the homomorphism from the orthochronous Poincaré group with
  dilations to the positive real numbers.
- `SpaceTime.properTimeBetween_map_eq_dilationFactor_mul` : an orthochronous Poincaré transformation
  combined with a dilation rescales all inertial proper times by the dilation factor.
- `SpaceTime.ker_dilationFactor` : the kernel of the dilation factor is the orthochronous
  Poincaré group inside the group with dilations.
- `SpaceTime.quotient_ker_dilationFactor_mulEquiv` : the quotient by the kernel is isomorphic
  to the multiplicative group of positive real numbers.

## iii. Table of contents

- A. The dilation factor
- B. Inertial clocks
- C. The kernel and quotient

## iv. References

- No references.

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The dilation factor

-/

/-- The common scale factor for lengths and times in the orthochronous Poincaré group with
dilations. It separates changes of units from transformations between inertial frames. -/
noncomputable def dilationFactor (d : ℕ) :
    dilationLorentzTranslationSubgroup d →* {r : ℝ // 0 < r} := by
  let scale (g : dilationLorentzTranslationSubgroup d) : {r : ℝ // 0 < r} :=
    ⟨(mem_dilationLorentzTranslationSubgroup_iff.mp g.property).choose,
      (mem_dilationLorentzTranslationSubgroup_iff.mp g.property).choose_spec.choose⟩
  have spec (g : dilationLorentzTranslationSubgroup d) :
      ∃ (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d),
        g.val = dilationLorentzTranslation (scale g).property hΛ a :=
    (mem_dilationLorentzTranslationSubgroup_iff.mp g.property).choose_spec.choose_spec
  refine MonoidHom.mk' scale fun g h => Subtype.ext ?_
  obtain ⟨_, hΛ, _, hg⟩ := spec g
  obtain ⟨_, hΛ', _, hh⟩ := spec h
  obtain ⟨_, hΛ'', _, hgh⟩ := spec (g * h)
  rw [Subgroup.coe_mul, hg, hh, dilationLorentzTranslation_mul_dilationLorentzTranslation] at hgh
  exact ((dilationLorentzTranslation_inj _ _ _ _).mp hgh.symm).1

lemma exists_eq_dilationLorentzTranslation_dilationFactor
    (g : dilationLorentzTranslationSubgroup d) :
    ∃ (Λ : LorentzGroup d) (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d),
      g.val = dilationLorentzTranslation (dilationFactor d g).property hΛ a :=
  (mem_dilationLorentzTranslationSubgroup_iff.mp g.property).choose_spec.choose_spec

@[simp]
lemma dilationFactor_dilationLorentzTranslation {r : ℝ} (hr : 0 < r)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (a : SpaceTime d) :
    dilationFactor d ⟨dilationLorentzTranslation hr hΛ a,
      dilationLorentzTranslation_mem_dilationLorentzTranslationSubgroup hr hΛ a⟩ = ⟨r, hr⟩ := by
  obtain ⟨_, _, _, h⟩ := exists_eq_dilationLorentzTranslation_dilationFactor
    ⟨_, dilationLorentzTranslation_mem_dilationLorentzTranslationSubgroup hr hΛ a⟩
  exact Subtype.ext ((dilationLorentzTranslation_inj _ hr _ hΛ).mp h.symm).1

/-- Every positive change of scale occurs in the orthochronous Poincaré group with dilations. -/
lemma dilationFactor_surjective (d : ℕ) : Function.Surjective (dilationFactor d) := by
  rintro ⟨r, hr⟩
  exact ⟨_, dilationFactor_dilationLorentzTranslation hr LorentzGroup.id_isOrthochronous 0⟩

/-!

## B. Inertial clocks

-/

variable (g : dilationLorentzTranslationSubgroup d)

/-- An orthochronous Poincaré transformation combined with a dilation multiplies squared
spacetime intervals by the square of the dilation factor. -/
lemma minkowskiProduct_map_sub_self_eq_dilationFactor_sq_mul (p q : SpaceTime d) :
    ⟪g.val p - g.val q, g.val p - g.val q⟫ₘ = (dilationFactor d g : ℝ) ^ 2 * ⟪p - q, p - q⟫ₘ := by
  obtain ⟨_, _, _, hg⟩ := exists_eq_dilationLorentzTranslation_dilationFactor g
  rw [hg, minkowskiProduct_dilationLorentzTranslation_sub_self]

/-- An orthochronous Poincaré transformation combined with a dilation multiplies the proper
time along every inertial segment by the dilation factor. -/
lemma properTimeBetween_map_eq_dilationFactor_mul (c : SpeedOfLight) (p q : SpaceTime d) :
    properTimeBetween c (g.val p) (g.val q) =
      (dilationFactor d g : ℝ) * properTimeBetween c p q := by
  rw [properTimeBetween_eq_sqrt, properTimeBetween_eq_sqrt,
    minkowskiProduct_map_sub_self_eq_dilationFactor_sq_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (dilationFactor d g).property.le, mul_div_assoc]

/-- For an orthochronous Poincaré transformation combined with a dilation, the dilation factor
is the ratio of the transformed inertial proper time to the original positive proper time. -/
lemma dilationFactor_eq_properTimeBetween_map_div {c : SpeedOfLight} {p q : SpaceTime d}
    (ht : 0 < properTimeBetween c p q) :
    (dilationFactor d g : ℝ) =
      properTimeBetween c (g.val p) (g.val q) / properTimeBetween c p q := by
  rw [properTimeBetween_map_eq_dilationFactor_mul, mul_div_cancel_right₀ _ ht.ne']

/-!

## C. The kernel and quotient

-/

/-- A transformation in the orthochronous Poincaré group with dilations preserves spacetime
intervals exactly when its dilation factor is one. -/
lemma mem_orthochronousPoincareSubgroup_iff_dilationFactor_eq_one :
    g.val ∈ orthochronousPoincareSubgroup d ↔ dilationFactor d g = 1 := by
  obtain ⟨_, _, _, hg⟩ := exists_eq_dilationLorentzTranslation_dilationFactor g
  rw [hg, dilationLorentzTranslation_mem_orthochronousPoincareSubgroup_iff, Subtype.ext_iff]
  rfl

/-- The kernel of the dilation factor is the orthochronous Poincaré group inside the group
with dilations. -/
lemma ker_dilationFactor (d : ℕ) :
    (dilationFactor d).ker =
      (orthochronousPoincareSubgroup d).subgroupOf (dilationLorentzTranslationSubgroup d) := by
  ext g
  exact (mem_orthochronousPoincareSubgroup_iff_dilationFactor_eq_one g).symm

/-- The orthochronous Poincaré group with dilations modulo the kernel of the dilation factor
is isomorphic to the multiplicative group of positive real numbers. -/
lemma quotient_ker_dilationFactor_mulEquiv (d : ℕ) :
    Nonempty ((dilationLorentzTranslationSubgroup d ⧸ (dilationFactor d).ker) ≃*
      {r : ℝ // 0 < r}) :=
  ⟨QuotientGroup.quotientKerEquivOfSurjective (dilationFactor d) (dilationFactor_surjective d)⟩

end SpaceTime
