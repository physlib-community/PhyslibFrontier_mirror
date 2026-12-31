/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.HasCompatibleResiduals
/-!

# Lorentz orbits of scattering momenta with non-null residuals

## i. Overview

At fixed masses the Mandelstam variables `s` and `t` determine the mutual Minkowski
products of all four momenta. To relate two configurations by a Lorentz transformation
we align the momenta in label order. Conservation fixes the last one.

We require the first three steps of orthogonalization to give non-null vectors.
This excludes, for example, forward elastic scattering with the third momentum equal
to the negative of the first. The group here includes reflections. Classification
under its identity component is a separate question.

## ii. Key results

- `TwoToTwoKinematics.HasNonNullResiduals.mem_orbit_iff` classifies full complex Lorentz
  orbits on this part of the mass shell.

## iii. Table of contents

- A. Orthogonalizing the external momenta
- B. Successive alignment

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct

noncomputable section

/-!

## A. Orthogonalizing the external momenta

-/

/-- The first three momenta have nonzero Minkowski square after subtracting their
projections onto the span of the preceding momenta in label order. -/
def HasNonNullResiduals (Z : TwoToTwoKinematics ComplexVector) : Prop :=
  ∀ i : Fin 4, i < 3 → ∃ a : Fin 4 → ℂ,
    let r := Z.momentum i - ∑ j ∈ Finset.Iio i, a j • Z.momentum j
    minkowskiProduct r r ≠ 0 ∧ ∀ j < i, minkowskiProduct r (Z.momentum j) = 0

variable {Z W : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}

/-- A complex Lorentz transformation preserves non-nullness at each step of
orthogonalizing the first three momenta. -/
lemma HasNonNullResiduals.smul (h : Z.HasNonNullResiduals) (L : complexLorentzGroup) :
    (L • Z).HasNonNullResiduals := by
  intro i hi
  obtain ⟨a, ha⟩ := h i hi
  refine ⟨a, ?_⟩
  simpa only [momentum_complexLorentzGroup_smul, ← map_smul, ← map_sum, ← map_sub,
    minkowskiProduct_complexLorentzGroup_apply] using ha

/-!

## B. Successive alignment

-/

lemma HasNonNullResiduals.hasCompatibleResiduals (h : Z.HasNonNullResiduals)
    (W : TwoToTwoKinematics ComplexVector) : Z.HasCompatibleResiduals W := by
  intro i hi
  obtain ⟨a, ha⟩ := h i hi
  exact ⟨a, Or.inr ha⟩

/-- Equal momentum Gram matrices suffice for full complex Lorentz equivalence when the
first three momenta of the target have non-null orthogonal residuals. -/
lemma HasNonNullResiduals.mem_orbit_of_minkowskiProduct_eq (h : Z.HasNonNullResiduals)
    (hg : ∀ i j, minkowskiProduct (Z.momentum i) (Z.momentum j) =
      minkowskiProduct (W.momentum i) (W.momentum j)) :
    Z ∈ MulAction.orbit complexLorentzGroup W := by
  exact (h.hasCompatibleResiduals W).mem_orbit_of_minkowskiProduct_eq hg

/-- On the mass shell, the Mandelstam variables `s` and `t` classify full complex Lorentz
orbits when the first three momenta have non-null orthogonal residuals. -/
lemma HasNonNullResiduals.mem_orbit_iff (h : Z.HasNonNullResiduals)
    (hZ : Z.IsOnShell c m) (hW : W.IsOnShell c m) :
    Z ∈ MulAction.orbit complexLorentzGroup W ↔
      Z.mandelstam 0 1 = W.mandelstam 0 1 ∧ Z.mandelstam 0 2 = W.mandelstam 0 2 := by
  exact (h.hasCompatibleResiduals W).mem_orbit_iff hZ hW

end

end TwoToTwoKinematics
