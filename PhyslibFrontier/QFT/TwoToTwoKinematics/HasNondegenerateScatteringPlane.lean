/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.MandelstamPair
public import PhyslibFrontier.QFT.TwoToTwoKinematics.TransverseMomentum
/-!

# Nondegenerate scattering planes

## i. Overview

A scattering process has a nondegenerate scattering plane when the Mandelstam variable `s`,
the square of the incoming relative momentum and the square of the transverse momentum are
all nonzero. Physically the outgoing pair then leaves at a nonzero angle to the incoming pair
in the centre-of-mass description. The momenta are complex, so the squares are tested and not
the vectors themselves.

## ii. Key results

- `TwoToTwoKinematics.HasNondegenerateScatteringPlane` : the condition.
- `TwoToTwoKinematics.HasNondegenerateScatteringPlane.hasNonNullResiduals` : if particle `0`
  has a nonzero mass square, the first three momenta have non-null orthogonal residuals.
- `TwoToTwoKinematics.HasNonNullResiduals.hasNondegenerateScatteringPlane` : the converse for
  nonzero `s`.
- `TwoToTwoKinematics.hasNondegenerateScatteringPlane_iff_mandelstam` : the condition in the
  Mandelstam variables.
- `TwoToTwoKinematics.isOpen_setOf_hasNondegenerateScatteringPlane` : the condition is open.

## iii. Table of contents

- A. The condition
- B. Lorentz invariance and non-null residuals
- C. The criterion in the Mandelstam variables
- D. Openness

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I, paragraph Conventions, the
  Mandelstam variables and mass-shell conditions with all momenta incoming.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector Filter Topology

noncomputable section

/-!

## A. The condition

-/

/-- The total momentum, the incoming relative momentum and the transverse momentum of a
two-particle scattering process all have nonzero Minkowski square. -/
structure HasNondegenerateScatteringPlane (Z : TwoToTwoKinematics ComplexVector) : Prop where
  /-- The Mandelstam variable `s` is nonzero. -/
  mandelstam_ne_zero : Z.mandelstam 0 1 ≠ 0
  /-- The incoming relative momentum is not null. -/
  minkowskiProduct_self_incomingRelativeMomentum_ne_zero :
    minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0
  /-- The transverse momentum is not null. -/
  minkowskiProduct_self_transverseMomentum_ne_zero :
    minkowskiProduct Z.transverseMomentum Z.transverseMomentum ≠ 0

variable {Z : TwoToTwoKinematics ComplexVector}

/-!

## B. Lorentz invariance and non-null residuals

-/

/-- A complex Lorentz transformation preserves the nondegeneracy of the scattering plane. -/
lemma HasNondegenerateScatteringPlane.smul (h : Z.HasNondegenerateScatteringPlane)
    (L : complexLorentzGroup) : (L • Z).HasNondegenerateScatteringPlane where
  mandelstam_ne_zero := by
    rw [mandelstam_complexLorentzGroup_smul]
    exact h.mandelstam_ne_zero
  minkowskiProduct_self_incomingRelativeMomentum_ne_zero := by
    rw [incomingRelativeMomentum_complexLorentzGroup_smul,
      minkowskiProduct_complexLorentzGroup_apply]
    exact h.minkowskiProduct_self_incomingRelativeMomentum_ne_zero
  minkowskiProduct_self_transverseMomentum_ne_zero := by
    rw [transverseMomentum_complexLorentzGroup_smul, minkowskiProduct_complexLorentzGroup_apply]
    exact h.minkowskiProduct_self_transverseMomentum_ne_zero

/-- A nondegenerate scattering plane with a non-null momentum of particle `0` gives non-null
orthogonal residuals for the first three momenta. -/
lemma HasNondegenerateScatteringPlane.hasNonNullResiduals
    (h : Z.HasNondegenerateScatteringPlane) (h0 : Z.momentumSquare 0 ≠ 0) :
    Z.HasNonNullResiduals := by
  have hs := h.mandelstam_ne_zero
  have hr := h.minkowskiProduct_self_incomingRelativeMomentum_ne_zero
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine ⟨0, ?_⟩
    simpa [← momentumSquare_eq_complexVector_minkowskiProduct] using h0
  · refine ⟨fun _ => minkowskiProduct (Z.momentum 1) (Z.momentum 0) / Z.momentumSquare 0, ?_⟩
    have h1 : Finset.Iio (1 : Fin 4) = {0} := by decide
    simp only [h1, Finset.sum_singleton]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [minkowskiProduct_self_momentum_one_sub_smul_momentum_zero hs h0]
      exact div_ne_zero (mul_ne_zero hs hr) h0
    · obtain rfl : j = 0 := by omega
      exact minkowskiProduct_sub_smul_eq_zero (div_mul_cancel₀ _ h0).symm
  · have hres :=
      Z.momentum_two_sub_smul_momentum_zero_add_smul_momentum_one_eq_neg_transverseMomentum
    extract_lets α γ μ at hres
    refine ⟨![-(γ + μ * (1 - α)), -(γ - μ * α), 0, 0], ?_⟩
    have h2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
    simp only [h2, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide), Matrix.cons_val, hres]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [ComplexVector.minkowskiProduct_neg_neg]
      exact h.minkowskiProduct_self_transverseMomentum_ne_zero
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [LinearMap.map_neg₂, minkowskiProduct_transverseMomentum_momentum_zero hs hr, neg_zero]
      · rw [LinearMap.map_neg₂, minkowskiProduct_transverseMomentum_momentum_one hs hr, neg_zero]

/-- Non-null orthogonal residuals of the first three momenta and a nonzero Mandelstam variable
`s` give a nondegenerate scattering plane. -/
lemma HasNonNullResiduals.hasNondegenerateScatteringPlane (h : Z.HasNonNullResiduals)
    (hs : Z.mandelstam 0 1 ≠ 0) : Z.HasNondegenerateScatteringPlane := by
  have h0 : Z.momentumSquare 0 ≠ 0 := by
    obtain ⟨a, ha, -⟩ := h 0 (by decide)
    have h0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
    simpa only [h0, Finset.sum_empty, sub_zero,
      ← momentumSquare_eq_complexVector_minkowskiProduct] using ha
  have hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0 := by
    obtain ⟨a, ha, ho⟩ := h 1 (by decide)
    have h1 : Finset.Iio (1 : Fin 4) = {0} := by decide
    simp only [h1, Finset.sum_singleton] at ha ho
    have ha0 : a 0 = minkowskiProduct (Z.momentum 1) (Z.momentum 0) / Z.momentumSquare 0 := by
      have := ho 0 (by decide)
      rw [LinearMap.map_sub₂, LinearMap.map_smul₂, sub_eq_zero, smul_eq_mul,
        ← momentumSquare_eq_complexVector_minkowskiProduct] at this
      rw [this, mul_div_cancel_right₀ _ h0]
    rw [ha0, minkowskiProduct_self_momentum_one_sub_smul_momentum_zero hs h0] at ha
    exact right_ne_zero_of_mul (div_ne_zero_iff.mp ha).1
  refine ⟨hs, hr, ?_⟩
  obtain ⟨a, ha, ho⟩ := h 2 (by decide)
  have h2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  simp only [h2, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)] at ha ho
  rwa [minkowskiProduct_self_momentum_two_sub_eq_minkowskiProduct_self_transverseMomentum
    hs hr (ho 0 (by decide)) (ho 1 (by decide))] at ha

/-!

## C. The criterion in the Mandelstam variables

-/

/-- The scattering plane is nondegenerate exactly when `s`, the square of the incoming relative
momentum and the square of the transverse momentum, all written in the masses and the
Mandelstam variables, are nonzero. -/
lemma hasNondegenerateScatteringPlane_iff_mandelstam :
    Z.HasNondegenerateScatteringPlane ↔ Z.mandelstam 0 1 ≠ 0 ∧
      relativeMomentumSquare (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) ≠ 0 ∧
      transverseMomentumSquare (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.momentumSquare 2)
        (Z.momentumSquare 3) (Z.mandelstam 0 1) (Z.mandelstam 0 2) ≠ 0 := by
  constructor
  · intro h
    have hs := h.mandelstam_ne_zero
    have hr := h.minkowskiProduct_self_incomingRelativeMomentum_ne_zero
    exact ⟨hs, minkowskiProduct_self_incomingRelativeMomentum hs ▸ hr,
      minkowskiProduct_self_transverseMomentum hs hr ▸
        h.minkowskiProduct_self_transverseMomentum_ne_zero⟩
  · rintro ⟨hs, hr, he⟩
    rw [← minkowskiProduct_self_incomingRelativeMomentum hs] at hr
    exact ⟨hs, hr, (minkowskiProduct_self_transverseMomentum hs hr).symm ▸ he⟩

variable {W : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}

/-- On a common mass shell, two processes with the same Mandelstam variables `s` and `t` both
have a nondegenerate scattering plane if one of them does. -/
lemma HasNondegenerateScatteringPlane.of_mandelstamPair_eq
    (h : Z.HasNondegenerateScatteringPlane) (hZ : Z.IsOnShell c m) (hW : W.IsOnShell c m)
    (he : Z.mandelstamPair = W.mandelstamPair) : W.HasNondegenerateScatteringPlane := by
  have hm (i : Fin 4) : W.momentumSquare i = Z.momentumSquare i := (hW i).trans (hZ i).symm
  rw [mandelstamPair_eq, mandelstamPair_eq, Prod.mk.injEq] at he
  rw [hasNondegenerateScatteringPlane_iff_mandelstam] at h ⊢
  simpa only [hm, ← he.1, ← he.2] using h

/-- On a mass shell with a massive particle `0`, the Mandelstam variables `s` and `t` of a
process with a nondegenerate scattering plane identify exactly one full complex Lorentz
orbit. -/
lemma HasNondegenerateScatteringPlane.mandelstamPair_eq_iff
    (h : Z.HasNondegenerateScatteringPlane) (hm : m 0 ≠ 0) (hZ : Z.IsOnShell c m)
    (hW : W.IsOnShell c m) :
    Z.mandelstamPair = W.mandelstamPair ↔ Z ∈ MulAction.orbit complexLorentzGroup W := by
  refine (h.hasNonNullResiduals ?_).mandelstamPair_eq_iff hZ hW
  rw [momentumSquare_eq_complexVector_minkowskiProduct,
    isOnShell_iff_complexVector_minkowskiProduct.mp hZ 0]
  exact_mod_cast pow_ne_zero 2 (mul_ne_zero hm c.val_ne_zero)

/-!

## D. Openness

-/

/-- The momenta with a nondegenerate scattering plane form an open set. -/
lemma isOpen_setOf_hasNondegenerateScatteringPlane :
    IsOpen {Z : TwoToTwoKinematics ComplexVector | Z.HasNondegenerateScatteringPlane} := by
  refine isOpen_iff_mem_nhds.mpr fun Z h => ?_
  have hs := h.mandelstam_ne_zero
  have hr := h.minkowskiProduct_self_incomingRelativeMomentum_ne_zero
  have hm := continuous_minkowskiProduct (X := ComplexVector × ComplexVector) continuous_fst
    continuous_snd
  have h1 := continuousAt_incomingRelativeMomentum hs
  have h2 := continuousAt_transverseMomentum hs hr
  filter_upwards [(continuous_mandelstam 0 1).continuousAt.eventually_ne hs,
    (hm.continuousAt.comp₂ h1 h1).eventually_ne hr,
    (hm.continuousAt.comp₂ h2 h2).eventually_ne
      h.minkowskiProduct_self_transverseMomentum_ne_zero] with W h1 h2 h3
  exact ⟨h1, h2, h3⟩

end

end TwoToTwoKinematics
