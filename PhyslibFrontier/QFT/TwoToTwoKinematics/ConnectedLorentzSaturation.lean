/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.QFT.TwoToTwoKinematics.FixedTransferStrip
/-!

# Connected Lorentz transformations of scattering regions

## i. Overview

To continue a scalar amplitude one needs to distinguish variation of the invariants
from motion along a Lorentz orbit. We enlarge a set of complex scattering configurations
by all transformations in the identity component. This preserves connectedness.

For elastic scattering at fixed transfer, each value of the s invariant in the upper
half-plane now labels one orbit rather than one configuration. Both physical edges
remain on the boundary, even after transforming them by the identity component.
This construction alone gives no analyticity of the amplitude.

## ii. Key results

- `TwoToTwoKinematics.isConnected_connectedLorentzSaturation` preserves connectedness.
- `TwoToTwoKinematics.existsUnique_mem_fixedTransferStrip_of_mem_connectedLorentzSaturation`
  gives a unique representative in the strip.
- `TwoToTwoKinematics.smul_mem_frontier_connectedLorentzSaturation_fixedTransferStrip`
  gives a boundary criterion for real configurations and their transforms.

## iii. Table of contents

- A. Saturation by the identity component
- B. The elastic strip and its orbits
- C. Physical boundaries

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I.B, the continuation in the upper
  half-plane of `s` at fixed negative `t`.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1.SS2>. [ref: mizera2021_crossing]
* Mizera, Crossing symmetry in the planar limit, section II.D, the physical regions of the
  s-, t- and u-channels.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S2.SS4>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector Set
open scoped Real

noncomputable section

/-!

## A. Saturation by the identity component

-/

/-- All scattering configurations obtained from a region by common transformations of
its four external momenta in the identity component of the complex Lorentz group. -/
def connectedLorentzSaturation (U : Set (TwoToTwoKinematics ComplexVector)) :
    Set (TwoToTwoKinematics ComplexVector) :=
  (fun p : complexLorentzGroup × TwoToTwoKinematics ComplexVector => p.1 • p.2) ''
    (connectedComponent 1 ×ˢ U)

variable {U : Set (TwoToTwoKinematics ComplexVector)} {K W : TwoToTwoKinematics ComplexVector}
    {L : complexLorentzGroup}

lemma mem_connectedLorentzSaturation_iff : K ∈ connectedLorentzSaturation U ↔
    ∃ L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup, ∃ W ∈ U, L • W = K := by
  constructor
  · rintro ⟨⟨L, W⟩, h, rfl⟩
    exact ⟨L, h.1, W, h.2, rfl⟩
  · rintro ⟨L, hL, W, hW, rfl⟩
    exact ⟨(L, W), ⟨hL, hW⟩, rfl⟩

lemma subset_connectedLorentzSaturation : U ⊆ connectedLorentzSaturation U :=
  fun K hK => mem_connectedLorentzSaturation_iff.mpr ⟨1, one_mem _, K, hK, one_smul _ K⟩

/-- Enlarging a connected scattering region by the complex Lorentz identity component
leaves it connected. -/
lemma isConnected_connectedLorentzSaturation (hU : IsConnected U) :
    IsConnected (connectedLorentzSaturation U) :=
  (isConnected_connectedComponent.prod hU).image _ continuous_smul.continuousOn

/-- A scattering region saturated by the complex Lorentz identity component is invariant
under that component. -/
lemma smul_mem_connectedLorentzSaturation_iff
    (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup) :
    L • K ∈ connectedLorentzSaturation U ↔ K ∈ connectedLorentzSaturation U := by
  rw [mem_connectedLorentzSaturation_iff, mem_connectedLorentzSaturation_iff]
  constructor
  · rintro ⟨M, hM, W, hW, he⟩
    exact ⟨_, mul_mem (inv_mem hL) hM, W, hW, by rw [mul_smul, he, inv_smul_smul]⟩
  · rintro ⟨M, hM, W, hW, rfl⟩
    exact ⟨_, mul_mem hL hM, W, hW, mul_smul _ _ _⟩

/-- Complex boosts and rotations about the first axis preserve any scattering region
saturated by the complex Lorentz identity component. -/
lemma boostRotation_smul_mem_connectedLorentzSaturation_iff (z w : ℂ) :
    boostRotation z w • K ∈ connectedLorentzSaturation U ↔ K ∈ connectedLorentzSaturation U :=
  smul_mem_connectedLorentzSaturation_iff (boostRotation_mem_connectedComponentOfOne z w)

/-- The complex Lorentz identity component maps limits of scattering configurations
into the closure of the saturation of the original region. -/
lemma smul_mem_closure_connectedLorentzSaturation
    (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup) (hK : K ∈ closure U) :
    L • K ∈ closure (connectedLorentzSaturation U) := by
  have h : (fun W => L • W) '' U ⊆ connectedLorentzSaturation U := by
    rintro _ ⟨W, hW, rfl⟩
    exact mem_connectedLorentzSaturation_iff.mpr ⟨L, hL, W, hW, rfl⟩
  exact closure_mono h (image_closure_subset_closure_image
    (continuous_const_smul L) ⟨K, hK, rfl⟩)

/-!

## B. The elastic strip and its orbits

-/

variable (c : SpeedOfLight) {m n : ℝ} (q : ℝ)

/-- The closure of the elastic strip saturated by the complex Lorentz identity component
remains on shell at the original transfer. -/
lemma closure_connectedLorentzSaturation_fixedTransferStrip_subset :
    closure (connectedLorentzSaturation (fixedTransferStrip c m n q)) ⊆
      {K | K.IsOnShell c ![m, n, m, n]} ∩ {K | K.mandelstam 0 2 = -(2 * ↑(q * c.val)) ^ 2} := by
  apply closure_minimal _ ((isClosed_isOnShell c _).inter (isClosed_mandelstam_eq 0 2 _))
  intro K hK
  obtain ⟨L, _, W, hW, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hK
  simpa only [mem_inter_iff, mem_ofPred_eq, isOnShell_complexLorentzGroup_smul_iff,
    mandelstam_complexLorentzGroup_smul] using
    closure_fixedTransferStrip_subset c m n q (subset_closure hW)

variable (hm : 0 < m) (hn : 0 < n)

include hm hn

/-- The Mandelstam variable `s` ranges over the upper half-plane on the connected complex
Lorentz transforms of the elastic rapidity right half-strip (positive real part and imaginary
part strictly between zero and π) at fixed momentum transfer. -/
lemma surjOn_mandelstam_zero_one_connectedLorentzSaturation_fixedTransferStrip :
    SurjOn (fun K : TwoToTwoKinematics ComplexVector => K.mandelstam 0 1)
      (connectedLorentzSaturation (fixedTransferStrip c m n q)) {v | 0 < v.im} := by
  intro s hs
  obtain ⟨K, hK, he⟩ := (bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn).surjOn hs
  exact ⟨K, subset_connectedLorentzSaturation hK, he⟩

lemma mapsTo_mandelstam_zero_one_connectedLorentzSaturation_fixedTransferStrip :
    MapsTo (fun K : TwoToTwoKinematics ComplexVector => K.mandelstam 0 1)
      (connectedLorentzSaturation (fixedTransferStrip c m n q)) {v | 0 < v.im} := by
  intro K hK
  obtain ⟨L, _, W, hW, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hK
  simp only [mandelstam_complexLorentzGroup_smul]
  exact (bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn).mapsTo hW

/-- For positive masses each configuration in the saturated elastic strip has a unique
representative in the original strip under the complex Lorentz identity component. -/
lemma existsUnique_mem_fixedTransferStrip_of_mem_connectedLorentzSaturation
    (hK : K ∈ connectedLorentzSaturation (fixedTransferStrip c m n q)) :
    ∃! W ∈ fixedTransferStrip c m n q,
      ∃ L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup, L • W = K := by
  obtain ⟨L, hL, W, hW, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hK
  refine ⟨W, ⟨hW, L, hL, rfl⟩, ?_⟩
  rintro Z ⟨hZ, M, _, he⟩
  apply (bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn).injOn hZ hW
  simpa using congrArg (fun P => P.mandelstam 0 1) he

/-- For positive masses two configurations in the saturated elastic strip have the same
s invariant exactly when they are related by the complex Lorentz identity component. -/
lemma mandelstam_zero_one_eq_iff_of_mem_connectedLorentzSaturation_fixedTransferStrip
    (hK : K ∈ connectedLorentzSaturation (fixedTransferStrip c m n q))
    (hW : W ∈ connectedLorentzSaturation (fixedTransferStrip c m n q)) :
    K.mandelstam 0 1 = W.mandelstam 0 1 ↔
      ∃ L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup, L • K = W := by
  constructor
  · obtain ⟨L, hL, P, hP, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hK
    obtain ⟨M, hM, Q, hQ, rfl⟩ := mem_connectedLorentzSaturation_iff.mp hW
    simp only [mandelstam_complexLorentzGroup_smul]
    intro he
    have hpq := (bijOn_mandelstam_zero_one_fixedTransferStrip c q hm hn).injOn hP hQ he
    exact ⟨_, mul_mem hM (inv_mem hL), by rw [mul_smul, inv_smul_smul, hpq]⟩
  · rintro ⟨L, _, rfl⟩
    simp

/-!

## C. Physical boundaries

-/

/-- For positive masses the complex Lorentz identity component takes real limits of the
elastic strip to boundary points of the saturated strip. -/
lemma smul_mem_frontier_connectedLorentzSaturation_fixedTransferStrip
    (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup)
    (hK : K ∈ closure (fixedTransferStrip c m n q)) (hr : K ∈ range (map ofReal)) :
    L • K ∈ frontier (connectedLorentzSaturation (fixedTransferStrip c m n q)) := by
  refine ⟨smul_mem_closure_connectedLorentzSaturation hL hK, fun hi => ?_⟩
  obtain ⟨M, _, W, hW, he⟩ := mem_connectedLorentzSaturation_iff.mp
    ((smul_mem_connectedLorentzSaturation_iff hL).mp (interior_subset hi))
  obtain ⟨P, rfl⟩ := hr
  have h := (mandelstam_im_pos_and_neg_of_mem_fixedTransferStrip c q hm hn hW).1
  rw [← mandelstam_complexLorentzGroup_smul M W, he, mandelstam_map_ofReal] at h
  simp at h

/-- For positive masses the complex Lorentz identity-component orbit of the physical s edge at
nonnegative real rapidity lies on the boundary of the saturated elastic strip. -/
lemma smul_fixedTransferScattering_mem_frontier_connectedLorentzSaturation
    (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup) {x : ℝ} (hx : 0 ≤ x) :
    L • fixedTransferScattering c m n q x ∈
      frontier (connectedLorentzSaturation (fixedTransferStrip c m n q)) :=
  smul_mem_frontier_connectedLorentzSaturation_fixedTransferStrip c q hm hn hL
    (fixedTransferScattering_mem_frontier_fixedTransferStrip c q hm hn hx).1
    (image_subset_range _ _ (fixedTransferScattering_mem_image_physicalRegion c q hm hn x))

/-- For positive masses the complex Lorentz identity-component orbit of the physical u edge at
nonnegative real rapidity and imaginary rapidity π lies on the boundary of the saturated
elastic strip. -/
lemma smul_fixedTransferScattering_add_pi_mul_I_mem_frontier_connectedLorentzSaturation
    (hL : L ∈ Subgroup.connectedComponentOfOne complexLorentzGroup) {x : ℝ} (hx : 0 ≤ x) :
    L • fixedTransferScattering c m n q (x + π * Complex.I) ∈
      frontier (connectedLorentzSaturation (fixedTransferStrip c m n q)) :=
  smul_mem_frontier_connectedLorentzSaturation_fixedTransferStrip c q hm hn hL
    (fixedTransferScattering_add_pi_mul_I_mem_frontier_fixedTransferStrip c q hm hn hx).1
    (image_subset_range _ _
      (fixedTransferScattering_add_pi_mul_I_mem_image_physicalRegion c q hm hn x))

end

end TwoToTwoKinematics
