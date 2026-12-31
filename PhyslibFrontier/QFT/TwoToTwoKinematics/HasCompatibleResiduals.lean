/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroupAlignment
/-!

# Matching dependent external momenta

## i. Overview

In forward scattering an outgoing momentum repeats an incoming momentum up to sign.
Such dependencies do not obstruct successive Lorentz transformations if the two
configurations obey the same relations. At each step we either match a non-null
orthogonal residual or recover the momentum from earlier ones. This test is ordered
and does not handle a nonzero null residual in an independent direction.

## ii. Key results

- `TwoToTwoKinematics.HasCompatibleResiduals.mem_orbit_iff` reduces orbit membership
  to equality of two Mandelstam variables for compatible configurations.

## iii. Table of contents

- A. Matching linear dependencies
- B. Successive alignment

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct

noncomputable section

/-!

## A. Matching linear dependencies

-/

/-- Two scattering configurations have compatible residuals if each of the first three
momenta either depends on earlier momenta with the same coefficients in both configurations
or has a non-null orthogonal residual in the first configuration. -/
def HasCompatibleResiduals (Z W : TwoToTwoKinematics ComplexVector) : Prop :=
  ∀ i : Fin 4, i < 3 → ∃ a : Fin 4 → ℂ,
    let p := ∑ j ∈ Finset.Iio i, a j • Z.momentum j
    let q := ∑ j ∈ Finset.Iio i, a j • W.momentum j
    let r := Z.momentum i - p
    (Z.momentum i = p ∧ W.momentum i = q) ∨
      (minkowskiProduct r r ≠ 0 ∧ ∀ j < i, minkowskiProduct r (Z.momentum j) = 0)

variable {Z W : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}

lemma HasCompatibleResiduals.smul_right (h : Z.HasCompatibleResiduals W)
    (L : complexLorentzGroup) : Z.HasCompatibleResiduals (L • W) := by
  intro i hi
  obtain ⟨a, ha⟩ := h i hi
  refine ⟨a, ?_⟩
  rcases ha with ⟨hz, hw⟩ | hr
  · exact Or.inl ⟨hz, by simp only [momentum_complexLorentzGroup_smul, hw, map_sum, map_smul]⟩
  exact Or.inr hr

/-!

## B. Successive alignment

-/

private lemma HasCompatibleResiduals.align (h : Z.HasCompatibleResiduals W)
    (hg : ∀ i j, minkowskiProduct (Z.momentum i) (Z.momentum j) =
      minkowskiProduct (W.momentum i) (W.momentum j)) (i : Fin 4) (hi : i < 3)
    (he : ∀ j < i, W.momentum j = Z.momentum j) :
    ∃ L : complexLorentzGroup, ∀ j ≤ i, L.val (W.momentum j) = Z.momentum j := by
  obtain ⟨a, ha⟩ := h i hi
  rcases ha with ⟨hz, hw⟩ | ⟨hn, ho⟩
  · refine ⟨1, fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hlt
    · rw [hw, hz, map_sum]
      exact Finset.sum_congr rfl fun k hk => congrArg (a k • ·) (he k (Finset.mem_Iio.mp hk))
    exact he j hlt
  let v := ∑ j ∈ Finset.Iio i, a j • Z.momentum j
  have hp (j : Fin 4) (hj : j < i) : minkowskiProduct (Z.momentum i) (Z.momentum j) =
      minkowskiProduct (W.momentum i) (Z.momentum j) := by
    rw [hg, he j hj]
  have hv : minkowskiProduct (Z.momentum i) v = minkowskiProduct (W.momentum i) v := by
    simp only [v, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j hj => congrArg (a j • ·) (hp j (Finset.mem_Iio.mp hj))
  have eq : minkowskiProduct (Z.momentum i - v) (Z.momentum i - v) =
      minkowskiProduct (W.momentum i - v) (W.momentum i - v) := by
    simp only [map_sub, LinearMap.sub_apply, minkowskiProduct_symm v (Z.momentum i),
      minkowskiProduct_symm v (W.momentum i), hv, hg]
  obtain ⟨L, hl, hf⟩ := exists_complexLorentzGroup_apply_eq_of_minkowskiProduct_eq hn eq
  have fix (j : Fin 4) (hj : j < i) : L.val (Z.momentum j) = Z.momentum j := by
    apply hf _ (ho j hj)
    simpa only [map_sub, LinearMap.sub_apply, hp j hj] using ho j hj
  have fixv : L.val v = v := by
    simp only [v, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j hj => congrArg (a j • ·) (fix j (Finset.mem_Iio.mp hj))
  refine ⟨L⁻¹, fun j hj => L.val.symm_apply_eq.mpr ?_⟩
  rcases hj.eq_or_lt with rfl | hlt
  · rw [map_sub, fixv] at hl
    exact (sub_left_inj.mp hl).symm
  rw [he j hlt, fix j hlt]

/-- Equal momentum Gram matrices suffice for full complex Lorentz equivalence when the
configurations share a linear dependence at each step where successive
orthogonalization of the external momenta fails to give a non-null residual in the first
configuration. -/
lemma HasCompatibleResiduals.mem_orbit_of_minkowskiProduct_eq (h : Z.HasCompatibleResiduals W)
    (hg : ∀ i j, minkowskiProduct (Z.momentum i) (Z.momentum j) =
      minkowskiProduct (W.momentum i) (W.momentum j)) :
    Z ∈ MulAction.orbit complexLorentzGroup W := by
  have partialAlignment (n : ℕ) (hn : n ≤ 3) : ∃ L : complexLorentzGroup,
      ∀ j : Fin 4, j.val < n → (L • W).momentum j = Z.momentum j := by
    induction n with
    | zero => exact ⟨1, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      obtain ⟨L, hl⟩ := ih (by omega)
      have g : ∀ i j, minkowskiProduct (Z.momentum i) (Z.momentum j) =
          minkowskiProduct ((L • W).momentum i) ((L • W).momentum j) := by
        simp only [momentum_complexLorentzGroup_smul,
          minkowskiProduct_complexLorentzGroup_apply, hg]
        exact fun _ _ => trivial
      obtain ⟨M, hm⟩ := (h.smul_right L).align g ⟨n, by omega⟩ (show n < 3 from hn) hl
      exact ⟨M * L, fun j hj => hm j (Nat.le_of_lt_succ hj)⟩
  obtain ⟨L, hl⟩ := partialAlignment 3 le_rfl
  refine ⟨L, TwoToTwoKinematics.ext (funext fun j => ?_)⟩
  have hc := (L • W).momentum_zero_add_momentum_one
  rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide),
    Z.momentum_zero_add_momentum_one] at hc
  fin_cases j
  · exact hl 0 (by decide)
  · exact hl 1 (by decide)
  · exact hl 2 (by decide)
  · exact (add_left_cancel (neg_injective hc)).symm

/-- On the mass shell, the Mandelstam variables `s` and `t` classify full complex Lorentz
orbits when the configurations share a linear dependence at each step where successive
orthogonalization of the external momenta fails to give a non-null residual in the first
configuration. -/
lemma HasCompatibleResiduals.mem_orbit_iff (h : Z.HasCompatibleResiduals W)
    (hZ : Z.IsOnShell c m) (hW : W.IsOnShell c m) :
    Z ∈ MulAction.orbit complexLorentzGroup W ↔
      Z.mandelstam 0 1 = W.mandelstam 0 1 ∧ Z.mandelstam 0 2 = W.mandelstam 0 2 := by
  constructor
  · intro ho
    exact ⟨mandelstam_eq_of_mem_complexLorentzGroup_orbit W ho 0 1,
      mandelstam_eq_of_mem_complexLorentzGroup_orbit W ho 0 2⟩
  rintro ⟨hs, ht⟩
  exact h.mem_orbit_of_minkowskiProduct_eq
    (hZ.minkowskiProduct_eq_of_mandelstam_eq hW hs ht)

end

end TwoToTwoKinematics
