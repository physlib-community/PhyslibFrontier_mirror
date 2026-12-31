/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroupAlignment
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

private lemma HasNonNullResiduals.align (h : Z.HasNonNullResiduals)
    (hg : ∀ i j, minkowskiProduct (Z.momentum i) (Z.momentum j) =
      minkowskiProduct (W.momentum i) (W.momentum j)) (i : Fin 4) (hi : i < 3)
    (he : ∀ j < i, W.momentum j = Z.momentum j) :
    ∃ L : complexLorentzGroup, ∀ j ≤ i, L.val (W.momentum j) = Z.momentum j := by
  obtain ⟨a, hn, ho⟩ := h i hi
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
first three momenta of the target have non-null orthogonal residuals. -/
lemma HasNonNullResiduals.mem_orbit_of_minkowskiProduct_eq (h : Z.HasNonNullResiduals)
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
      obtain ⟨M, hm⟩ := h.align g ⟨n, by omega⟩ (show n < 3 from hn) hl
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
orbits when the first three momenta have non-null orthogonal residuals. -/
lemma HasNonNullResiduals.mem_orbit_iff (h : Z.HasNonNullResiduals)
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
