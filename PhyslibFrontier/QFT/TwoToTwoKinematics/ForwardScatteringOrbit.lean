/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ForwardScattering
public import PhyslibFrontier.QFT.TwoToTwoKinematics.HasCompatibleResiduals
/-!

# The complex Lorentz orbit of forward scattering

## i. Overview

For complex momenta, zero invariant momentum transfer need not mean zero transferred
four-vector. We keep the vector condition explicitly. Away from a vanishing two-particle
Gram determinant, the remaining invariant needed for forward scattering is just `s`.
The group includes reflections.

## ii. Key results

- `TwoToTwoKinematics.forwardScattering_mem_orbit_iff` tests membership in the orbit
  of the forward rapidity family at a given rapidity.

## iii. Table of contents

- A. Forward configurations
- B. The rapidity family

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct

noncomputable section

/-!

## A. Forward configurations

-/

variable {Z W : TwoToTwoKinematics ComplexVector} {c : SpeedOfLight} {m : Fin 4 → ℝ}

/-- For two forward configurations, a non-null first momentum and a nonzero incoming Gram
determinant in the first configuration give two non-null residuals there, followed by the
same linear dependence in both configurations. -/
lemma hasCompatibleResiduals_of_momentum_two_eq_neg
    (hz : Z.momentum 2 = -Z.momentum 0) (hw : W.momentum 2 = -W.momentum 0)
    (hp : minkowskiProduct (Z.momentum 0) (Z.momentum 0) ≠ 0)
    (hd : minkowskiProduct (Z.momentum 0) (Z.momentum 0) *
      minkowskiProduct (Z.momentum 1) (Z.momentum 1) ≠
        minkowskiProduct (Z.momentum 1) (Z.momentum 0) ^ 2) :
    Z.HasCompatibleResiduals W := by
  intro i hi
  have h₁ : Finset.Iio (1 : Fin 4) = {0} := by decide
  have h₂ : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  fin_cases i
  · refine ⟨0, Or.inr ?_⟩
    simp [hp]
  · let p := Z.momentum 0
    let q := Z.momentum 1
    let a := minkowskiProduct q p / minkowskiProduct p p
    have ha : a * minkowskiProduct p p = minkowskiProduct q p := div_mul_cancel₀ _ hp
    have ho : minkowskiProduct (q - a • p) p = 0 := by
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ha, sub_self]
    have hn : minkowskiProduct (q - a • p) (q - a • p) ≠ 0 := by
      rw [map_sub, map_smul, ho, smul_zero, sub_zero, map_sub, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, minkowskiProduct_symm p q]
      intro he
      apply hd
      calc
        minkowskiProduct p p * minkowskiProduct q q =
            a * minkowskiProduct p p * minkowskiProduct q p := by
              rw [sub_eq_zero.mp he]
              ring
        _ = _ := by rw [ha, sq]
    refine ⟨fun _ => a, Or.inr ?_⟩
    simp only [Fin.reduceFinMk, h₁, Finset.sum_singleton]
    refine ⟨hn, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst j
    exact ho
  · refine ⟨![-1, 0, 0, 0], Or.inl ?_⟩
    simp [h₂, hz, hw]
  · exact (by decide : ¬ (3 : Fin 4) < 3) hi |>.elim

/-- For forward scattering on a fixed mass shell with non-null first momentum and
nonzero incoming Gram determinant, the invariant `s` determines the full complex Lorentz
orbit among configurations with zero four-momentum transfer. -/
lemma mem_orbit_iff_of_momentum_two_eq_neg (hz : Z.momentum 2 = -Z.momentum 0)
    (hZ : Z.IsOnShell c m) (hW : W.IsOnShell c m)
    (hp : minkowskiProduct (Z.momentum 0) (Z.momentum 0) ≠ 0)
    (hd : minkowskiProduct (Z.momentum 0) (Z.momentum 0) *
      minkowskiProduct (Z.momentum 1) (Z.momentum 1) ≠
        minkowskiProduct (Z.momentum 1) (Z.momentum 0) ^ 2) :
    Z ∈ MulAction.orbit complexLorentzGroup W ↔
      W.momentum 2 = -W.momentum 0 ∧ Z.mandelstam 0 1 = W.mandelstam 0 1 := by
  constructor
  · rintro ⟨L, rfl⟩
    simp only [momentum_complexLorentzGroup_smul, ← map_neg, EmbeddingLike.apply_eq_iff_eq] at hz
    exact ⟨hz, mandelstam_complexLorentzGroup_smul L W 0 1⟩
  rintro ⟨hw, hs⟩
  apply ((hasCompatibleResiduals_of_momentum_two_eq_neg hz hw hp hd).mem_orbit_iff hZ hW).mpr
  exact ⟨hs, by simp [mandelstam_eq_minkowskiForm, hz, hw]⟩

/-!

## B. The rapidity family

-/

/-- For massive forward scattering at relative rapidity with nonzero hyperbolic sine,
the full complex Lorentz orbit on shell is characterized by zero four-momentum transfer
and the value of the Mandelstam variable `s`. -/
lemma forwardScattering_mem_orbit_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : Complex.sinh z ≠ 0) (hW : W.IsOnShell c ![a, b, a, b]) :
    forwardScattering c a b z ∈ MulAction.orbit complexLorentzGroup W ↔
      W.momentum 2 = -W.momentum 0 ∧
        (forwardScattering c a b z).mandelstam 0 1 = W.mandelstam 0 1 := by
  apply mem_orbit_iff_of_momentum_two_eq_neg rfl (isOnShell_forwardScattering c a b z) hW
  · simp [forwardScattering_momentum, ha.ne', c.pos.ne']
  simp only [forwardScattering_momentum, Matrix.cons_val_zero, Matrix.cons_val_one,
    minkowskiProduct_rapidityMomentum_self, minkowskiProduct_rapidityMomentum, sub_zero,
    Complex.ofReal_pow]
  have h : (↑(a * c.val) : ℂ) * ↑(b * c.val) ≠ 0 := by
    simp [ha.ne', hb.ne', c.pos.ne']
  intro he
  apply pow_ne_zero 2 (mul_ne_zero h hz)
  rw [mul_pow, Complex.sinh_sq]
  linear_combination -he

end

end TwoToTwoKinematics
