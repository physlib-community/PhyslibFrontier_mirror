/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SpeedOfLight
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Tachyonic mass shells

## i. Overview

Spacelike momenta have negative Minkowski square in the mostly minus convention.
Unlike the massive particle shell, the tachyonic shell imposes no energy sign:
a boost can reverse the energy of a spacelike momentum. The positive mass parameter
labels the invariant level set, not a rest mass. There is no rest frame.

## ii. Key results

- `Lorentz.Vector.lorentzGroup_smul_mem_tachyonicMassShell_iff` : Lorentz transformations
  preserve each shell.
- `Lorentz.Vector.minkowskiProduct_self_neg_iff` : each spacelike momentum lies on a unique
  shell with positive mass parameter.

## iii. Table of contents

- A. Spacelike momenta
- B. Changes of units

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ} {c : SpeedOfLight} {m : ℝ} {p : Vector d}

/-!

## A. Spacelike momenta

-/

/-- The tachyonic mass shell with mass parameter `m` and speed of light `c` has
Minkowski square `-(m c)²`.
Either sign of the parameter gives the same set. At zero it degenerates to the full light cone,
including the origin. -/
def tachyonicMassShell (c : SpeedOfLight) (m : ℝ) : Set (Vector d) :=
  {p | ⟪p, p⟫ₘ = -(m * c.val) ^ 2}

/-- The invariant condition for membership in the tachyonic shell. -/
lemma mem_tachyonicMassShell_iff :
    p ∈ tachyonicMassShell c m ↔ ⟪p, p⟫ₘ = -(m * c.val) ^ 2 := Iff.rfl

/-- A mass parameter `m` and its absolute value `|m|` give the same tachyonic shell, since the
shell only depends on the square of the product of the mass parameter and the speed of light `c`. -/
lemma tachyonicMassShell_abs (c : SpeedOfLight) (m : ℝ) :
    (tachyonicMassShell c |m| : Set (Vector d)) = tachyonicMassShell c m := by
  ext p
  rw [mem_tachyonicMassShell_iff, mem_tachyonicMassShell_iff, mul_pow, mul_pow, sq_abs]

/-- The full Lorentz group preserves the tachyonic shell, even under time reversal. -/
lemma lorentzGroup_smul_mem_tachyonicMassShell_iff (Λ : LorentzGroup d) :
    Λ • p ∈ tachyonicMassShell c m ↔ p ∈ tachyonicMassShell c m := by
  rw [mem_tachyonicMassShell_iff, mem_tachyonicMassShell_iff, minkowskiProduct_invariant]

/-- A spacelike momentum determines a unique positive mass parameter from the magnitude
of its Minkowski square, without choosing an energy branch. -/
lemma minkowskiProduct_self_neg_iff (c : SpeedOfLight) :
    ⟪p, p⟫ₘ < 0 ↔ ∃! m : ℝ, 0 < m ∧ p ∈ tachyonicMassShell c m := by
  simp only [mem_tachyonicMassShell_iff]
  constructor
  · intro hp
    refine ⟨√(-⟪p, p⟫ₘ) / c.val, ⟨div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hp)) c.pos, ?_⟩, ?_⟩
    · rw [div_mul_cancel₀ _ c.pos.ne', Real.sq_sqrt (neg_nonneg.mpr hp.le), neg_neg]
    · rintro m ⟨hm, heq⟩
      rw [heq, neg_neg, Real.sqrt_sq (mul_pos hm c.pos).le, mul_div_cancel_right₀ _ c.pos.ne']
  · rintro ⟨m, ⟨hm, heq⟩, _⟩
    rw [heq]
    exact neg_neg_of_pos (pow_pos (mul_pos hm c.pos) _)

/-!

## B. Changes of units

-/

/-- Rescaling four-momentum and the product of mass parameter and light speed by the same
positive factor preserves shell membership. -/
lemma smul_mem_tachyonicMassShell_iff {k m' : ℝ} {c' : SpeedOfLight} (hk : 0 < k)
    (h : m' * c'.val = k * (m * c.val)) :
    k • p ∈ tachyonicMassShell c' m' ↔ p ∈ tachyonicMassShell c m := by
  rw [mem_tachyonicMassShell_iff, mem_tachyonicMassShell_iff, minkowskiProduct_smul_self,
    h, mul_pow, ← mul_neg, mul_right_inj' (pow_ne_zero 2 hk.ne')]

open Dimension UnitDependent LTMCTUnitChoices

/-- Membership in the tachyonic shell is independent of units. -/
lemma mem_tachyonicMassShell_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) => p.val ∈ tachyonicMassShell c m.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, WithDim.scaleUnit_val,
    NNReal.smul_def, smul_eq_mul]
  apply propext
  apply smul_mem_tachyonicMassShell_iff (NNReal.coe_pos.mpr (dimScale_pos v u _))
  rw [SpeedOfLight.scaleUnit_val, mul_mul_mul_comm _ m.val, ← NNReal.coe_mul, ← map_mul]

/-- That a mass parameter and its absolute value give the same tachyonic shell holds in every
system of units. -/
lemma tachyonicMassShell_abs_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ) =>
      (tachyonicMassShell c |m.val| : Set (Vector d)) = tachyonicMassShell c m.val) := by
  intro u v
  funext c m
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true (tachyonicMassShell_abs _ _) (tachyonicMassShell_abs _ _))

/-- The classification of spacelike momenta is independent of units. -/
lemma minkowskiProduct_self_neg_iff_isDimensionallyCorrect (d : ℕ) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      ⟪p.val, p.val⟫ₘ < 0 ↔ ∃! m : ℝ, 0 < m ∧
        p.val ∈ tachyonicMassShell c m) := by
  intro u v
  funext c p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext (iff_of_true (minkowskiProduct_self_neg_iff _) (minkowskiProduct_self_neg_iff _))

/-- Lorentz invariance of the tachyonic shell holds in every system of units. -/
lemma lorentzGroup_smul_mem_tachyonicMassShell_iff_isDimensionallyCorrect (Λ : LorentzGroup d) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector d)) =>
      Λ • p.val ∈ tachyonicMassShell c m.val ↔ p.val ∈ tachyonicMassShell c m.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left,
    lorentzGroup_smul_mem_tachyonicMassShell_iff]

end Vector

end Lorentz
