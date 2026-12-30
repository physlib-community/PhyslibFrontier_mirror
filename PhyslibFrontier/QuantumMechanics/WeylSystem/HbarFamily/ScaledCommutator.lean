/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.HbarFamily.Basic
/-!

# The scaled commutator of Weyl operators

## i. Overview

Dividing a Weyl commutator by `iℏ` before taking the classical limit retains information
about the Poisson bracket. For normalized states, the limiting mean depends only on the
symplectic pairing and the limiting expectation of a single Weyl operator.

## ii. Key results

- `WeylSystem.HbarFamily.scaledCommutator` : the Weyl commutator divided by `iℏ`.
- `WeylSystem.HbarFamily.tendsto_inner_scaledCommutator` : its mean in the classical limit.

## iii. Table of contents

- A. The scaled commutator and its classical limit

## iv. References

* P. A. M. Dirac, The Principles of Quantum Mechanics, 4th ed., chapter IV, section 21,
  pp. 86–87 ([fourth edition reprint](https://books.google.com/books?id=svhAAQAAIAAJ&pg=PA86)).
  [ref: dirac_principles_1958]

-/

@[expose] public section

namespace QuantumMechanics.WeylSystem.HbarFamily

open Complex Filter Topology

/-!

## A. The scaled commutator and its classical limit

-/

variable? {V : Type*} [PhaseSpace V] =>
  {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {ω : LinearMap.BilinForm ℝ V}

open scoped InnerProductSpace

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commutator of two Weyl operators divided by `iℏ`, where `ℏ` is the reduced Planck
constant. At zero the definition returns zero, not the classical limit. -/
noncomputable def scaledCommutator {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (W : HbarFamily ω A) (ℏ : ℝ) (x y : V) : A :=
  (I * ℏ)⁻¹ • (W ℏ x * W ℏ y - W ℏ y * W ℏ x)

/-- As the reduced Planck constant `ℏ` tends to zero, the normalized-state mean of the Weyl
commutator divided by `iℏ` tends to minus the symplectic pairing times the limiting expectation
of the Weyl operator labelled by the sum of the two phase-space vectors. -/
lemma tendsto_inner_scaledCommutator (hω : ω.IsAlt) (W : HbarFamily ω (H →L[ℂ] H))
    {χ : ℝ → H} (hχ : ∀ ℏ : ℝ, ℏ ≠ 0 → ‖χ ℏ‖ = 1) (x y : V) {z : ℂ}
    (hz : Tendsto (fun ℏ : ℝ => ⟪χ ℏ, W ℏ (x + y) (χ ℏ)⟫_ℂ) (𝓝[≠] 0) (𝓝 z)) :
    Tendsto (fun ℏ : ℝ =>
      ⟪χ ℏ, W.scaledCommutator ℏ x y (χ ℏ)⟫_ℂ)
      (𝓝[≠] 0) (𝓝 (-(ω x y : ℂ) * z)) := by
  let R := fun ℏ : ℝ => (I * ℏ)⁻¹ • (W ℏ x * W ℏ y - W ℏ y * W ℏ x) +
    (ω x y : ℂ) • W ℏ (x + y)
  have hR : Tendsto (fun ℏ : ℝ => ⟪χ ℏ, R ℏ (χ ℏ)⟫_ℂ) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (W.dirac_correspondence hω x y)
    filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
    refine (norm_inner_le_norm (𝕜 := ℂ) (χ ℏ) (R ℏ (χ ℏ))).trans ?_
    rw [hχ ℏ hℏ, one_mul]
    simpa only [hχ ℏ hℏ, mul_one] using (R ℏ).le_opNorm (χ ℏ)
  have happly (ℏ : ℝ) : R ℏ (χ ℏ) =
      W.scaledCommutator ℏ x y (χ ℏ) +
        (ω x y : ℂ) • W ℏ (x + y) (χ ℏ) := rfl
  simpa only [happly,
    inner_add_right, inner_smul_right, add_sub_cancel_right, zero_sub, neg_mul] using
    hR.sub (hz.const_mul (ω x y : ℂ))

end QuantumMechanics.WeylSystem.HbarFamily
