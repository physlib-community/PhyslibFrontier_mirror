/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.ArakiWyssMap
public import PhyslibFrontier.QuantumMechanics.CARSystem.IsQuasiFree

/-!
# The left Araki–Wyss representation for finitely many fermion modes

## i. Overview

Each mode has a mean occupation between zero and one. On a doubled system we give the
first copy the square root of the vacancy probability as amplitude and the second copy
the square root of the occupation probability. Conjugation on the second copy exchanges
particles and holes. The doubled vacuum then reproduces the correlations of the partially
occupied modes, including the limiting cases of empty and filled modes.

## ii. Key results

- `leftArakiWyss` restricts doubled Majorana fields to the physical modes.
- `twoPointFunction_leftArakiWyss` gives the vacuum correlations after restriction.
- `IsQuasiFree.leftArakiWyss` gives Wick's rule after restriction.

## iii. Table of contents

- A. Restricting the fields
- B. Measuring occupations

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and
  Anticommutation Relations, section 10.2, Theorem 43,
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]
-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace

variable {n : ℕ} (ρ : Fin n → Set.Icc (0 : ℝ) 1)

/-! ## A. Restricting the fields -/

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (B : CARSystem (innerₗ (EuclideanSpace ℂ (Fin (n + n)))) A)

/-- The left Araki–Wyss fields with occupations `ρ` in a doubled CAR system `B`. -/
def leftArakiWyss : CARSystem (innerₗ (EuclideanSpace ℂ (Fin n))) A :=
  B.comp (arakiWyssMap ρ) (innerₗ_arakiWyssMap ρ)

lemma leftArakiWyss_apply (x : EuclideanSpace ℂ (Fin n)) :
    B.leftArakiWyss ρ x = B (arakiWyssMap ρ x) := rfl

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {D : CARSystem (innerₗ (EuclideanSpace ℂ (Fin (n + n)))) (H →L[ℂ] H)} {Ψ : H}

/-- A quasi-free vector remains quasi-free for the left Araki–Wyss fields. -/
lemma IsQuasiFree.leftArakiWyss (h : D.IsQuasiFree Ψ) : (D.leftArakiWyss ρ).IsQuasiFree Ψ :=
  h.comp _ (innerₗ_arakiWyssMap ρ)

/-- In the doubled vacuum each mode contributes a mixture of its empty and filled
contractions to the left Araki–Wyss two-point function. -/
lemma twoPointFunction_leftArakiWyss (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    (D.leftArakiWyss ρ).twoPointFunction Ψ x y =
      arakiWyssTwoPointFunction ρ x y :=
  (hv _ _).trans (inner_arakiWyssMap ρ x y)

/-! ## B. Measuring occupations -/

/-- In the doubled vacuum, the imaginary part of the left Araki–Wyss two-point function
for a mode’s two Majoranas equals its vacancy probability minus its occupation
probability. -/
lemma twoPointFunction_leftArakiWyss_single (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ)
    (i : Fin n) :
    (D.leftArakiWyss ρ).twoPointFunction Ψ (EuclideanSpace.single i 1)
      (EuclideanSpace.single i I) = (1 - 2 * ((ρ i : ℝ) : ℂ)) * I := by
  rw [twoPointFunction_leftArakiWyss ρ hv, arakiWyssTwoPointFunction_apply,
    Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hji
    simp [hji]
  · simp

/-- In the doubled vacuum, the imaginary part of the left Araki–Wyss two-point function
determines all mean occupations of the embedding. -/
lemma eq_of_twoPointFunction_leftArakiWyss_im_eq
    (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ)
    (σ : Fin n → Set.Icc (0 : ℝ) 1)
    (he : ∀ x y, ((D.leftArakiWyss ρ).twoPointFunction Ψ x y).im =
      ((D.leftArakiWyss σ).twoPointFunction Ψ x y).im) : ρ = σ := by
  funext i
  apply Subtype.ext
  have hi := he (EuclideanSpace.single i 1) (EuclideanSpace.single i I)
  rw [twoPointFunction_leftArakiWyss_single ρ hv,
    twoPointFunction_leftArakiWyss_single σ hv] at hi
  simp at hi
  linarith

end QuantumMechanics.CARSystem
