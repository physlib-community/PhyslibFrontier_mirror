/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.ChargeConjugation
/-!

# Time reversal of Dirac spinors

## i. Overview

Time reversal runs a physical process backwards. It reverses momenta and spins, and it turns the
overlap of two states into its complex conjugate, so it acts by an antilinear map. On Dirac spinors
we take it to be charge conjugation `Fermion.Dirac.chargeConjugation`, followed by the chirality
`γ⁵`, which is `gamma5`, and then the time gamma matrix `γ⁰`, which is `gamma (Sum.inl 0)`. In the
Weyl basis it is `γ¹ γ³ u*`. Here `u*` is the componentwise complex conjugate, and `γ¹`, `γ³` are
the gamma matrices along the x and z axes. Peskin and Schroeder build time reversal of Dirac
spinors from the same product `γ¹ γ³`.

Applying time reversal twice multiplies every Dirac spinor by `-1`, as for every particle of
half-integer spin. Time reversal turns the slash `gammaMatrix v` of a four-vector `v` into the
slash of `LorentzGroup.parity • v`, which has the reversed spatial part and the same time part.
The Dirac operator commutes with time reversal of spinor fields (`DiracOperator.lean`).

## ii. Key results

- `Fermion.Dirac.timeReversal` : time reversal of Dirac spinors.
- `Fermion.Dirac.timeReversal_mk_eq_gamma_gamma` : it is `γ¹ γ³` applied to the componentwise
  complex conjugate `u*` of the spinor, in the Weyl basis.
- `Fermion.Dirac.timeReversal_timeReversal` : applying it twice gives minus the spinor.
- `Fermion.Dirac.timeReversal_gammaMatrix_apply` : it turns the slash of a four-vector into the
  slash of the parity-reflected four-vector.

## iii. Table of contents

- A. Time reversal

## iv. References

* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, time reversal of
  Dirac spinors, antilinear and built from the gamma matrices `γ¹ γ³` and complex conjugation.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, T-symmetry, sections Formal notation (time reversal of a Dirac spinor is
  antilinear) and Kramers' theorem (its square is minus one for half-integer spin).
  <https://en.wikipedia.org/wiki/T-symmetry#Formal_notation>,
  <https://en.wikipedia.org/wiki/T-symmetry#Kramers'_theorem>. [ref: wikipedia_t_symmetry]

-/

@[expose] public section

namespace Fermion.Dirac

/-!

## A. Time reversal

-/

/-- The antilinear map reversing the motion of a Dirac spinor. It applies charge conjugation, then
the chirality `gamma5`, then the time gamma matrix `gamma (Sum.inl 0)`. -/
noncomputable def timeReversal : Dirac →ₗ⋆[ℂ] Dirac :=
  (gamma (Sum.inl 0) ∘ₗ gamma5).comp chargeConjugation

lemma timeReversal_apply (u : Dirac) :
    timeReversal u = gamma (Sum.inl 0) (gamma5 (chargeConjugation u)) := rfl

/-- Time reversal of a Dirac spinor is the product of the gamma matrices along the x and z axes
applied to its componentwise complex conjugate. -/
lemma timeReversal_mk_eq_gamma_gamma (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    timeReversal ⟨ψ, χ⟩ = gamma (Sum.inr 0) (gamma (Sum.inr 2) ⟨⟨star ψ.val⟩, ⟨star χ.val⟩⟩) := by
  have h : gamma (Sum.inl 0) * gamma5 * gamma (Sum.inr 1) =
      Complex.I • (gamma (Sum.inr 0) * gamma (Sum.inr 2)) := by
    apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
    simp only [LinearMap.toMatrix_mul, map_smul, gamma5_toMatrix, gamma_toMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul_diagonal]
  rw [timeReversal_apply, chargeConjugation_mk_eq_neg_I_smul_gamma, map_smul, map_smul,
    ← mul_apply_eq_comp gamma5, ← mul_apply_eq_comp, ← mul_assoc, h, LinearMap.smul_apply,
    smul_smul, mul_apply_eq_comp, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Applying time reversal twice multiplies every Dirac spinor by `-1`. -/
@[simp]
lemma timeReversal_timeReversal (u : Dirac) : timeReversal (timeReversal u) = -u := by
  rw [timeReversal_apply, timeReversal_apply, chargeConjugation_gamma_apply,
    chargeConjugation_gamma5_apply, chargeConjugation_chargeConjugation]
  simp only [map_neg, neg_neg]
  rw [← mul_apply_eq_comp gamma5, gamma5_mul_gamma, LinearMap.neg_apply, map_neg,
    mul_apply_eq_comp, gamma_inl_zero_gamma_inl_zero_apply, gamma5_gamma5_apply]

/-- Time reversal turns the Dirac slash of a four-vector into the slash of the parity-reflected
four-vector. -/
lemma timeReversal_gammaMatrix_apply (v : Lorentz.Vector) (u : Dirac) :
    timeReversal (gammaMatrix v u) =
      gammaMatrix ((LorentzGroup.parity : LorentzGroup 3) • v) (timeReversal u) := by
  rw [timeReversal_apply, timeReversal_apply, gammaMatrix_parity_smul_gamma_inl_zero_apply,
    chargeConjugation_gammaMatrix_apply, map_neg, ← mul_apply_eq_comp gamma5,
    gamma5_mul_gammaMatrix, LinearMap.neg_apply, neg_neg, mul_apply_eq_comp]

end Fermion.Dirac
