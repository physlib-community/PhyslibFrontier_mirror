/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.ConjTranspose
public import PhyslibFrontier.Relativity.Fermions.Dirac.GammaMatrices
public import PhyslibFrontier.Relativity.Fermions.Weyl.DualRightHanded
public import PhyslibFrontier.Relativity.Fermions.Weyl.Metric
/-!

# Charge conjugation of Dirac spinors

## i. Overview

Charge conjugation exchanges a particle and its antiparticle. On a Dirac spinor it is the map
`u ↦ -i γ² u*` of Peskin and Schroeder. Here `u*` is the complex conjugate of the spinor. The
matrix `γ²` is the gamma matrix of the y axis, Physlib's `Fermion.Dirac.gamma (Sum.inr 1)`. In
Lean the map is `-I • gamma (Sum.inr 1)` applied to the complex conjugate spinor. We call it
`Fermion.Dirac.chargeConjugation`. It is antilinear. A complex multiple of a spinor goes to the
complex conjugate multiple of its charge conjugate.

A Dirac fermion is a left-handed Weyl spinor `ψ` together with a dual right-handed one `χ`.
Write `ε` for Physlib's spinor metric `Fermion.metricRaw`, the matrix `!![0, 1; -1, 0]`. Then the
charge conjugate has the left-handed component `-ε χ*` and the dual right-handed component
`ε ψ*`. So charge conjugation exchanges the two chiralities. Applying it twice gives back the
spinor, since `ε` squares to minus the identity.

The complex conjugate of a left-handed spinor transforms like a dual right-handed one, once it is
multiplied by `ε`, and conversely. So charge conjugation commutes with the action of every
`SL(2, ℂ)` matrix on Dirac spinors. It anticommutes with the slash `v̸` of every real four-vector
`v`, which is `gammaMatrix v`. In the momentum-space Dirac equation it therefore changes the sign
of the mass term. This is why it maps the particle spinors `u(p)` to the antiparticle spinors
`v(p)`, as shown in the modules on these spinors. Charge conjugation also anticommutes with the
chirality `γ⁵`, which is `gamma5`. So it maps left-handed spinors to right-handed ones.

## ii. Key results

- `Fermion.Dirac.chargeConjugation` : charge conjugation of Dirac spinors.
- `Fermion.Dirac.chargeConjugation_mk_eq_neg_I_smul_gamma` : it is `-I • gamma (Sum.inr 1)`
  applied to the complex conjugate spinor `⟨⟨star ψ.val⟩, ⟨star χ.val⟩⟩`, with `ψ` and `χ` the
  left-handed and dual right-handed components.
- `Fermion.Dirac.chargeConjugation_chargeConjugation` : applying it twice gives back the spinor.
- `Fermion.Dirac.chargeConjugation_rep_apply` : it commutes with the action of `SL(2, ℂ)`.
- `Fermion.Dirac.chargeConjugation_gammaMatrix_apply` : it anticommutes with the slash of a
  four-vector.
- `Fermion.Dirac.chargeConjugation_gamma5_apply` : it anticommutes with the chirality.

## iii. Table of contents

- A. Charge conjugation
- B. Lorentz covariance
- C. The slash and the chirality

## iv. References

* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, charge conjugation
  of Dirac spinors, `v(p) = -i γ² (u(p))*`, with the flipped spin state `-i σ² ξ*`.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, C-symmetry, section Charge conjugation in the chiral basis, for the
  charge conjugate `(-i σ² ψ_R*, i σ² ψ_L*)` of a Dirac spinor in Weyl components.
  <https://en.wikipedia.org/wiki/C-symmetry#Charge_conjugation_in_the_chiral_basis>.
  [ref: wikipedia_c_symmetry]
* Wikipedia contributors, C-symmetry, section Majorana condition, for charge conjugation flipping
  the chirality of solutions of the Dirac equation.
  <https://en.wikipedia.org/wiki/C-symmetry#Majorana_condition>. [ref: wikipedia_c_symmetry]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open Matrix MatrixGroups Complex PauliMatrix

/-!

## A. Charge conjugation

-/

/-- Charge conjugation of Dirac spinors, the map exchanging particles and antiparticles. The
charge conjugate of the Dirac fermion with left-handed spinor `ψ` and dual right-handed spinor
`χ` has the left-handed spinor `-(metricRaw *ᵥ star χ.val)` and the dual right-handed spinor
`metricRaw *ᵥ star ψ.val`. Here `metricRaw` is the spinor metric and `star` is complex
conjugation. The map is antilinear. -/
noncomputable def chargeConjugation : Dirac →ₗ⋆[ℂ] Dirac where
  toFun u := ⟨⟨-(metricRaw *ᵥ star u.dualRight.val)⟩, ⟨metricRaw *ᵥ star u.left.val⟩⟩
  map_add' u v := by
    simp only [dualRight_add, left_add, DualRightHandedWeyl.val_add, LeftHandedWeyl.val_add,
      star_add, mulVec_add, neg_add]
    rfl
  map_smul' a u := by
    simp only [dualRight_smul, left_smul, LeftHandedWeyl.val_smul, DualRightHandedWeyl.val_smul,
      star_smul, mulVec_smul, ← smul_neg]
    rfl

/-- The charge conjugate of a Dirac fermion, written in its two Weyl components. -/
lemma chargeConjugation_mk (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    chargeConjugation ⟨ψ, χ⟩ = ⟨⟨-(metricRaw *ᵥ star χ.val)⟩, ⟨metricRaw *ᵥ star ψ.val⟩⟩ := rfl

/-- Charge conjugation applies `-I • gamma (Sum.inr 1)`, the gamma matrix of the y axis times
`-I`, to the complex conjugate spinor. -/
lemma chargeConjugation_mk_eq_neg_I_smul_gamma (ψ : LeftHandedWeyl) (χ : DualRightHandedWeyl) :
    chargeConjugation ⟨ψ, χ⟩ = -I • gamma (Sum.inr 1) ⟨⟨star ψ.val⟩, ⟨star χ.val⟩⟩ := by
  rw [chargeConjugation_mk, apply_mk_of_toMatrix_eq_fromBlocks (gamma_toMatrix_eq_fromBlocks _),
    zero_mulVec, zero_mulVec, zero_add, add_zero, smul_mk, pauliMatrix_inr_one_eq_smul_metricRaw,
    minkowskiMatrix.inr_i_inr_i, LeftHandedWeyl.smul_mk, DualRightHandedWeyl.smul_mk]
  simp only [smul_mulVec, smul_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, mul_neg,
    one_mul, I_mul_I, neg_neg, neg_one_smul, one_smul]

/-- Applying charge conjugation twice gives back the Dirac spinor. -/
@[simp]
lemma chargeConjugation_chargeConjugation (u : Dirac) :
    chargeConjugation (chargeConjugation u) = u := by
  obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u
  rw [chargeConjugation_mk, chargeConjugation_mk, star_neg, star_mulVec_eq_map_star_mulVec,
    star_mulVec_eq_map_star_mulVec, map_star_metricRaw, star_star, star_star, mulVec_mulVec,
    mulVec_neg, mulVec_mulVec, metricRaw_mul_metricRaw, neg_mulVec, neg_mulVec, one_mulVec,
    one_mulVec, neg_neg, neg_neg]

/-!

## B. Lorentz covariance

-/

/-- Charge conjugation commutes with the action `rep A` of every `SL(2, ℂ)` matrix `A` on Dirac
spinors. -/
lemma chargeConjugation_rep_apply (A : SL(2, ℂ)) (u : Dirac) :
    chargeConjugation (rep A u) = rep A (chargeConjugation u) := by
  obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u
  rw [rep_apply_mk, LeftHandedWeyl.rep_apply, DualRightHandedWeyl.rep_apply, chargeConjugation_mk,
    chargeConjugation_mk, rep_apply_mk, LeftHandedWeyl.rep_apply, DualRightHandedWeyl.rep_apply]
  simp only
  rw [star_mulVec_eq_map_star_mulVec, star_mulVec_eq_map_star_mulVec,
    ← conjTranspose_transpose (A.1⁻¹)ᴴ, conjTranspose_conjTranspose, mulVec_mulVec, mulVec_mulVec,
    ← comm_metricRaw, metricRaw_comm_star, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_neg]

/-!

## C. The slash and the chirality

-/

/-- Charge conjugation anticommutes with the slash `gammaMatrix v` of a real four-vector `v`. -/
lemma chargeConjugation_gammaMatrix_apply (v : Lorentz.Vector) (u : Dirac) :
    chargeConjugation (gammaMatrix v u) = -gammaMatrix v (chargeConjugation u) := by
  obtain ⟨ψ, χ⟩ := u
  rw [gammaMatrix_apply_mk, chargeConjugation_mk, chargeConjugation_mk, gammaMatrix_apply_mk,
    neg_mk, LeftHandedWeyl.neg_mk, DualRightHandedWeyl.neg_mk]
  simp only
  rw [star_mulVec_eq_map_star_mulVec, star_mulVec_eq_map_star_mulVec, mulVec_mulVec, mulVec_mulVec,
    metricRaw_mul_map_star_sum_smul_pauliMatrix v,
    metricRaw_mul_map_star_sum_minkowskiMatrix_mul_smul_pauliMatrix v,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_neg, neg_neg]

/-- Charge conjugation anticommutes with the chirality `gamma5`. -/
lemma chargeConjugation_gamma5_apply (u : Dirac) :
    chargeConjugation (gamma5 u) = -gamma5 (chargeConjugation u) := by
  obtain ⟨ψ, χ⟩ := u
  rw [gamma5_apply_mk, chargeConjugation_mk, chargeConjugation_mk, gamma5_apply_mk, neg_mk,
    neg_neg, LeftHandedWeyl.val_neg, star_neg, mulVec_neg, DualRightHandedWeyl.neg_mk]

end Dirac

end Fermion
