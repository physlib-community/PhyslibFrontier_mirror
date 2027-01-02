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
public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneWave
/-!

# Charge conjugation of Dirac spinors

## i. Overview

Charge conjugation exchanges particle and antiparticle spinors. We use the convention
`u ↦ -i γ² u*` of Peskin and Schroeder. Here `u*` denotes componentwise complex conjugation
and `γ²` is the gamma matrix along the y axis, `gamma (Sum.inr 1)`.

In the Weyl basis, a Dirac spinor consists of a left-handed spinor `ψ` and a dual right-handed
spinor `χ`. Charge conjugation sends this pair to `(-ε χ*, ε ψ*)`, where `ε` is the spinor
metric `Fermion.metricRaw`. Thus it exchanges the two chiralities.

Charge conjugation commutes with proper orthochronous Lorentz transformations but anticommutes
with the slash of a real four-momentum. This reverses the relative sign between the momentum
and mass terms in the momentum-space Dirac equation. For the action on particle and antiparticle
spinors with specified spin states, see `MomentumSpaceSolutions/VSpinor.lean`.

Charge conjugation also anticommutes with each gamma matrix `γ^μ`, which is `gamma μ`. Physlib's
Dirac spinors carry no topology, so derivatives and integrals of spinor fields are taken in the
chiral coordinates. There charge conjugation is the real linear map
`Fermion.Dirac.chargeConjugationInChiralCoordinates`. With it, `DiracOperator.lean` shows that the
charge conjugate of a solution of the Dirac equation is again a solution.

Charge conjugation reverses the four-momentum of a spinor plane wave. In a finite
superposition it also conjugates each spinor amplitude.

## ii. Key results

- `Fermion.Dirac.chargeConjugation` : charge conjugation of Dirac spinors.
- `Fermion.Dirac.chargeConjugation_mk_eq_neg_I_smul_gamma` : the gamma matrix formula in the
  Weyl basis.
- `Fermion.Dirac.chargeConjugation_chargeConjugation` : applying it twice gives back the spinor.
- `Fermion.Dirac.chargeConjugation_rep_apply` : it commutes with the action of `SL(2, ℂ)`.
- `Fermion.Dirac.chargeConjugation_gammaMatrix_apply` : it anticommutes with the slash of a
  four-vector.
- `Fermion.Dirac.chargeConjugation_gamma_apply` : it anticommutes with each gamma matrix.
- `Fermion.Dirac.chargeConjugation_gamma5_apply` : it anticommutes with the chirality.
- `Fermion.Dirac.chargeConjugationInChiralCoordinates` : charge conjugation in chiral coordinates.
- `Fermion.Dirac.chargeConjugation_sum_planeWave_smul` : charge conjugation turns a superposition of
  plane waves into one of the reversed four-momenta, with charge conjugate amplitudes.

## iii. Table of contents

- A. Charge conjugation
- B. Lorentz covariance
- C. The slash and the chirality
- D. Charge conjugation on the chiral coordinates
- E. Charge conjugation of spinor plane waves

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

namespace Fermion.Dirac

open Matrix MatrixGroups Complex PauliMatrix

/-!

## A. Charge conjugation

-/

/-- The antilinear map exchanging particle and antiparticle Dirac spinors in the Weyl basis. -/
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

/-- Charge conjugation of a Dirac spinor is minus the imaginary unit times the y-axis gamma matrix
applied to its componentwise complex conjugate. -/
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
  simp only [chargeConjugation_mk, star_neg, star_mulVec_eq_map_star_mulVec, map_star_metricRaw,
    star_star, mulVec_neg, mulVec_mulVec, metricRaw_mul_metricRaw, neg_mulVec, one_mulVec, neg_neg]

/-!

## B. Lorentz covariance

-/

/-- Charge conjugation commutes with the action of the spin group `SL(2, ℂ)` on Dirac spinors. -/
lemma chargeConjugation_rep_apply (A : SL(2, ℂ)) (u : Dirac) :
    chargeConjugation (rep A u) = rep A (chargeConjugation u) := by
  obtain ⟨⟨ψ⟩, ⟨χ⟩⟩ := u
  simp only [rep_apply_mk, LeftHandedWeyl.rep_apply, DualRightHandedWeyl.rep_apply,
    chargeConjugation_mk, star_mulVec_eq_map_star_mulVec, mulVec_mulVec]
  rw [← conjTranspose_transpose (A.1⁻¹)ᴴ, conjTranspose_conjTranspose, ← comm_metricRaw,
    metricRaw_comm_star, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_neg]

/-!

## C. The slash and the chirality

-/

/-- Charge conjugation anticommutes with the Dirac slash of any real four-vector. -/
lemma chargeConjugation_gammaMatrix_apply (v : Lorentz.Vector) (u : Dirac) :
    chargeConjugation (gammaMatrix v u) = -gammaMatrix v (chargeConjugation u) := by
  obtain ⟨ψ, χ⟩ := u
  simp only [gammaMatrix_apply_mk, chargeConjugation_mk, neg_mk, LeftHandedWeyl.neg_mk,
    DualRightHandedWeyl.neg_mk, star_mulVec_eq_map_star_mulVec, mulVec_mulVec]
  rw [metricRaw_mul_map_star_sum_smul_pauliMatrix v,
    metricRaw_mul_map_star_sum_minkowskiMatrix_mul_smul_pauliMatrix v,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_neg, neg_neg]

/-- Charge conjugation anticommutes with each upper-index gamma matrix `gamma μ`, along the
spacetime coordinate `μ`. -/
lemma chargeConjugation_gamma_apply (μ : Fin 1 ⊕ Fin 3) (u : Dirac) :
    chargeConjugation (gamma μ u) = -gamma μ (chargeConjugation u) := by
  rw [gamma_eq_minkowskiMatrix_smul_gammaMatrix_basis, LinearMap.smul_apply,
    LinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smulₛₗ,
    Complex.conj_ofReal, chargeConjugation_gammaMatrix_apply, smul_neg]

/-- Charge conjugation anticommutes with the Dirac chirality operator. -/
lemma chargeConjugation_gamma5_apply (u : Dirac) :
    chargeConjugation (gamma5 u) = -gamma5 (chargeConjugation u) := by
  obtain ⟨ψ, χ⟩ := u
  simp only [gamma5_apply_mk, chargeConjugation_mk, neg_mk, LeftHandedWeyl.val_neg, star_neg,
    mulVec_neg, DualRightHandedWeyl.neg_mk, neg_neg]

/-!

## D. Charge conjugation on the chiral coordinates

-/

/-- Charge conjugation acting on the chiral coordinates of Dirac fermions, as a continuous real
linear equivalence of `Fin 4 → ℂ`. Physlib's Dirac fermions carry no topology. So derivatives and
integrals of spinor fields are taken in the chiral coordinates, and charge conjugation is moved
through them in this form. It is only real linear, since charge conjugation conjugates complex
multiples. It is its own inverse. -/
noncomputable def chargeConjugationInChiralCoordinates : (Fin 4 → ℂ) ≃L[ℝ] (Fin 4 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun w := chiralBasis.equivFun (chargeConjugation (chiralBasis.equivFun.symm w))
      invFun w := chiralBasis.equivFun (chargeConjugation (chiralBasis.equivFun.symm w))
      left_inv w := by
        simp only [LinearEquiv.symm_apply_apply, chargeConjugation_chargeConjugation,
          LinearEquiv.apply_symm_apply]
      right_inv w := by
        simp only [LinearEquiv.symm_apply_apply, chargeConjugation_chargeConjugation,
          LinearEquiv.apply_symm_apply]
      map_add' v w := by simp only [map_add]
      map_smul' r w := by
        rw [← Complex.coe_smul, map_smul, map_smulₛₗ, map_smulₛₗ, Complex.conj_ofReal]
        simp only [RingHom.id_apply, Complex.coe_smul] }

lemma chargeConjugationInChiralCoordinates_apply (w : Fin 4 → ℂ) :
    chargeConjugationInChiralCoordinates w =
      chiralBasis.equivFun (chargeConjugation (chiralBasis.equivFun.symm w)) := rfl

lemma chargeConjugation_chiralBasis_equivFun_symm (w : Fin 4 → ℂ) :
    chargeConjugation (chiralBasis.equivFun.symm w) =
      chiralBasis.equivFun.symm (chargeConjugationInChiralCoordinates w) := by
  rw [chargeConjugationInChiralCoordinates_apply, LinearEquiv.symm_apply_apply]

lemma differentiable_chiralBasis_equivFun_chargeConjugation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → Dirac} (hψ : Differentiable ℝ fun y => chiralBasis.equivFun (ψ y)) :
    Differentiable ℝ fun y => chiralBasis.equivFun (chargeConjugation (ψ y)) := by
  have h : (fun y => chiralBasis.equivFun (chargeConjugation (ψ y))) =
      chargeConjugationInChiralCoordinates ∘ fun y => chiralBasis.equivFun (ψ y) := by
    funext y
    simp only [Function.comp_apply, chargeConjugationInChiralCoordinates_apply,
      LinearEquiv.symm_apply_apply]
  exact h ▸ chargeConjugationInChiralCoordinates.differentiable.comp hψ

/-!

## E. Charge conjugation of spinor plane waves

-/

open SpaceTime

variable {ℏ : ℝ}

/-- The charge conjugate of a plane wave of four-momentum `k` times a constant spinor `u` is the
plane wave of the reversed four-momentum `-k` times the charge conjugate of `u`. -/
lemma chargeConjugation_planeWave_smul (k : Lorentz.Vector) (u : Dirac) :
    (fun x => chargeConjugation (planeWave ℏ k x • u)) =
      fun x => planeWave ℏ (-k) x • chargeConjugation u := by
  funext x
  rw [map_smulₛₗ, planeWave_neg]

/-- The charge conjugate of a finite superposition of plane waves is the superposition of the
plane waves of the reversed four-momenta, with the charge conjugate spinor amplitudes. -/
lemma chargeConjugation_sum_planeWave_smul {ι : Type} (s : Finset ι) (k : ι → Lorentz.Vector)
    (u : ι → Dirac) :
    (fun x => chargeConjugation (∑ i ∈ s, planeWave ℏ (k i) x • u i)) =
      fun x => ∑ i ∈ s, planeWave ℏ (-k i) x • chargeConjugation (u i) := by
  funext x
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (chargeConjugation_planeWave_smul (k i) (u i)) x

end Fermion.Dirac
