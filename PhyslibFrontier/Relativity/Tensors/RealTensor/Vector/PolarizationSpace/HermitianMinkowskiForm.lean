/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexTransport
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexMk
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.MinkowskiForm
/-!

# The Hermitian Minkowski product of complex polarizations

## i. Overview

The quantum states of a vector particle, such as the photon or a massive spin-one boson, with a
given four-momentum `k` are complex polarizations. These are the elements of
`ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace k`, the complex combinations of real polarizations. A
circular polarization of a photon, `e_x + i e_y`, is an example. To turn the polarizations into a
Hilbert space we need a Hermitian inner product on them, invariant under Lorentz transformations.

In this module we define the Hermitian Minkowski product of complex polarizations,
`Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm k`. On real polarizations with complex
coefficients it is their Minkowski product, `Lorentz.Vector.PolarizationSpace.minkowskiForm k`,
times the complex conjugate of the first coefficient and the second coefficient. It is
conjugate-linear in its first argument and linear in its second, as is the convention for inner
products in Mathlib. On the classes of two complex polarization vectors it is the Minkowski
product of their components, with the components of the first complex conjugated.

The Hermitian Minkowski product is unchanged by Lorentz transformations. So the little group of
`k` acts on the complex polarizations by isometries.

For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, minus
the Minkowski product of real polarizations is positive definite. Then so is minus the Hermitian
Minkowski product. The Hermitian Minkowski square of a complex polarization is a real number. It
is the sum of the Minkowski squares of its real and imaginary parts. It is negative for every
nonzero complex polarization. Minus the Hermitian Minkowski product is therefore an inner product
on the complex polarizations, and the little group acts on them by unitary transformations.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm` : the Hermitian Minkowski product of
  complex polarizations.
- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_tmul` : on polarizations with complex
  coefficients it is the Minkowski product of the real polarizations times the coefficients.
- `Lorentz.Vector.PolarizationSpace.star_hermitianMinkowskiForm` : it is Hermitian.
- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_complexMk` : its value on the classes
  of two complex polarization vectors.
- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_baseChange_transport` : Lorentz
  transformations preserve it.
- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_complexLittleGroupRep` : the little
  group acts by isometries.
- `Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm_complexMk_self` : the Hermitian
  Minkowski square of the class of a complex polarization vector is the sum of the Minkowski
  squares of its real and imaginary parts.
- `Lorentz.Vector.PolarizationSpace.re_hermitianMinkowskiForm_self_nonpos` and
  `Lorentz.Vector.PolarizationSpace.re_hermitianMinkowskiForm_self_neg` : for a nonzero
  four-momentum that is not spacelike, minus the Hermitian Minkowski product is positive definite.

## iii. Table of contents

- A. The Hermitian Minkowski product
- B. Lorentz transformations
- C. Minus the Hermitian Minkowski product is positive definite

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, for the transversality condition and the gauge equivalence
  `ϕ ∼ ϕ + p ϵ` of massless vector fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Gupta–Bleuler formalism, section Overview, for the zero-norm states
  being the gauge modes and the positive definite form once they are removed.
  <https://en.wikipedia.org/wiki/Gupta%E2%80%93Bleuler_formalism#Overview>.
  [ref: wikipedia_gupta_bleuler]

-/

@[expose] public section

namespace Lorentz.Vector.PolarizationSpace

open MatrixGroups SL2C TensorProduct

variable {d : ℕ} {k p : Vector d}

/-!

## A. The Hermitian Minkowski product

-/

/-- The Hermitian Minkowski product of two complex polarizations of a vector field with
four-momentum `k`. It is conjugate-linear in the first polarization and linear in the second. On
real polarizations it is their Minkowski product. -/
noncomputable def hermitianMinkowskiForm (k : Vector d) :
    ℂ ⊗[ℝ] PolarizationSpace k →ₗ⋆[ℂ] ℂ ⊗[ℝ] PolarizationSpace k →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y => LinearMap.BilinForm.baseChange ℂ (minkowskiForm k)
      (Complex.conjAe.toLinearMap.rTensor _ x) y)
    (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
    (fun a x y => by
      induction x using TensorProduct.inductionOn with
      | tmul b z =>
        rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply,
          AlgEquiv.toLinearMap_apply, smul_eq_mul, map_mul, ← smul_eq_mul, ← smul_tmul', map_smul,
          LinearMap.smul_apply]
        rfl
      | add x x' hx hx' =>
        rw [_root_.smul_add, map_add, map_add, LinearMap.add_apply, hx, hx', map_add, map_add,
          LinearMap.add_apply, _root_.smul_add])
    (fun x y y' => map_add _ _ _)
    (fun a x y => map_smul _ _ _)

lemma hermitianMinkowskiForm_apply (x y : ℂ ⊗[ℝ] PolarizationSpace k) :
    hermitianMinkowskiForm k x y =
      LinearMap.BilinForm.baseChange ℂ (minkowskiForm k)
        (Complex.conjAe.toLinearMap.rTensor _ x) y :=
  rfl

/-- The Hermitian Minkowski product of two real polarizations with complex coefficients is their
Minkowski product times the complex conjugate of the first coefficient and the second
coefficient. -/
@[simp]
lemma hermitianMinkowskiForm_tmul (a b : ℂ) (x y : PolarizationSpace k) :
    hermitianMinkowskiForm k (a ⊗ₜ x) (b ⊗ₜ y) = star a * b * minkowskiForm k x y := by
  rw [hermitianMinkowskiForm_apply, LinearMap.rTensor_tmul, LinearMap.BilinForm.baseChange_tmul,
    Complex.real_smul, AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, mul_comm,
    Complex.star_def]

/-- The Hermitian Minkowski product of two complex polarizations is the complex conjugate of the
product taken in the opposite order. -/
lemma star_hermitianMinkowskiForm (x y : ℂ ⊗[ℝ] PolarizationSpace k) :
    star (hermitianMinkowskiForm k x y) = hermitianMinkowskiForm k y x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      rw [hermitianMinkowskiForm_tmul, hermitianMinkowskiForm_tmul, star_mul', star_mul',
        star_star, minkowskiForm_comm, Complex.star_def, Complex.conj_ofReal]
      ring
    | add y y' hy hy' =>
      rw [map_add, map_add, LinearMap.add_apply, star_add, hy, hy']
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, star_add, hx, hx', map_add]

/-- The Hermitian Minkowski product of complex polarizations is a Hermitian form. -/
lemma isSymm_hermitianMinkowskiForm : (hermitianMinkowskiForm k).IsSymm :=
  LinearMap.isSymm_def.mpr fun x y => star_hermitianMinkowskiForm x y

/-- The Hermitian Minkowski product of the gauge equivalence classes of two complex polarization
vectors is the Minkowski product of their components, with the components of the first complex
conjugated. -/
lemma hermitianMinkowskiForm_complexMk {v w : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0)
    (hw : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * w μ = 0) :
    hermitianMinkowskiForm k (complexMk k v hv) (complexMk k w hw) =
      ∑ μ, (minkowskiMatrix μ μ : ℂ) * star (v μ) * w μ := by
  simp only [complexMk_eq, map_add, LinearMap.add_apply, hermitianMinkowskiForm_tmul,
    minkowskiForm_mk, minkowskiProduct_toCoord_minkowskiMatrix]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_rhs => rw [← Complex.re_add_im (v μ), ← Complex.re_add_im (w μ)]
  simp only [star_one, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-!

## B. Lorentz transformations

-/

/-- A Lorentz transformation taking the four-momentum `k` to `p` carries the Hermitian Minkowski
product of two complex polarizations at `k` to that of the transported polarizations at `p`. -/
@[simp]
lemma hermitianMinkowskiForm_baseChange_transport {Λ : LorentzGroup d} (h : Λ • k = p)
    (x y : ℂ ⊗[ℝ] PolarizationSpace k) :
    hermitianMinkowskiForm p ((transport h).baseChange ℂ x) ((transport h).baseChange ℂ y) =
      hermitianMinkowskiForm k x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hermitianMinkowskiForm_tmul,
        hermitianMinkowskiForm_tmul, minkowskiForm_transport]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, hx, hx', map_add,
      LinearMap.add_apply]

/-- The little group of a four-momentum acts on its complex polarizations by isometries of their
Hermitian Minkowski product. -/
@[simp]
lemma hermitianMinkowskiForm_complexLittleGroupRep {v : Vector 3}
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) v).comap toRestrictedLorentzGroup)
    (x y : ℂ ⊗[ℝ] PolarizationSpace v) :
    hermitianMinkowskiForm v (complexLittleGroupRep v B x) (complexLittleGroupRep v B y) =
      hermitianMinkowskiForm v x y := by
  rw [complexLittleGroupRep_apply, ← transport_eq_littleGroupRep,
    hermitianMinkowskiForm_baseChange_transport]

/-- The Lorentz transformation with lift `A`, carrying the complex polarizations at the
four-momentum `v` to those at the transformed momentum, preserves their Hermitian Minkowski
product. -/
@[simp]
lemma hermitianMinkowskiForm_complexTransport (A : SL(2, ℂ)) {v : Vector 3}
    (x y : ℂ ⊗[ℝ] PolarizationSpace v) :
    hermitianMinkowskiForm (toLorentzGroup A • v) (complexTransport A v x)
      (complexTransport A v y) = hermitianMinkowskiForm v x y :=
  hermitianMinkowskiForm_baseChange_transport (rfl : toLorentzGroup A • v = _) x y

/-!

## C. Minus the Hermitian Minkowski product is positive definite

-/

/-- The Hermitian Minkowski square of the gauge equivalence class of a complex polarization vector
is the sum of the Minkowski squares of its real and imaginary parts. -/
lemma hermitianMinkowskiForm_complexMk_self {v : Fin 1 ⊕ Fin d → ℂ}
    (hv : ∑ μ, ((minkowskiMatrix μ μ * k μ : ℝ) : ℂ) * v μ = 0) :
    hermitianMinkowskiForm k (complexMk k v hv) (complexMk k v hv) =
      ((⟪(⟨fun μ => (v μ).re⟩ : Vector d), ⟨fun μ => (v μ).re⟩⟫ₘ +
        ⟪(⟨fun μ => (v μ).im⟩ : Vector d), ⟨fun μ => (v μ).im⟩⟫ₘ : ℝ) : ℂ) := by
  simp only [complexMk_eq, map_add, LinearMap.add_apply, hermitianMinkowskiForm_tmul,
    minkowskiForm_mk, minkowskiProduct_symm (⟨fun μ => (v μ).im⟩ : Vector d)]
  push_cast
  simp only [star_one, Complex.star_def, Complex.conj_I]
  linear_combination (norm := ring_nf) -(⟪(⟨fun μ => (v μ).im⟩ : Vector d),
    ⟨fun μ => (v μ).im⟩⟫ₘ : ℂ) * Complex.I_sq

/-- The Hermitian Minkowski square of a complex polarization is a real number. -/
lemma im_hermitianMinkowskiForm_self (x : ℂ ⊗[ℝ] PolarizationSpace k) :
    (hermitianMinkowskiForm k x x).im = 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_complexMk_eq x
  rw [hermitianMinkowskiForm_complexMk_self, Complex.ofReal_im]

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, no
complex polarization has Hermitian Minkowski square with positive real part. -/
lemma re_hermitianMinkowskiForm_self_nonpos (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    (x : ℂ ⊗[ℝ] PolarizationSpace k) : (hermitianMinkowskiForm k x x).re ≤ 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_complexMk_eq x
  rw [hermitianMinkowskiForm_complexMk_self, Complex.ofReal_re]
  exact add_nonpos
    (minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero hk0 hk
      (minkowskiProduct_re_eq_zero hv))
    (minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero hk0 hk
      (minkowskiProduct_im_eq_zero hv))

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, only
the zero complex polarization has Hermitian Minkowski square zero. -/
lemma hermitianMinkowskiForm_self_eq_zero_iff (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    (x : ℂ ⊗[ℝ] PolarizationSpace k) : hermitianMinkowskiForm k x x = 0 ↔ x = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩
  obtain ⟨v, hv, rfl⟩ := exists_complexMk_eq x
  rw [hermitianMinkowskiForm_complexMk_self, Complex.ofReal_eq_zero] at h0
  have hre := minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero hk0 hk
    (minkowskiProduct_re_eq_zero hv)
  have him := minkowskiProduct_self_nonpos_of_minkowskiProduct_eq_zero hk0 hk
    (minkowskiProduct_im_eq_zero hv)
  have h1 := (minkowskiForm_self_eq_zero_iff hk0 hk (mk k _ (minkowskiProduct_re_eq_zero hv))).mp
    (by rw [minkowskiForm_mk]; linarith)
  have h2 := (minkowskiForm_self_eq_zero_iff hk0 hk (mk k _ (minkowskiProduct_im_eq_zero hv))).mp
    (by rw [minkowskiForm_mk]; linarith)
  rw [complexMk_eq, h1, h2, tmul_zero, tmul_zero, add_zero]

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle,
every nonzero complex polarization has Hermitian Minkowski square with negative real part. -/
lemma re_hermitianMinkowskiForm_self_neg (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    {x : ℂ ⊗[ℝ] PolarizationSpace k} (hx : x ≠ 0) : (hermitianMinkowskiForm k x x).re < 0 :=
  (re_hermitianMinkowskiForm_self_nonpos hk0 hk x).lt_of_ne fun h =>
    hx ((hermitianMinkowskiForm_self_eq_zero_iff hk0 hk x).mp
      (Complex.ext h (im_hermitianMinkowskiForm_self x)))

/-- For a nonzero four-momentum that is not spacelike, as for a massive or massless particle, only
the zero complex polarization is orthogonal to every complex polarization in the Hermitian
Minkowski product. -/
lemma eq_zero_of_forall_hermitianMinkowskiForm_eq_zero (hk0 : k ≠ 0) (hk : 0 ≤ ⟪k, k⟫ₘ)
    {x : ℂ ⊗[ℝ] PolarizationSpace k} (h : ∀ y, hermitianMinkowskiForm k x y = 0) : x = 0 :=
  (hermitianMinkowskiForm_self_eq_zero_iff hk0 hk x).mp (h x)

end Lorentz.Vector.PolarizationSpace
