/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.PolarizationRepresentationEquiv
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.PolarizationEquiv
/-!

# Massive spin one as covariant polarization wave functions

## i. Overview

In Wigner's classification a massive particle of spin one, such as a `W` or `Z` boson, is
described by wave functions on the positive-energy mass shell. Their values are spin states at
rest, vectors of `ℂ³`. A Poincaré transformation turns them by the Wigner rotation through the
spin-one representation `Lorentz.Vector.spinOneRepresentation`. This is the induced
representation `Lorentz.ISL2C.inducedRepresentation` of that spin representation. The Wigner
rotation is the rotation that a Poincaré transformation induces at a momentum.

In quantum field theory the same particle is described by a massive vector field, the Proca field.
Its covariant wave function gives at each four-momentum `k` of the orbit a complex polarization at
`k`, a four-vector obeying the Lorenz condition. A Poincaré transformation carries it along
directly. This is `Lorentz.ISL2C.polarizationRepresentation`.

This module joins the two descriptions for a nonzero mass `m`. At rest a spin state is a complex
spatial vector, which `Lorentz.Vector.polarizationEquiv` turns into a polarization at rest. The
standard Lorentz transformation `L k` carries it to `k`. The resulting equivalence,
`Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv`, commutes with Poincaré transformations.
The spin component along the spatial axis `i` becomes the coefficient of the boosted unit vector
`toLorentzGroup (L k) • basis (Sum.inr i)`. The covariant wave function does not depend on the
choice of the standard transformations.

The Hermitian Minkowski product of the covariant wave functions of two states at a momentum is
minus the inner product of their spin states there. So the Lorentz-invariant product of the
polarizations is, up to sign, the inner product of Wigner's spin states. Integrated over the mass
shell, it gives minus the inner product of the square-integrable states.

## ii. Key results

- `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv` : the induced representation of massive
  spin one is equivalent to the covariant polarization wave functions on the mass shell.
- `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv_apply` : each spin component becomes the
  coefficient of a boosted unit polarization vector.
- `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv_inducedRepresentation` : the equivalence
  commutes with Poincaré transformations.
- `Lorentz.ISL2C.inducedRepresentationEquiv_trans_spinOnePolarizationRepresentationEquiv` : the
  covariant wave function does not depend on the choice of standard transformations.
- `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv_apply_of_apply_eq_single` : a spin state
  along a spatial axis becomes the boosted polarization along that axis.
- `Lorentz.ISL2C.spinOnePolarizationRepresentationEquiv_apply_of_apply_eq_toLp` : a spin state of
  spin component `± 1` along the z axis becomes a boosted circular polarization.
- `Lorentz.ISL2C.hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply` : the
  Hermitian Minkowski product of two covariant wave functions is minus the inner product of their
  spin states.
- `Lorentz.ISL2C.neg_re_hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply_self` :
  minus the Hermitian Minkowski square is the squared norm of the spin state.
- `Lorentz.ISL2C.integral_hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply` :
  for square-integrable states, its integral over the mass shell is minus their inner product.

## iii. Table of contents

- A. The equivalence
- B. Independence of the choice of standard transformations
- C. Spin states along the axes and circular polarizations
- D. The Hermitian Minkowski product

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (the spin-one representation of the massive little group
  of spatial rotations).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.2, for the transversality condition of massive fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS2>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup TensorProduct
open Lorentz.Vector (restMomentum spinOneRepresentation polarizationEquiv
  polarizationEquiv_symm_apply)
open Lorentz.Vector.PolarizationSpace (transport transport_mk baseChange_transport_apply_of_eq_one)

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The equivalence

-/

/-- The equivalence between Wigner's induced wave functions of a massive particle of spin one and
the covariant polarization wave functions on its mass shell. Here `ℏ` is the reduced Planck
constant, `m` the nonzero mass and `L` the standard Lorentz transformations from the rest momentum,
with `c` the speed of light. The spin state at each momentum `k` is turned into a polarization at
rest, which `L k` then carries to `k`. -/
noncomputable def spinOnePolarizationRepresentationEquiv (ℏ : ℝ)
    (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) (hm : m ≠ 0) :
    (inducedRepresentation ℏ L (spinOneRepresentation c hm)).Equiv
      (polarizationRepresentation ℏ (restMomentum c m : Vector 3)) :=
  (inducedRepresentationCongr ℏ L (polarizationEquiv c hm).symm).trans
    (polarizationRepresentationEquiv ℏ L)

variable (ℏ : ℝ) (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) (hm : m ≠ 0)

lemma spinOnePolarizationRepresentationEquiv_eq_trans :
    spinOnePolarizationRepresentationEquiv ℏ L hm =
      (inducedRepresentationCongr ℏ L (polarizationEquiv c hm).symm).trans
        (polarizationRepresentationEquiv ℏ L) := rfl

/-- The covariant wave function of a massive spin-one particle at a momentum has, for each spatial
axis, the spin component along that axis as the coefficient of the unit vector along that axis
carried to the momentum by the standard Lorentz transformation. -/
lemma spinOnePolarizationRepresentationEquiv_apply
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    spinOnePolarizationRepresentationEquiv ℏ L hm ψ k =
      ∑ i, ψ k i ⊗ₜ Lorentz.Vector.PolarizationSpace.mk (k : Vector 3)
        (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr i))
        (L.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero k.2 i) := by
  rw [spinOnePolarizationRepresentationEquiv_eq_trans, Representation.Equiv.trans_apply,
    polarizationRepresentationEquiv_apply, inducedRepresentationCongr_apply,
    polarizationEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.baseChange_tmul, transport_mk]

/-- The induced wave function of a massive spin-one particle at a momentum is the covariant
polarization there, carried back to rest and read as a complex spatial vector. -/
lemma spinOnePolarizationRepresentationEquiv_symm_apply
    (ψ : (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) →
      ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace (k : Vector 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    (spinOnePolarizationRepresentationEquiv ℏ L hm).symm ψ k =
      polarizationEquiv c hm ((transport (inv_smul_eq_iff.mpr
        (L.toLorentzGroup_smul_eq k.2).symm)).baseChange ℂ (ψ k)) := rfl

/-- Turning the spin states of a massive spin-one particle into a covariant polarization wave
function commutes with Poincaré transformations. -/
lemma spinOnePolarizationRepresentationEquiv_inducedRepresentation (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)) :
    spinOnePolarizationRepresentationEquiv ℏ L hm
        (inducedRepresentation ℏ L (spinOneRepresentation c hm) g ψ) =
      polarizationRepresentation ℏ _ g (spinOnePolarizationRepresentationEquiv ℏ L hm ψ) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (spinOnePolarizationRepresentationEquiv ℏ L hm).toIntertwiningMap g ψ

/-- If the standard Lorentz transformation at rest is the identity, then at rest the covariant
wave function of a massive spin-one particle is its spin state read as a polarization. -/
lemma spinOnePolarizationRepresentationEquiv_apply_of_apply_eq_one
    (hL : L (restMomentum c m : Vector 3) = 1)
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3)) :
    spinOnePolarizationRepresentationEquiv ℏ L hm ψ
        ⟨restMomentum c m, MulAction.mem_orbit_self _⟩ =
      (polarizationEquiv c hm).symm (ψ ⟨restMomentum c m, MulAction.mem_orbit_self _⟩) := by
  rw [spinOnePolarizationRepresentationEquiv_eq_trans, Representation.Equiv.trans_apply,
    polarizationRepresentationEquiv_apply, inducedRepresentationCongr_apply]
  exact baseChange_transport_apply_of_eq_one (by rw [hL, map_one]) _ _

/-!

## B. Independence of the choice of standard transformations

-/

/-- The covariant wave function of a massive spin-one particle does not depend on the choice of
standard Lorentz transformations used to define its spin states. -/
lemma inducedRepresentationEquiv_trans_spinOnePolarizationRepresentationEquiv
    (L' : StandardLorentzTransformation (restMomentum c m : Vector 3)) :
    (inducedRepresentationEquiv ℏ L (spinOneRepresentation c hm) L').trans
      (spinOnePolarizationRepresentationEquiv ℏ L' hm) =
      spinOnePolarizationRepresentationEquiv ℏ L hm :=
  inducedRepresentationEquiv_trans_inducedRepresentationCongr_trans_polarizationRepresentationEquiv
    ℏ L (polarizationEquiv c hm).symm L'

/-!

## C. Spin states along the axes and circular polarizations

-/

/-- A massive spin-one particle whose spin state at a momentum points along a spatial axis has
there the polarization along that axis, carried to the momentum by the standard Lorentz
transformation. -/
lemma spinOnePolarizationRepresentationEquiv_apply_of_apply_eq_single
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (a : ℂ) (j : Fin 3)
    (hψ : ψ k = a • EuclideanSpace.single j 1) :
    spinOnePolarizationRepresentationEquiv ℏ L hm ψ k =
      a ⊗ₜ Lorentz.Vector.PolarizationSpace.mk (k : Vector 3)
        (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr j))
        (L.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero k.2 j) := by
  rw [spinOnePolarizationRepresentationEquiv_apply, hψ, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- A massive spin-one particle whose spin state at a momentum has spin component `s = ± 1` along
the z axis is circularly polarized there. -/
lemma spinOnePolarizationRepresentationEquiv_apply_of_apply_eq_toLp
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) (s : ℤˣ)
    (hψ : ψ k = WithLp.toLp 2 ![1, s * Complex.I, 0]) :
    spinOnePolarizationRepresentationEquiv ℏ L hm ψ k =
      1 ⊗ₜ Lorentz.Vector.PolarizationSpace.mk (k : Vector 3)
        (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr 0))
        (L.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero k.2 0) +
      (s * Complex.I) ⊗ₜ Lorentz.Vector.PolarizationSpace.mk (k : Vector 3)
        (toLorentzGroup (L k) • Lorentz.Vector.basis (Sum.inr 1))
        (L.minkowskiProduct_toLorentzGroup_smul_basis_inr_eq_zero k.2 1) := by
  rw [spinOnePolarizationRepresentationEquiv_apply, hψ, Fin.sum_univ_three]
  simp

/-!

## D. The Hermitian Minkowski product

-/

open Lorentz.Vector.PolarizationSpace (hermitianMinkowskiForm)

/-- The Hermitian Minkowski product of the covariant wave functions of two massive spin-one states
at a momentum is minus the inner product of their spin states there. -/
lemma hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply
    (ψ ψ' : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    hermitianMinkowskiForm (k : Vector 3) (spinOnePolarizationRepresentationEquiv ℏ L hm ψ k)
        (spinOnePolarizationRepresentationEquiv ℏ L hm ψ' k) = -inner ℂ (ψ k) (ψ' k) := by
  rw [spinOnePolarizationRepresentationEquiv_eq_trans, Representation.Equiv.trans_apply,
    Representation.Equiv.trans_apply, hermitianMinkowskiForm_polarizationRepresentationEquiv_apply,
    inducedRepresentationCongr_apply, inducedRepresentationCongr_apply, eq_neg_iff_add_eq_zero,
    ← neg_eq_iff_add_eq_zero, ← Lorentz.Vector.inner_polarizationEquiv hm]
  simp

/-- Minus the Hermitian Minkowski square of the covariant wave function of a massive spin-one
state at a momentum is the squared norm of its spin state there. -/
lemma neg_re_hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply_self
    (ψ : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) → EuclideanSpace ℂ (Fin 3))
    (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) :
    -(hermitianMinkowskiForm (k : Vector 3) (spinOnePolarizationRepresentationEquiv ℏ L hm ψ k)
        (spinOnePolarizationRepresentationEquiv ℏ L hm ψ k)).re = ‖ψ k‖ ^ 2 := by
  rw [hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply, Complex.neg_re, neg_neg,
    inner_self_eq_norm_sq_to_K]
  norm_cast

open MeasureTheory in
/-- The inner product of two square-integrable massive spin-one states is minus the integral over
the mass shell of the Hermitian Minkowski product of their covariant wave functions. -/
lemma integral_hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply
    (μ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
    (f f' : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) :
    ∫ k, hermitianMinkowskiForm (k : Vector 3) (spinOnePolarizationRepresentationEquiv ℏ L hm f k)
        (spinOnePolarizationRepresentationEquiv ℏ L hm f' k) ∂μ = -inner ℂ f f' := by
  simp only [hermitianMinkowskiForm_spinOnePolarizationRepresentationEquiv_apply, integral_neg,
    L2.inner_def]

end Lorentz.ISL2C
