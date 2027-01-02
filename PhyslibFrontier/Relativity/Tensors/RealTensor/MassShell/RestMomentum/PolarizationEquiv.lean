/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneRep.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.ComplexLittleGroupRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.HermitianMinkowskiForm
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.MinkowskiForm
/-!

# The polarizations of a massive vector particle at rest

## i. Overview

A massive vector field, the Proca field, describes particles of spin one such as the `W` and `Z`
bosons. A plane wave of it with four-momentum `k` has a polarization `ε`. The field equations
force the Lorenz condition `⟪k, ε⟫ₘ = 0`. The complex polarizations form the space
`ℂ ⊗[ℝ] Lorentz.Vector.PolarizationSpace k`. The lifted little group of `k` acts on them by
`Lorentz.Vector.PolarizationSpace.complexLittleGroupRep k`.

Take a particle of nonzero mass `m` at rest, with four-momentum `restMomentum c m`. Here `c` is
the speed of light. A real polarization at rest is then the same as a real spatial vector
(`Lorentz.Vector.bijective_lift_spatialCLM_restMomentum`). A complex polarization at rest is
therefore a complex spatial vector, an element of `ℂ³`.

In this module we make this precise with the equivalence `Lorentz.Vector.polarizationEquiv`. It
sends the polarization `ε` with the complex coefficient `a` to `a` times the spatial part of `ε`,
a vector of `EuclideanSpace ℂ (Fin 3)`. The lifted little group acts on such vectors by the
spin-one representation `Lorentz.Vector.spinOneRepresentation`. It rotates them by the spatial
rotation that the Lorentz transformation of each lifted little-group element performs. On
polarizations it acts by that Lorentz transformation, which at rest is the same rotation. So the
equivalence intertwines the two actions. The polarizations of the Proca field at rest therefore
carry exactly the spin-one representation.

The polarization along the spatial axis `i` becomes the unit vector `EuclideanSpace.single i 1`.
Write `e_x` and `e_y` for the unit four-vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)` along
the x and y axes. The circular polarization `e_x + s I e_y`, with the sign `s = ± 1` and the
imaginary unit `I`, becomes `![1, s I, 0]`. This vector has spin component `J_z = s`
(`Lorentz.Vector.spinOneRepresentation_rotationAxis_two_toLp`). The polarization along the
z axis has `J_z = 0` (`Lorentz.Vector.spinOneRepresentation_rotationAxis_two_single_two`).

The spin-one states carry the inner product of `EuclideanSpace ℂ (Fin 3)`. For real polarizations
at rest it is minus their Minkowski product, `Lorentz.Vector.PolarizationSpace.minkowskiForm`. For
complex polarizations at rest it is minus their Hermitian Minkowski product,
`Lorentz.Vector.PolarizationSpace.hermitianMinkowskiForm`. So minus the Hermitian Minkowski product
of polarizations is the inner product of the spin-one states.

## ii. Key results

- `Lorentz.Vector.polarizationEquiv` : the complex polarizations of a massive vector particle at
  rest carry the spin-one representation.
- `Lorentz.Vector.polarizationEquiv_tmul_mk` : a polarization with a complex coefficient is sent
  to that coefficient times its spatial part.
- `Lorentz.Vector.polarizationEquiv_tmul_mk_basis_inr` : the polarization along a spatial axis is
  sent to the unit vector along that axis.
- `Lorentz.Vector.polarizationEquiv_symm_apply` : the polarization of a complex spatial vector.
- `Lorentz.Vector.polarizationEquiv_one_tmul_mk_add_tmul_mk` : the circular polarizations are sent
  to the circular vectors of spin component `± 1` along the z axis.
- `Lorentz.Vector.inner_polarizationEquiv_one_tmul` : the inner product of the spin-one states of
  two real polarizations at rest is minus their Minkowski product.
- `Lorentz.Vector.inner_polarizationEquiv` : the inner product of the spin-one states of two
  complex polarizations at rest is minus their Hermitian Minkowski product.

## iii. Table of contents

- A. The equivalence
- B. Polarizations along the axes and circular polarizations
- C. The inner product

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (the spin-one representation of the massive little group
  of spatial rotations).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.2, for the transversality condition of massive fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Proca action, section Equation, the Lorenz condition of a massive vector field as a
  consequence of its field equations. <https://en.wikipedia.org/wiki/Proca_action#Equation>.
  [ref: wikipedia_proca_action]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open TensorProduct PolarizationSpace

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The equivalence

-/

/-- For a particle of nonzero mass `m` at rest, the complex polarizations of a massive vector field
carry the spin-one representation. Here `c` is the speed of light. A polarization satisfying the
Lorenz condition at rest has no time component. So it is given by its spatial part. The
equivalence sends the polarization `ε` with the complex coefficient `a` to `a` times the spatial
part of `ε`. -/
def polarizationEquiv (c : SpeedOfLight) (hm : m ≠ 0) :
    (complexLittleGroupRep (restMomentum c m)).Equiv (spinOneRepresentation c hm) :=
  Representation.Equiv.mk
    ((LinearEquiv.baseChange ℝ ℂ _ _
      ((LinearEquiv.ofBijective _ (bijective_lift_spatialCLM_restMomentum (c := c) hm)).trans
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)))).trans
      ((piScalarRight ℝ ℂ ℂ (Fin 3)).trans (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).symm))
    fun A => TensorProduct.AlgebraTensorModule.ext fun a x => by
      obtain ⟨ε, hε, rfl⟩ := exists_mk_eq x
      have h (v : Vector 3) : (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).symm
          (fun j => ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (spatialCLM 3 v)) j • a) =
          a • WithLp.toLp 2 fun i => (v.spatialPart i : ℂ) := by
        ext i
        simp [Complex.real_smul, mul_comm, spatialCLM_apply_eq_spatialPart]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.baseChange_tmul, complexLittleGroupRep_tmul, littleGroupRep_mk,
        piScalarRight_apply, piScalarRightHom_tmul]
      exact (h _).trans ((congrArg (a • ·)
        (spinOneRepresentation_toLp_ofReal_spatialPart hm A ε).symm).trans
        ((map_smul _ a _).symm.trans (congrArg _ (h ε).symm)))

/-- For a nonzero mass, the polarization `ε` at rest with the complex coefficient `a` is sent to
`a` times the spatial part of `ε`. -/
lemma polarizationEquiv_tmul_mk (hm : m ≠ 0) (a : ℂ) {ε : Vector 3}
    (hε : ⟪restMomentum c m, ε⟫ₘ = 0) :
    polarizationEquiv c hm (a ⊗ₜ PolarizationSpace.mk _ ε hε) =
      a • WithLp.toLp 2 fun i => (ε.spatialPart i : ℂ) := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  exact Complex.real_smul

/-!

## B. Polarizations along the axes and circular polarizations

-/

/-- For a nonzero mass, the polarization at rest along the spatial axis `i`, with the complex
coefficient `a`, is sent to `a` times the unit vector along that axis. -/
lemma polarizationEquiv_tmul_mk_basis_inr (hm : m ≠ 0) (a : ℂ) (i : Fin 3) :
    polarizationEquiv c hm (a ⊗ₜ PolarizationSpace.mk _ (basis (Sum.inr i))
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (timeComponent_basis_sum_inr i))) =
      a • EuclideanSpace.single i 1 := by
  rw [polarizationEquiv_tmul_mk]
  congr 1
  ext j
  simp [eq_comm, apply_ite]

/-- For a nonzero mass, the complex spatial vector `v` comes from the polarization at rest that
has the component `v i` along each spatial axis `i`. -/
lemma polarizationEquiv_symm_apply (hm : m ≠ 0) (v : EuclideanSpace ℂ (Fin 3)) :
    (polarizationEquiv c hm).symm v = ∑ i, v i ⊗ₜ PolarizationSpace.mk _ (basis (Sum.inr i))
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (timeComponent_basis_sum_inr i)) := by
  have h : polarizationEquiv c hm (∑ i, v i ⊗ₜ PolarizationSpace.mk _ (basis (Sum.inr i))
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (timeComponent_basis_sum_inr i))) =
      v := by
    simp only [map_sum, polarizationEquiv_tmul_mk_basis_inr]
    ext j
    simp [Pi.single_apply]
  exact (congrArg (polarizationEquiv c hm).symm h).symm.trans
    (Representation.Equiv.symm_apply_apply _ _)

/-- For a nonzero mass, the circular polarization at rest with coefficient `1` along the x axis
and `s I` along the y axis is sent to the vector `![1, s I, 0]`. This vector has spin component
`J_z = s` along the z axis. Here `s = ± 1` is a sign and `I` is the imaginary unit. -/
lemma polarizationEquiv_one_tmul_mk_add_tmul_mk (hm : m ≠ 0) (s : ℤˣ) :
    polarizationEquiv c hm (1 ⊗ₜ PolarizationSpace.mk _ (basis (Sum.inr 0))
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (timeComponent_basis_sum_inr 0)) +
      (s * Complex.I) ⊗ₜ PolarizationSpace.mk _ (basis (Sum.inr 1))
      ((minkowskiProduct_restMomentum_eq_zero_iff hm _).2 (timeComponent_basis_sum_inr 1))) =
      WithLp.toLp 2 ![1, s * Complex.I, 0] := by
  rw [map_add, polarizationEquiv_tmul_mk_basis_inr, polarizationEquiv_tmul_mk_basis_inr]
  ext j
  fin_cases j <;> simp

/-!

## C. The inner product

-/

/-- For a nonzero mass, the inner product of the spin-one states of two real polarizations at rest
is minus their Minkowski product. -/
lemma inner_polarizationEquiv_one_tmul (hm : m ≠ 0) (x y : PolarizationSpace (restMomentum c m)) :
    inner ℂ (polarizationEquiv c hm (1 ⊗ₜ x)) (polarizationEquiv c hm (1 ⊗ₜ y)) =
      -(minkowskiForm _ x y : ℂ) := by
  obtain ⟨ε, hε, rfl⟩ := PolarizationSpace.exists_mk_eq x
  obtain ⟨η, hη, rfl⟩ := PolarizationSpace.exists_mk_eq y
  rw [polarizationEquiv_tmul_mk, polarizationEquiv_tmul_mk, one_smul, one_smul, minkowskiForm_mk,
    minkowskiProduct_eq_timeComponent_spatialPart,
    (minkowskiProduct_restMomentum_eq_zero_iff hm _).1 hε, zero_mul, zero_sub]
  simp [PiLp.inner_apply, mul_comm]

/-- For a nonzero mass, the inner product of the spin-one states of two complex polarizations at
rest is minus their Hermitian Minkowski product. -/
lemma inner_polarizationEquiv (hm : m ≠ 0) (x y : ℂ ⊗[ℝ] PolarizationSpace (restMomentum c m)) :
    inner ℂ (polarizationEquiv c hm x) (polarizationEquiv c hm y) =
      -PolarizationSpace.hermitianMinkowskiForm _ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      have ha : a ⊗ₜ[ℝ] u = a • ((1 : ℂ) ⊗ₜ[ℝ] u) := by rw [smul_tmul', smul_eq_mul, mul_one]
      have hb : b ⊗ₜ[ℝ] w = b • ((1 : ℂ) ⊗ₜ[ℝ] w) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [PolarizationSpace.hermitianMinkowskiForm_tmul, ha, hb, map_smul, map_smul,
        inner_smul_left, inner_smul_right, inner_polarizationEquiv_one_tmul, Complex.star_def]
      ring
    | add y y' hy hy' => rw [map_add, inner_add_right, hy, hy', map_add, neg_add]
  | add x x' hx hx' =>
    rw [map_add, inner_add_left, hx, hx', map_add, LinearMap.add_apply, neg_add]

end Vector

end Lorentz
