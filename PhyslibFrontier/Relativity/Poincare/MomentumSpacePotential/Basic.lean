/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import PhyslibFrontier.Relativity.Poincare.PhotonPolarizationRepresentationEquiv
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.Representation
/-!

# The momentum-space potential of a photon wave function

## i. Overview

A photon of definite helicity has a complex wave function `ψ` on the orbit of the reference
momentum `masslessMomentum c E 2`, of a photon of energy `E` moving along the z axis. Here `c` is
the speed of light. Write `e_x`, `e_y` for the spatial basis vectors `basis (Sum.inr 0)`,
`basis (Sum.inr 1)`, and `I` for the imaginary unit. The standard Lorentz transformation `L k` is
an element of `SL(2, ℂ)`. Its Lorentz transformation `Λ = toLorentzGroup (L k)` carries the
reference momentum to the momentum `k`. Here `s = ± 1` is the helicity sign. For each spacetime
index `μ`, the component `μ` of the momentum-space potential at `k` is
`ψ k * ((Λ • e_x) μ + s * I * (Λ • e_y) μ)`. It is the amplitude of the plane wave of momentum `k`
in the electromagnetic potential. It is complex-linear in the wave function. It satisfies the
Lorenz condition at `k`. It vanishes at `k` exactly when the wave function vanishes at `k`, and so
does the momentum-space field strength defined below.

A Lorentz transformation acts on the wave function through the induced representation of the
helicity representation with label `-2 s`. The momentum-space potential then transforms as a
four-vector, up to a multiple of the momentum. Such a multiple is a gauge mode. For the spacetime
indices `μ` and `ν`, the momentum-space field strength at `k` is `k μ` times the component `ν` of
the momentum-space potential minus `k ν` times its component `μ`. The gauge mode drops out of it,
so it transforms as a tensor. At each momentum, the Lorentz transformation induces an element of
the little group of the reference momentum, the Wigner element (`Lorentz.ISL2C.wignerElement`).
It is the analogue of the Wigner rotation of a massive particle. It is a null rotation times an
axial rotation, a lifted rotation about the z axis. The gauge mode comes from the null rotation.
When the Wigner element is an axial rotation, it only turns the polarization. Then there is no
gauge mode, and the momentum-space potential transforms exactly as a four-vector.

The class of the momentum-space potential at `k`, in the complex polarizations at `k`, does not
see gauge modes (`Lorentz.Vector.PolarizationSpace.complexMk`). It is the wave function times the
circular polarization with sign `s` carried to `k` by `L k`. A photon with a wave function for each
of the two helicities has the sum of the two momentum-space potentials. Its class at each momentum
is the covariant polarization wave function `Lorentz.ISL2C.photonPolarizationRepresentationEquiv`.
So, up to gauge modes, the momentum-space potential is the covariant wave function of the photon.
Under a Poincaré transformation the gauge mode drops out of the class, which transforms exactly
as a covariant polarization wave function.

The circular polarizations of the two helicities at each momentum are orthogonal in the Hermitian
Minkowski product, each with square `-2`. So the Minkowski product of the momentum-space
potentials of two wave functions of the same helicity, with the first conjugated, is minus twice
the product of the wave functions, with the first conjugated. For opposite helicities it is zero.

## ii. Key results

- `Lorentz.ISL2C.momentumSpacePotential` : the momentum-space potential of a photon wave function.
- `Lorentz.ISL2C.momentumSpacePotential_add` : it is additive in the wave function.
- `Lorentz.ISL2C.momentumSpacePotential_smul` : it commutes with complex multiples of the wave
  function.
- `Lorentz.ISL2C.forall_momentumSpacePotential_eq_zero_iff` : it vanishes at a momentum exactly
  where the wave function does.
- `Lorentz.ISL2C.forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff` : so does the
  momentum-space field strength.
- `Lorentz.ISL2C.sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero` : it satisfies the
  Lorenz condition.
- `Lorentz.ISL2C.sum_lorentzGroup_mul_momentumSpacePotential` : a Lorentz transformation of the
  momentum-space potential transforms the complex polarization.
- `Lorentz.ISL2C.exists_momentumSpacePotential_inducedRepresentation_ofSL2C_add_mul` : a Lorentz
  transformation transforms it as a four-vector, up to a gauge mode.
- `Lorentz.ISL2C.mul_momentumSpacePotential_inducedRepresentation_ofSL2C_sub_mul` : the
  momentum-space field strength transforms as a tensor.
- `Lorentz.ISL2C.momentumSpacePotential_inducedRepresentation_ofSL2C_of_wignerElement_eq` : with
  an axial rotation as Wigner element, it transforms exactly as a four-vector.
- `Lorentz.ISL2C.complexMk_momentumSpacePotential` : its class is the wave function times the
  circular polarization carried by the standard Lorentz transformation.
- `Lorentz.ISL2C.complexMk_momentumSpacePotential_add_momentumSpacePotential` : the classes of the
  potentials of the two helicity amplitudes add up to the covariant polarization wave function.
- `Lorentz.ISL2C.complexMk_momentumSpacePotential_inducedRepresentation` : under Poincaré
  transformations its class transforms as a covariant polarization wave function.
- `Lorentz.ISL2C.sum_minkowskiMatrix_mul_star_momentumSpacePotential_mul_momentumSpacePotential` :
  the Minkowski product of the potentials of two wave functions of the same helicity, with the
  first conjugated, is minus twice the product of the wave functions, with the first conjugated.
- `sum_minkowskiMatrix_mul_star_momentumSpacePotential_mul_momentumSpacePotential_neg` (in
  `Lorentz.ISL2C`) : the potentials of opposite helicities are orthogonal.

## iii. Table of contents

- A. The momentum-space potential
- B. The Lorenz condition
- C. Lorentz transformations
- D. The covariant polarization wave function
- E. The Minkowski square of the momentum-space potential

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the massless vector field. Its polarizations satisfy the Lorenz
  condition. A polarization is defined up to adding a multiple of the momentum `k`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The momentum-space potential

-/

/-- The momentum-space potential of the photon wave function `ψ` with helicity sign `s = ± 1`.
The wave function lives on the orbit of the reference momentum `masslessMomentum c E 2`, of a
photon of energy `E` moving along the z axis. Here `c` is the speed of light. Write `e_x` and
`e_y` for the spatial basis vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)`, and `I` for the
imaginary unit. Write `Λ` for `toLorentzGroup (L k)`, the Lorentz transformation of the standard
transformation `L k`. It carries the reference momentum to the momentum `k`. For each spacetime
index `μ`, the component `μ` of the potential at `k` is
`ψ k * ((Λ • e_x) μ + s * I * (Λ • e_y) μ)`. -/
noncomputable def momentumSpacePotential
    (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) : ℂ :=
  ψ k * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
    (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ)

variable (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)

/-- The momentum-space potential of the photon wave function `ψ` is the wave function times the
complex polarization at the momentum `k`. Here `L k` is the standard Lorentz transformation to
`k`, and `s = ± 1` the helicity sign. -/
lemma momentumSpacePotential_def
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) :
    momentumSpacePotential L s ψ k μ = ψ k * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
      (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ) := rfl

/-- The momentum-space potential of the sum of two photon wave functions `ψ` and `φ` is the sum of
their momentum-space potentials. -/
lemma momentumSpacePotential_add
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) :
    momentumSpacePotential L s (ψ + φ) k μ =
      momentumSpacePotential L s ψ k μ + momentumSpacePotential L s φ k μ := by
  rw [momentumSpacePotential_def, momentumSpacePotential_def, momentumSpacePotential_def,
    Pi.add_apply, add_mul]

/-- Multiplying the photon wave function `ψ` by the complex number `a` multiplies its
momentum-space potential by `a`. -/
lemma momentumSpacePotential_smul (a : ℂ)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) :
    momentumSpacePotential L s (a • ψ) k μ = a * momentumSpacePotential L s ψ k μ := by
  rw [momentumSpacePotential_def, momentumSpacePotential_def, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- The momentum-space potential of the difference of two photon wave functions `ψ` and `φ` is the
difference of their momentum-space potentials. -/
lemma momentumSpacePotential_sub
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) :
    momentumSpacePotential L s (ψ - φ) k μ =
      momentumSpacePotential L s ψ k μ - momentumSpacePotential L s φ k μ := by
  rw [momentumSpacePotential_def, momentumSpacePotential_def, momentumSpacePotential_def,
    Pi.sub_apply, sub_mul]

/-- The momentum-space potential of the photon wave function `ψ` vanishes at the momentum `k` if
and only if the wave function vanishes there. The complex polarization at `k` is never zero. -/
lemma forall_momentumSpacePotential_eq_zero_iff
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    (∀ μ, momentumSpacePotential L s ψ k μ = 0) ↔ ψ k = 0 := by
  refine ⟨fun h => ?_, fun h μ => by rw [momentumSpacePotential_def, h, zero_mul]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, (toLorentzGroup (L k) • basis (Sum.inr (0 : Fin 3))) μ ≠ 0 := by
    by_contra! h0
    have h1 := congrArg (· (Sum.inr (0 : Fin 3))) (MulAction.injective (toLorentzGroup (L k))
      ((ext_of_apply h0).trans (Lorentz.Vector.smul_zero _).symm))
    simp [basis_apply] at h1
  refine (mul_eq_zero.mp (h μ)).resolve_right fun h0 => hμ ?_
  simpa using congrArg Complex.re h0

/-- The momentum-space field strength of the photon wave function `ψ` vanishes at the momentum `k`
if and only if the wave function vanishes there. For the spacetime indices `μ` and `ν`, the
momentum-space field strength is `k μ` times the component `ν` of the momentum-space potential
minus `k ν` times its component `μ`. The complex polarization at `k` is not a pure gauge mode. This
needs a nonzero energy `E` of the reference momentum. -/
lemma forall_mul_momentumSpacePotential_sub_mul_eq_zero_iff (hE : E ≠ 0)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    (∀ μ ν, ((k : Vector 3) μ : ℂ) * momentumSpacePotential L s ψ k ν -
      ((k : Vector 3) ν : ℂ) * momentumSpacePotential L s ψ k μ = 0) ↔ ψ k = 0 := by
  refine ⟨fun h => ?_, fun h μ ν => by simp [momentumSpacePotential_def, h]⟩
  obtain ⟨μ, ν, hμν⟩ := L.exists_apply_mul_toLorentzGroup_smul_ne
    (masslessMomentum_ne_zero hE (2 : Fin 3)) (minkowskiProduct_masslessMomentum_self _)
    (minkowskiProduct_masslessMomentum_basis_inr_of_ne (by decide : (0 : Fin 3) ≠ 2))
    (by simp [basis_apply]) k.2
  have h0 : ψ k * (((k : Vector 3) μ : ℂ) * ((toLorentzGroup (L k) • basis (Sum.inr 0)) ν +
        (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) ν) -
      ((k : Vector 3) ν : ℂ) * ((toLorentzGroup (L k) • basis (Sum.inr 0)) μ +
        (s : ℤ) * Complex.I * (toLorentzGroup (L k) • basis (Sum.inr 1)) μ)) = 0 := by
    rw [← h μ ν, momentumSpacePotential_def, momentumSpacePotential_def]
    ring
  refine (mul_eq_zero.mp h0).resolve_right fun h1 => hμν ?_
  have h2 := congrArg Complex.re h1
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.zero_re] at h2
  linarith

/-!

## B. The Lorenz condition

-/

/-- The momentum-space potential of the photon wave function `ψ` satisfies the Lorenz condition
at each momentum `k` of the orbit. Its contraction with the covariant momentum
`minkowskiMatrix μ μ * k μ`, summed over the spacetime index `μ`, vanishes. Here `L k` is the
standard Lorentz transformation to `k`, and `s = ± 1` is the helicity sign. -/
lemma sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ∑ μ, ((minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ : ℝ) : ℂ) *
      momentumSpacePotential L s ψ k μ = 0 := by
  have hε (i : Fin 2) : ∑ μ, minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ *
      (toLorentzGroup (L k) • basis (Sum.inr i.castSucc)) μ = 0 := by
    rw [← minkowskiProduct_toCoord_minkowskiMatrix, L.minkowskiProduct_toLorentzGroup_smul k.2]
    exact minkowskiProduct_masslessMomentum_basis_inr_of_ne (by fin_cases i <;> decide)
  calc _ = ψ k * (((∑ μ, minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ *
        (toLorentzGroup (L k) • basis (Sum.inr 0)) μ : ℝ) : ℂ) + (s : ℤ) * Complex.I *
        ((∑ μ, minkowskiMatrix μ μ * (k : Lorentz.Vector 3) μ *
          (toLorentzGroup (L k) • basis (Sum.inr 1)) μ : ℝ) : ℂ)) := by
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [momentumSpacePotential_def]
        ring
    _ = 0 := by
        rw [← Fin.castSucc_zero, ← Fin.castSucc_one, hε, hε]
        simp

/-!

## C. Lorentz transformations

-/

/-- The Lorentz transformation `Λ` applied to the momentum-space potential of the photon wave
function `ψ` at the momentum `k` is the wave function times the transformed complex polarization.
Here `L k` is the standard Lorentz transformation to `k`, and `s = ± 1` the helicity sign. Write
`e_x` and `e_y` for the spatial basis vectors `basis (Sum.inr 0)` and `basis (Sum.inr 1)`, and `I`
for the imaginary unit. The component `μ` of the result is the wave function times
`(Λ • toLorentzGroup (L k) • e_x) μ + s * I * (Λ • toLorentzGroup (L k) • e_y) μ`. -/
lemma sum_lorentzGroup_mul_momentumSpacePotential (Λ : LorentzGroup 3)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ : Fin 1 ⊕ Fin 3) :
    ∑ ν, (Λ.1 μ ν : ℂ) * momentumSpacePotential L s ψ k ν =
      ψ k * (((Λ • toLorentzGroup (L k) • basis (Sum.inr 0)) μ : ℂ) +
        (s : ℤ) * Complex.I * ((Λ • toLorentzGroup (L k) • basis (Sum.inr 1)) μ : ℂ)) := by
  rw [← sum_ofReal_mul_ofReal_eq_ofReal_smul_apply,
    ← sum_ofReal_mul_ofReal_eq_ofReal_smul_apply]
  simp only [momentumSpacePotential_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- A Lorentz transformation of the photon wave function `ψ` transforms its momentum-space
potential as a four-vector, up to a gauge mode. The Lorentz transformation is given by the
`SL(2, ℂ)` matrix `A`. It acts on the wave function through the induced representation of the
helicity representation with label `-2 s`. Here `s = ± 1` is the helicity sign and `ℏ` the reduced
Planck constant. Write `Λ` for `toLorentzGroup A`. The new momentum-space potential at the momentum
`k` plus a multiple of `k` is `Λ` applied to the old one at `toRestrictedLorentzGroup A⁻¹ • k`. -/
lemma exists_momentumSpacePotential_inducedRepresentation_ofSL2C_add_mul (hE : E ≠ 0) (ℏ : ℝ)
    (A : SL(2, ℂ)) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ∃ b : ℂ, ∀ μ, momentumSpacePotential L s (inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ofSL2C A) ψ) k μ +
          b * (k : Vector 3) μ =
      ∑ ν, ((toLorentzGroup A).1 μ ν : ℂ) *
        momentumSpacePotential L s ψ (toRestrictedLorentzGroup A⁻¹ • k) ν := by
  set p := toRestrictedLorentzGroup A⁻¹ • k
  set W : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup :=
    ⟨wignerElement L (ofSL2C A) p, L.wignerElement_mem_comap_stabilizer (ofSL2C A) p.2⟩
  have hL (v : Vector 3) := toLorentzGroup_lorentz_smul_toLorentzGroup_smul L (ofSL2C A) p v
  rw [momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul, lorentz_ofSL2C] at hL
  obtain ⟨b₀, hb₀⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq hE
    (toLorentzGroup (L k)) W
  obtain ⟨b₁, hb₁⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_one_eq hE
    (toLorentzGroup (L k)) W
  rw [L.toLorentzGroup_smul_eq k.2] at hb₀ hb₁
  refine ⟨ψ p * (b₀ + (s : ℤ) * Complex.I * b₁), fun μ => ?_⟩
  have hW : helicityPhase c hE ⟨wignerElement L (ofSL2C A)
      (toRestrictedLorentzGroup A⁻¹ • (k : Vector 3)), L.wignerElement_mem_comap_stabilizer _
        (toRestrictedLorentzGroup A⁻¹ • k).2⟩ = helicityPhase c hE W := rfl
  rw [sum_lorentzGroup_mul_momentumSpacePotential, hL, hL, hb₀, hb₁, momentumSpacePotential_def,
    inducedRepresentation_ofSL2C_apply, helicityRepresentation_neg_two_mul_apply_mul_add, hW]
  simp only [apply_add, apply_smul]
  push_cast
  ring

/-- The momentum-space field strength of the photon wave function `ψ` transforms as a tensor. At
the momentum `k` and for the spacetime indices `μ` and `ν`, it is `k μ` times the component `ν` of
the momentum-space potential minus `k ν` times its component `μ`. The Lorentz transformation is
given by the `SL(2, ℂ)` matrix `A`. It acts on the wave function through the induced
representation of the helicity representation with label `-2 s`. Here `s = ± 1` is the helicity
sign and `ℏ` the reduced Planck constant. Write `Λ` for `toLorentzGroup A`. The new field strength
at `k` is the old one at `toRestrictedLorentzGroup A⁻¹ • k`, with both indices transformed by
`Λ`. -/
lemma mul_momentumSpacePotential_inducedRepresentation_ofSL2C_sub_mul (hE : E ≠ 0) (ℏ : ℝ)
    (A : SL(2, ℂ)) (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ ν : Fin 1 ⊕ Fin 3) :
    (k : Vector 3) μ * momentumSpacePotential L s (inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ofSL2C A) ψ) k ν -
      (k : Vector 3) ν * momentumSpacePotential L s (inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ofSL2C A) ψ) k μ =
      ∑ α, ∑ β, (((toLorentzGroup A).1 μ α * (toLorentzGroup A).1 ν β : ℝ) : ℂ) *
        ((toRestrictedLorentzGroup A⁻¹ • k : MulAction.orbit (restricted 3)
            (masslessMomentum c E (2 : Fin 3))).1 α *
          momentumSpacePotential L s ψ (toRestrictedLorentzGroup A⁻¹ • k) β -
        (toRestrictedLorentzGroup A⁻¹ • k : MulAction.orbit (restricted 3)
            (masslessMomentum c E (2 : Fin 3))).1 β *
          momentumSpacePotential L s ψ (toRestrictedLorentzGroup A⁻¹ • k) α) := by
  set p := toRestrictedLorentzGroup A⁻¹ • k
  obtain ⟨b, hb⟩ := exists_momentumSpacePotential_inducedRepresentation_ofSL2C_add_mul L s hE ℏ
    A ψ k
  have hk (σ : Fin 1 ⊕ Fin 3) : ((k : Vector 3) σ : ℂ) =
      ∑ α, ((toLorentzGroup A).1 σ α : ℂ) * ((p : Vector 3) α : ℂ) := by
    rw [← toLorentzGroup_smul_toRestrictedLorentzGroup_inv_smul A k,
      ← sum_ofReal_mul_ofReal_eq_ofReal_smul_apply]
  rw [eq_sub_of_add_eq (hb ν), eq_sub_of_add_eq (hb μ)]
  calc _ = (∑ α, ((toLorentzGroup A).1 μ α : ℂ) * ((p : Vector 3) α : ℂ)) *
        (∑ β, ((toLorentzGroup A).1 ν β : ℂ) * momentumSpacePotential L s ψ p β) -
      (∑ α, ((toLorentzGroup A).1 μ α : ℂ) * momentumSpacePotential L s ψ p α) *
        (∑ β, ((toLorentzGroup A).1 ν β : ℂ) * ((p : Vector 3) β : ℂ)) := by
        rw [← hk, ← hk]
        ring
    _ = _ := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        ring

/-- A Lorentz transformation whose Wigner element is an axial rotation transforms the
momentum-space potential of the photon wave function `ψ` exactly as a four-vector. The Lorentz
transformation is given by the `SL(2, ℂ)` matrix `A`. It acts on the wave function through the
induced representation of the helicity representation with label `-2 s`. Here `s = ± 1` is the
helicity sign and `ℏ` the reduced Planck constant. The Wigner element at the momentum
`toRestrictedLorentzGroup A⁻¹ • k` is the axial rotation of the phase `w`. It only turns the
polarization, so no gauge mode appears. Write `Λ` for `toLorentzGroup A`. The new momentum-space
potential at the momentum `k` is `Λ` applied to the old one at the momentum
`toRestrictedLorentzGroup A⁻¹ • k`. -/
lemma momentumSpacePotential_inducedRepresentation_ofSL2C_of_wignerElement_eq
    (hE : E ≠ 0) (ℏ : ℝ) (A : SL(2, ℂ))
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) (w : Circle)
    (hw : wignerElement L (ofSL2C A) (toRestrictedLorentzGroup A⁻¹ • k : MulAction.orbit
      (restricted 3) (masslessMomentum c E (2 : Fin 3))) = (axialRotation c hE w).1)
    (μ : Fin 1 ⊕ Fin 3) :
    momentumSpacePotential L s (inducedRepresentation ℏ L
        (helicityRepresentation c hE (-2 * (s : ℤ))) (ofSL2C A) ψ) k μ =
      ∑ ν, ((toLorentzGroup A).1 μ ν : ℂ) *
        momentumSpacePotential L s ψ (toRestrictedLorentzGroup A⁻¹ • k) ν := by
  set p := toRestrictedLorentzGroup A⁻¹ • k
  have hL (v : Vector 3) := toLorentzGroup_lorentz_smul_toLorentzGroup_smul L (ofSL2C A) p v
  rw [momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul, lorentz_ofSL2C, hw] at hL
  have hW : helicityPhase c hE ⟨wignerElement L (ofSL2C A)
      (toRestrictedLorentzGroup A⁻¹ • (k : Vector 3)), L.wignerElement_mem_comap_stabilizer _
        (toRestrictedLorentzGroup A⁻¹ • k).2⟩ = w := by
    rw [← helicityPhase_axialRotation hE w]
    exact congrArg (helicityPhase c hE) (Subtype.ext hw)
  rw [sum_lorentzGroup_mul_momentumSpacePotential, hL, hL,
    toLorentzGroup_axialRotation_smul_basis_inr_zero,
    toLorentzGroup_axialRotation_smul_basis_inr_one, momentumSpacePotential_def,
    inducedRepresentation_ofSL2C_apply, helicityRepresentation_neg_two_mul_apply_mul_add, hW]
  simp only [smul_add, smul_comm (toLorentzGroup (L k)) (_ : ℝ) (_ : Vector 3), apply_add,
    apply_smul]
  push_cast
  ring

/-!

## D. The covariant polarization wave function

-/

open Lorentz.Vector.PolarizationSpace (complexMk complexMk_congr complexMk_smul complexMk_add)

/-- Up to gauge transformations, the momentum-space potential of a photon wave function with
helicity sign `s`, at a momentum, is the wave function there times the circular polarization with
sign `s` carried to that momentum by the standard Lorentz transformation. -/
lemma complexMk_momentumSpacePotential
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    complexMk (k : Vector 3) (momentumSpacePotential L s ψ k)
        (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s ψ k) =
      ψ k • standardCircularPolarization L s k.2 := by
  have h1 : ∑ μ, ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
      (((toLorentzGroup (L k) • basis (Sum.inr 0)) μ : ℂ) + (s : ℤ) * Complex.I *
        ((toLorentzGroup (L k) • basis (Sum.inr 1)) μ : ℂ)) = 0 := by
    simpa [momentumSpacePotential_def] using
      sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s (fun _ => 1) k
  have h2 : ∑ μ, ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
      (ψ k • fun ν => ((toLorentzGroup (L k) • basis (Sum.inr 0)) ν : ℂ) + (s : ℤ) * Complex.I *
        ((toLorentzGroup (L k) • basis (Sum.inr 1)) ν : ℂ)) μ = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (ψ k), ← Finset.mul_sum, h1, mul_zero]
  rw [standardCircularPolarization_eq_complexMk L s k.2 h1, ← complexMk_smul (ψ k) h1 h2]
  exact complexMk_congr _ _ (funext fun μ => momentumSpacePotential_def L s ψ k μ)

/-- At each momentum, the sum of the momentum-space potentials of the two helicity wave functions
of a photon is, up to gauge transformations, its covariant polarization wave function. -/
lemma complexMk_momentumSpacePotential_add_momentumSpacePotential (ℏ : ℝ) (hE : E ≠ 0)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ × ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (h : ∑ μ, ((minkowskiMatrix μ μ * (k : Vector 3) μ : ℝ) : ℂ) *
      (momentumSpacePotential L 1 (fun p => (ψ p).1) k +
        momentumSpacePotential L (-1) (fun p => (ψ p).2) k) μ = 0) :
    complexMk (k : Vector 3) (momentumSpacePotential L 1 (fun p => (ψ p).1) k +
        momentumSpacePotential L (-1) (fun p => (ψ p).2) k) h =
      photonPolarizationRepresentationEquiv ℏ L hE ψ k := by
  rw [complexMk_add (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L 1 _ k)
      (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L (-1) _ k),
    complexMk_momentumSpacePotential, complexMk_momentumSpacePotential,
    photonPolarizationRepresentationEquiv_apply]

/-- Under a Poincaré transformation, the momentum-space potentials of a photon wave function of
definite helicity, taken up to gauge transformations, transform as a covariant polarization wave
function. -/
lemma complexMk_momentumSpacePotential_inducedRepresentation (ℏ : ℝ) (hE : E ≠ 0) (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    complexMk (k : Vector 3)
        (momentumSpacePotential L s
          (inducedRepresentation ℏ L (helicityRepresentation c hE (-2 * (s : ℤ))) g ψ) k)
        (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s _ k) =
      polarizationRepresentation ℏ _ g (fun p => complexMk (p : Vector 3)
        (momentumSpacePotential L s ψ p)
        (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s ψ p)) k := by
  rw [complexMk_momentumSpacePotential,
    polarizationRepresentation_apply_of_eq_smul_standardCircularPolarization L s ℏ hE g _ k _
      (complexMk_momentumSpacePotential L s ψ _),
    inducedRepresentation_apply, helicityRepresentation_apply, smul_eq_mul, mul_assoc]

/-!

## E. The Minkowski square of the momentum-space potential

-/

open Lorentz.Vector.PolarizationSpace (hermitianMinkowskiForm hermitianMinkowskiForm_complexMk)

/-- The Minkowski product of the momentum-space potentials of two photon wave functions of the
same helicity, with the first conjugated, is minus twice the product of the wave functions, with
the first conjugated. -/
lemma sum_minkowskiMatrix_mul_star_momentumSpacePotential_mul_momentumSpacePotential
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) * star (momentumSpacePotential L s ψ k μ) *
        momentumSpacePotential L s φ k μ = -2 * (star (ψ k) * φ k) := by
  rw [← hermitianMinkowskiForm_complexMk
      (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s ψ k)
      (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s φ k),
    complexMk_momentumSpacePotential, complexMk_momentumSpacePotential]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
    hermitianMinkowskiForm_standardCircularPolarization_self, Complex.star_def]
  ring

/-- The momentum-space potentials of two photon wave functions of opposite helicities are
orthogonal in the Minkowski product, with the first conjugated. -/
lemma sum_minkowskiMatrix_mul_star_momentumSpacePotential_mul_momentumSpacePotential_neg
    (ψ φ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) * star (momentumSpacePotential L s ψ k μ) *
        momentumSpacePotential L (-s) φ k μ = 0 := by
  rw [← hermitianMinkowskiForm_complexMk
      (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L s ψ k)
      (sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero L (-s) φ k),
    complexMk_momentumSpacePotential, complexMk_momentumSpacePotential]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
    hermitianMinkowskiForm_standardCircularPolarization_neg, mul_zero]

end Lorentz.ISL2C
