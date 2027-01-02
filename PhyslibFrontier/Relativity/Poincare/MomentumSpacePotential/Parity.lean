/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedParity
public import PhyslibFrontier.Relativity.Poincare.MomentumSpacePotential.Basic
/-!

# Parity of the momentum-space potential of a photon

## i. Overview

A photon of definite helicity has a complex wave function on the orbit of the reference momentum
`masslessMomentum c E 2`, of a photon of energy `E` moving along the z axis. Here `c` is the speed
of light. Its momentum-space potential `Lorentz.ISL2C.momentumSpacePotential` is the amplitude of
the plane wave of each momentum in the electromagnetic potential. It depends on the helicity sign
`s = ± 1`.

Parity reflects space, so it reverses the momentum and the helicity. It acts on the wave function
through Wigner's parity `Lorentz.ISL2C.inducedParity`, with the lifted rotation by `π` about the y
axis bringing the reversed reference momentum back. It takes a wave function of helicity sign `s`
to one of helicity sign `-s`. The new momentum-space potential at a momentum is the old one at the
reversed momentum, reflected by parity, up to a multiple of the momentum. Such a multiple is a
gauge mode. For the spacetime indices `μ` and `ν`, the momentum-space field strength at `k` is
`k μ` times the component `ν` of the momentum-space potential minus `k ν` times its component `μ`.
The gauge mode drops out of it, so parity reflects the momentum-space field strength as a tensor.

## ii. Key results

- `Lorentz.ISL2C.exists_momentumSpacePotential_inducedParity_add_mul` : parity reflects the
  momentum-space potential at the reversed momentum, up to a gauge mode, and reverses the helicity.
- `Lorentz.ISL2C.mul_momentumSpacePotential_inducedParity_sub_mul` : parity reflects the
  momentum-space field strength as a tensor at the reversed momentum.

## iii. Table of contents

- A. Parity

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, parity on massless one-particle
  states, which reverses the helicity, with the rotation by `π` about the y axis bringing the
  reversed momentum back to the z axis. [ref: weinberg1995_qft1]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.3.1, the massless vector field. A polarization is defined up to adding a
  multiple of the momentum `k`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS3.SSS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MatrixGroups Lorentz.SL2C
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}
variable (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3))) (s : ℤˣ)

/-!

## A. Parity

-/

/-- Parity of a photon wave function of helicity sign `s` gives, at each momentum, the parity
reflection of the old momentum-space potential at the reversed momentum, with helicity sign `-s`
and up to a gauge mode. -/
lemma exists_momentumSpacePotential_inducedParity_add_mul (hE : E ≠ 0)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))) :
    ∃ b : ℂ, ∀ μ, momentumSpacePotential L (-s) (inducedParity L (rotationAxis 1 Real.pi)
        toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
        (helicityRepresentation c hE (-2 * (s : ℤ))) ψ) k μ + b * (k : Vector 3) μ =
      (minkowskiMatrix μ μ : ℂ) * momentumSpacePotential L s ψ (momentumReversal _ k) μ := by
  set N : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup := ⟨parityWignerElement L (rotationAxis 1 Real.pi) k,
    parityWignerElement_mem_comap_stabilizer L
      toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum k.2⟩
  set Λ := toLorentzGroup (L k) * (toLorentzGroup (rotationAxis 1 Real.pi))⁻¹ *
    (parity : LorentzGroup 3)
  obtain ⟨b₀, hb₀⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_zero_eq hE Λ N
  obtain ⟨b₁, hb₁⟩ := exists_lorentzGroup_smul_toLorentzGroup_smul_basis_inr_one_eq hE Λ N
  have hx : Λ • (basis (Sum.inr 0) : Vector 3) = toLorentzGroup (L k) • basis (Sum.inr 0) := by
    rw [mul_smul, mul_smul, parity_smul_basis_inr, inv_smul_eq_iff.2
      (toLorentzGroup_rotationAxis_one_pi_smul_basis_inr_zero).symm]
  have hy : Λ • (basis (Sum.inr 1) : Vector 3) = -(toLorentzGroup (L k) • basis (Sum.inr 1)) := by
    rw [mul_smul, mul_smul, parity_smul_basis_inr, Lorentz.Vector.smul_neg, inv_smul_eq_iff.2
      (toLorentzGroup_rotationAxis_one_pi_smul_basis_inr_one).symm, Lorentz.Vector.smul_neg]
  have hq : Λ • masslessMomentum c E (2 : Fin 3) = k := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2
      toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum.symm, L.toLorentzGroup_smul_eq k.2]
  have hL (v : Vector 3) : (parity : LorentzGroup 3) •
      toLorentzGroup (L (momentumReversal _ k)) • v = Λ • toLorentzGroup N.1 • v := by
    rw [coe_momentumReversal_apply, toLorentzGroup_parity_smul_smul, parity_smul_parity_smul]
    simp only [Λ, mul_smul]
    rfl
  refine ⟨ψ (momentumReversal _ k) * (b₀ + (s : ℤ) * Complex.I * b₁), fun μ => ?_⟩
  have e0 := congrArg (fun v : Vector 3 => ((v μ : ℝ) : ℂ)) hb₀
  have e1 := congrArg (fun v : Vector 3 => ((v μ : ℝ) : ℂ)) hb₁
  simp only [apply_add, apply_smul, hx, hy, hq, Lorentz.Vector.neg_apply] at e0 e1
  push_cast at e0 e1
  have k0 := ofReal_parity_smul_apply
    (toLorentzGroup (L (momentumReversal _ k)) • basis (Sum.inr 0)) μ
  have k1 := ofReal_parity_smul_apply
    (toLorentzGroup (L (momentumReversal _ k)) • basis (Sum.inr 1)) μ
  rw [hL] at k0 k1
  have hs : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self s
  rw [momentumSpacePotential_def, momentumSpacePotential_def, inducedParity_apply,
    helicityRepresentation_neg_two_mul_apply, Units.val_neg]
  push_cast
  linear_combination (ψ (momentumReversal _ k)) * (k0 - e0) +
    (ψ (momentumReversal _ k) * (s : ℤ) * Complex.I) * (k1 - e1) +
    (ψ (momentumReversal _ k) * ((helicityPhase c hE N : ℂ) ^ 2).im *
      ((toLorentzGroup (L k) • basis (Sum.inr 1)) μ : ℂ) * (s : ℤ) * (s : ℤ)) * Complex.I_sq -
    (ψ (momentumReversal _ k) * ((helicityPhase c hE N : ℂ) ^ 2).im *
      ((toLorentzGroup (L k) • basis (Sum.inr 1)) μ : ℂ)) * hs

/-- Parity of a photon wave function reflects its momentum-space field strength as a tensor at the
reversed momentum. -/
lemma mul_momentumSpacePotential_inducedParity_sub_mul (hE : E ≠ 0)
    (ψ : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)) → ℂ)
    (k : MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3)))
    (μ ν : Fin 1 ⊕ Fin 3) :
    (k : Vector 3) μ * momentumSpacePotential L (-s) (inducedParity L (rotationAxis 1 Real.pi)
        toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
        (helicityRepresentation c hE (-2 * (s : ℤ))) ψ) k ν -
      (k : Vector 3) ν * momentumSpacePotential L (-s) (inducedParity L (rotationAxis 1 Real.pi)
        toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
        (helicityRepresentation c hE (-2 * (s : ℤ))) ψ) k μ =
      (minkowskiMatrix μ μ * minkowskiMatrix ν ν : ℂ) *
        ((momentumReversal _ k : Vector 3) μ *
          momentumSpacePotential L s ψ (momentumReversal _ k) ν -
        (momentumReversal _ k : Vector 3) ν *
          momentumSpacePotential L s ψ (momentumReversal _ k) μ) := by
  obtain ⟨b, hb⟩ := exists_momentumSpacePotential_inducedParity_add_mul L s hE ψ k
  rw [eq_sub_of_add_eq (hb ν), eq_sub_of_add_eq (hb μ), ofReal_momentumReversal_apply,
    ofReal_momentumReversal_apply]
  linear_combination (norm := (push_cast; ring))
    (-((minkowskiMatrix ν ν : ℂ) * ((k : Vector 3) μ : ℂ) *
      momentumSpacePotential L s ψ (momentumReversal _ k) ν)) *
      congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag μ) +
    ((minkowskiMatrix μ μ : ℂ) * ((k : Vector 3) ν : ℂ) *
      momentumSpacePotential L s ψ (momentumReversal _ k) μ) *
      congrArg Complex.ofReal (minkowskiMatrix.η_apply_mul_η_apply_diag ν)

end Lorentz.ISL2C
