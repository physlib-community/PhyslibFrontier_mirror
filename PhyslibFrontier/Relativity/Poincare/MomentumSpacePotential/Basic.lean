/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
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
Lorenz condition at `k`.

## ii. Key results

- `Lorentz.ISL2C.momentumSpacePotential` : the momentum-space potential of a photon wave function.
- `Lorentz.ISL2C.momentumSpacePotential_add` : it is additive in the wave function.
- `Lorentz.ISL2C.momentumSpacePotential_smul` : it commutes with complex multiples of the wave
  function.
- `Lorentz.ISL2C.sum_minkowskiMatrix_mul_momentumSpacePotential_eq_zero` : it satisfies the
  Lorenz condition.

## iii. Table of contents

- A. The momentum-space potential
- B. The Lorenz condition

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

end Lorentz.ISL2C
