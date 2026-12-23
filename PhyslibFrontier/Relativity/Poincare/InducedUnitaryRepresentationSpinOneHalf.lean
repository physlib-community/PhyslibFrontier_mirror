/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneHalfRep
/-!

# Massive spin one-half one-particle states

## i. Overview

A massive particle of spin one-half has a spin state in `ℂ²` at each four-momentum on the
positive-energy mass shell. Its wave functions are square integrable for the invariant measure
`d³p / (2 p⁰)`. The standard boosts `Lorentz.ISL2C.standardBoost` carry the rest momentum to each
point of this shell. The little group of the rest momentum acts on the spin states by the spin
one-half representation `Lorentz.Vector.spinOneHalfRepresentation`. Inducing it gives the unitary
representation of the Poincaré cover on the one-particle Hilbert space.

A Poincaré transformation moves each momentum and turns the spin by the Wigner element. A
translation only multiplies the wave function by a plane-wave phase. For a pure rotation the
Wigner element is the rotation itself (`Lorentz.ISL2C.wignerElement_standardBoost`). So a rotation
turns the spin of a moving particle exactly as it turns the spin of the particle at rest. In
particular a rotation by `2 π` multiplies every state by `-1`. This sign is the mark of a fermion:
spin one-half states form a representation of the double cover `ISL(2, ℂ)`, not of the Poincaré
group itself.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf` : the action of the Poincaré cover.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOneHalf_eq_smul` : the action formula,
  with the matrix of the Wigner element.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOneHalf_ofSL2C_of_mem` : a rotation turns
  the spin by itself.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf_ofSL2C_rotationAxis_two_pi` : a rotation
  by `2 π` acts by `-1`.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationSpinOneHalf` : invariance of transition
  amplitudes.

## iii. Table of contents

- A. The spin one-half representation on the massive positive-energy mass shell
- B. Rotations
- C. Unitarity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.5, the massive one-particle states
  and the Wigner rotation. [ref: weinberg1995_qft1]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

/-!

## A. The spin one-half representation on the massive positive-energy mass shell

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary action of the Poincaré cover for a particle of positive mass `m` and spin
one-half. Here `c` is the speed of light and `ℏ` is the reduced Planck constant. -/
def inducedUnitaryRepresentationSpinOneHalf :
    Representation ℂ ISL2C (Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :=
  inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinOneHalfRepresentation c m) continuous_spinOneHalfRepresentation_apply
    (norm_spinOneHalfRepresentation_apply hm.ne') μₘ

/-- At almost every momentum the action agrees with induction from the spin one-half
representation of the rest momentum's little group. -/
lemma coeFn_inducedUnitaryRepresentationSpinOneHalf (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f =ᵐ[μₘ]
      inducedRepresentation ℏ (standardBoost c hm) (spinOneHalfRepresentation c m) g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- The new spin state at the momentum `k` comes from the old one at the inverse-transformed
momentum. The matrix of the Wigner element acts on it, and the translation phase multiplies it. -/
lemma coeFn_inducedUnitaryRepresentationSpinOneHalf_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f =ᵐ[μₘ] fun k =>
      let p := toRestrictedLorentzGroup g⁻¹.lorentz • k
      (translationPhase ℏ g p : ℂ) •
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (wignerElement (standardBoost c hm) g p).1
          (f p) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f] with k hk
  rw [hk, inducedRepresentation_apply, spinOneHalfRepresentation_apply]
  rfl

/-- A translation by `a` contributes only the plane-wave phase at momentum `k`. The spin is
unchanged. Here `ℏ` is the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationSpinOneHalf_ofTranslation (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneHalf ℏ c hm (ofTranslation a) f =ᵐ[μₘ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Rotations

-/

/-- Let `R` be a lifted rotation, an element of the little group `SU(2)` of the rest momentum.
At almost every momentum `k`, the new spin state is `R` acting on the old spin state at the
momentum `toRestrictedLorentzGroup R⁻¹ • k`. So a rotation turns the spin of a moving particle as
it turns the spin of the particle at rest. -/
lemma coeFn_inducedUnitaryRepresentationSpinOneHalf_ofSL2C_of_mem {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneHalf ℏ c hm (ofSL2C R) f =ᵐ[μₘ]
      fun k => spinOneHalfRepresentation c m ⟨R, hR⟩ (f (toRestrictedLorentzGroup R⁻¹ • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOneHalf ℏ c hm (ofSL2C R) f] with k hk
  have hp : ((toRestrictedLorentzGroup R⁻¹ • k : MulAction.orbit _ _) : Vector 3) ∈
      massShell c m := by
    rw [massShell_eq_orbit_restMomentum hm]
    exact (toRestrictedLorentzGroup R⁻¹ • k).2
  have hW := wignerElement_standardBoost hm (g := ofSL2C R) (by rwa [lorentz_ofSL2C]) hp
  rw [lorentz_ofSL2C] at hW
  rw [hk, inducedRepresentation_ofSL2C_apply, spinOneHalfRepresentation_apply,
    spinOneHalfRepresentation_apply]
  exact congrArg (fun A : SL(2, ℂ) => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A.1
    (f (toRestrictedLorentzGroup R⁻¹ • k))) hW

/-- A rotation by `2 π` about any coordinate axis multiplies every spin one-half state by `-1`.
The lifted rotation is the matrix `-1`, which moves no momentum and flips the sign of every spin
state. So a full turn is not the identity on fermion states. -/
lemma inducedUnitaryRepresentationSpinOneHalf_ofSL2C_rotationAxis_two_pi (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneHalf ℏ c hm (ofSL2C (rotationAxis i (2 * Real.pi))) f =
      -f := by
  have h1 : toRestrictedLorentzGroup (rotationAxis i (2 * Real.pi))⁻¹ = 1 := by
    rw [rotationAxis_two_pi]
    exact Subtype.ext ((toLorentzGroup_eq_one_iff _).mpr (Or.inr (by simp)))
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOneHalf_ofSL2C_of_mem ℏ c hm
    (rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' i _) f, Lp.coeFn_neg f] with k hk hk'
  rw [hk, hk', h1, one_smul, spinOneHalfRepresentation_rotationAxis_two_pi hm.ne', Pi.neg_apply]

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a massive spin one-half state. -/
lemma norm_inducedUnitaryRepresentationSpinOneHalf (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    ‖inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between massive spin one-half states are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationSpinOneHalf (g : ISL2C)
    (f f' : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f)
      (inducedUnitaryRepresentationSpinOneHalf ℏ c hm g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

end Lorentz.ISL2C
