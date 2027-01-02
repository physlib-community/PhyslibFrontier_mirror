/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryParity
public import PhyslibFrontier.Relativity.Poincare.ParityWignerElementLightFrontBoost
/-!

# Parity of massless one-particle states of definite helicity

## i. Overview

Parity reflects space through the origin. It reverses the momentum of a particle and keeps its
angular momentum, so it reverses the helicity, the spin along the direction of motion. The states
of a massless particle of helicity `-n / 2`, for an integer `n`, form the one-particle space of
`Lorentz.ISL2C.inducedUnitaryRepresentationHelicity`. They are square-integrable wave functions on
the light cone. Parity sends them to the states of helicity `n / 2`, which are the same wave
functions with the Poincaré group acting through the opposite label `-n`.

Parity is `Lorentz.ISL2C.parityHelicity c hE n`. Here `c` is the speed of light and `E` is the
positive energy of the reference momentum along the z axis. It is Wigner's parity
`Lorentz.ISL2C.inducedUnitaryParity`, built with the light-front boosts
`Lorentz.ISL2C.lightFrontBoost` as the standard Lorentz transformations. Parity sends the
reference momentum to the momentum along the negative z axis. The lifted rotation by `π` about the
y axis, `Lorentz.SL2C.rotationAxis 1 Real.pi`, brings it back. The new wave function at a
four-momentum is the old one at the reversed momentum, multiplied by a phase. This phase is the
`n`-th power of the helicity phase of the Wigner element of parity at that four-momentum. For the
light-front boosts this helicity phase is `(k_x - k_y I) / √(k_x² + k_y²)` at almost every
four-momentum `k`, the phase `exp(-I φ)` of the azimuthal angle `φ` of the momentum. So parity
multiplies the reversed wave function by `exp(-I n φ)`.

Parity keeps transition amplitudes. It turns every Poincaré transformation into its reflection
by parity. Applying parity twice multiplies every state by the sign `(-1) ^ n`. So for integer
helicity, as for the photon with `n = ± 2`, it gives back every state.
Every state of helicity `n / 2` is the parity transform of a state of helicity `-n / 2`.

## ii. Key results

- `Lorentz.ISL2C.parityHelicity` : parity of massless states of helicity `-n / 2`.
- `Lorentz.ISL2C.coeFn_parityHelicity` : the new wave function is the old one at the reversed
  momentum, multiplied by a power of a helicity phase.
- `Lorentz.ISL2C.coeFn_parityHelicity_eq_zpow_mul` : this phase is the `n`-th power of the phase
  `exp(-I φ)` of the azimuthal angle `φ` of the momentum.
- `Lorentz.ISL2C.inner_parityHelicity` : parity keeps transition amplitudes.
- `Lorentz.ISL2C.parityHelicity_inducedUnitaryRepresentationHelicity` : parity turns every
  Poincaré transformation of the states of helicity `-n / 2` into its reflection by parity, acting
  on the states of helicity `n / 2`.
- `Lorentz.ISL2C.parityHelicity_neg_parityHelicity` : applying parity twice multiplies every state
  by `(-1) ^ n`.
- `Lorentz.ISL2C.parityHelicity_neg_parityHelicity_of_even` : for integer helicity, applying parity
  twice gives back every state.
- `Lorentz.ISL2C.parityHelicity_surjective` : every state of helicity `n / 2` is the parity
  transform of a state of helicity `-n / 2`.

## iii. Table of contents

- A. Parity
- B. Poincaré transformations
- C. Parity applied twice

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, parity on massless one-particle
  states, which reverses the helicity, with the rotation by `π` about the y axis bringing the
  reversed momentum back to the z axis. [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Odd, helicity as a quantity odd under parity.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Odd>. [ref: wikipedia_parity_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector MeasureTheory MatrixGroups SL2C LorentzGroup

variable (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (n : ℤ)

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-!

## A. Parity

-/

/-- Parity of the states of a massless particle of helicity `-n / 2`, for an integer `n`. Here `c`
is the speed of light and `E` the positive energy of the reference momentum along the z axis. The
standard Lorentz transformations are the light-front boosts. The lifted rotation by `π` about the
y axis brings the reversed reference momentum back. The new wave function is a state of helicity
`n / 2`. -/
def parityHelicity : Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
  inducedUnitaryParity (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE)
    toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum (helicityRepresentation c hE.ne' n)
    (continuous_helicityRepresentation_apply hE.ne' n) (norm_helicityRepresentation_apply hE.ne' n)
    μ₀ (measurePreserving_momentumReversal_masslessOrbitMeasure _ _)

lemma parityHelicity_eq :
    parityHelicity c hE n =
      inducedUnitaryParity (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE)
        toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum
        (helicityRepresentation c hE.ne' n) (continuous_helicityRepresentation_apply hE.ne' n)
        (norm_helicityRepresentation_apply hE.ne' n) μ₀
        (measurePreserving_momentumReversal_masslessOrbitMeasure _ _) := rfl

/-- At almost every four-momentum, parity of a massless state of definite helicity multiplies the
old wave function at the reversed momentum by a power of the helicity phase of the Wigner element
of parity. -/
lemma coeFn_parityHelicity (f : Lp ℂ 2 μ₀) :
    parityHelicity c hE n f =ᵐ[μ₀] fun k =>
      (helicityPhase c hE.ne' ⟨parityWignerElement (lightFrontBoost c hE) (rotationAxis 1 Real.pi)
        k, parityWignerElement_mem_comap_stabilizer _
          toLorentzGroup_rotationAxis_one_pi_smul_masslessMomentum k.2⟩ : ℂ) ^ n *
        f (momentumReversal _ k) := by
  rw [parityHelicity_eq]
  filter_upwards [coeFn_inducedUnitaryParity _ _ _ _ _ _ _ _ f] with k hk
  rw [hk, inducedParity_apply, helicityRepresentation_apply]

/-- At almost every four-momentum, parity of a massless state of helicity `-n / 2` multiplies the
old wave function at the reversed momentum by `exp(-I n φ)`, for the azimuthal angle `φ` of the
momentum. -/
lemma coeFn_parityHelicity_eq_zpow_mul (f : Lp ℂ 2 μ₀) :
    parityHelicity c hE n f =ᵐ[μ₀] fun k =>
      ((((k : Vector 3) (Sum.inr 0) : ℂ) - (k : Vector 3) (Sum.inr 1) * Complex.I) /
        ((√((k : Vector 3) (Sum.inr 0) ^ 2 + (k : Vector 3) (Sum.inr 1) ^ 2) : ℝ) : ℂ)) ^ n *
        f (momentumReversal _ k) := by
  filter_upwards [coeFn_parityHelicity c hE n f,
    ae_helicityPhase_parityWignerElement_lightFrontBoost hE] with k hk h
  rw [hk, h]

/-- Parity keeps the norm of every massless state of definite helicity. -/
lemma norm_parityHelicity (f : Lp ℂ 2 μ₀) : ‖parityHelicity c hE n f‖ = ‖f‖ :=
  (parityHelicity c hE n).norm_map f

/-- Parity keeps the transition amplitude between any two massless states of definite
helicity. -/
lemma inner_parityHelicity (f f' : Lp ℂ 2 μ₀) :
    inner ℂ (parityHelicity c hE n f) (parityHelicity c hE n f') = inner ℂ f f' :=
  (parityHelicity c hE n).inner_map_map f f'

/-!

## B. Poincaré transformations

-/

/-- Parity turns every Poincaré transformation of the states of a massless particle of helicity
`-n / 2`, for an integer `n`, into its reflection by parity, acting on the states of helicity
`n / 2`. -/
lemma parityHelicity_inducedUnitaryRepresentationHelicity (ℏ : ℝ) (g : ISL2C) (f : Lp ℂ 2 μ₀) :
    parityHelicity c hE n (inducedUnitaryRepresentationHelicity ℏ c hE n g f) =
      inducedUnitaryRepresentationHelicity ℏ c hE (-n)
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (parityHelicity c hE n f) :=
  inducedUnitaryParity_inducedUnitaryRepresentationHelicity ℏ c hE n _ g f

/-!

## C. Parity applied twice

-/

/-- Applying parity twice to a state of a massless particle of helicity `-n / 2`, for an integer
`n`, multiplies it by the sign `(-1) ^ n`. -/
lemma parityHelicity_neg_parityHelicity (f : Lp ℂ 2 μ₀) :
    parityHelicity c hE (-n) (parityHelicity c hE n f) = ((-1 : ℂ) ^ n) • f :=
  inducedUnitaryParity_inducedUnitaryParity_helicityRepresentation c n hE.ne' _ _ _ _ _ f

/-- For a massless particle of integer helicity `-n / 2`, with `n` even, applying parity twice
gives back every state. -/
lemma parityHelicity_neg_parityHelicity_of_even (hn : Even n) (f : Lp ℂ 2 μ₀) :
    parityHelicity c hE (-n) (parityHelicity c hE n f) = f := by
  rw [parityHelicity_neg_parityHelicity, hn.neg_one_zpow, one_smul]

/-- Every state of a massless particle of helicity `n / 2`, for an integer `n`, is the parity
transform of a state of helicity `-n / 2`. -/
lemma parityHelicity_surjective : Function.Surjective (parityHelicity c hE n) :=
  inducedUnitaryParity_helicityRepresentation_surjective c n hE.ne' _ _ _ _ _

end Lorentz.ISL2C
