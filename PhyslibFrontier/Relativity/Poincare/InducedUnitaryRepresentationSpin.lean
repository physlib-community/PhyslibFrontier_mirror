/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Indicator
public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Intertwining
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationCongr
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinZero
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinZeroEquiv
/-!

# Massive spin `j` one-particle states

## i. Overview

A massive particle of spin `j = n / 2` has `2 j + 1 = n + 1` spin states at each four-momentum on
the positive-energy mass shell. Its spin states are the vectors of `ℂⁿ⁺¹`, which is
`EuclideanSpace ℂ (Fin (n + 1))`. Its wave functions are square integrable for the invariant
measure `d³p / (2 p⁰)`. The standard boosts `Lorentz.ISL2C.standardBoost` carry the rest momentum
to each point of this shell. The little group of the rest momentum acts on the spin states by the
spin `n / 2` representation `Lorentz.Vector.spinRepresentation`. Inducing it gives the unitary
representation of the Poincaré cover on the one-particle Hilbert space of spin `j`. This is the
massive part of Wigner's classification.

A Poincaré transformation moves each momentum and turns the spin by the Wigner element. A
translation only multiplies the wave function by a plane-wave phase. For a pure rotation the
Wigner element is the rotation itself (`Lorentz.ISL2C.wignerElement_standardBoost`). So a rotation
turns the spin of a moving particle exactly as it turns the spin of the particle at rest. A
rotation by `2 π` multiplies every state by `(-1) ^ n`. States of integer spin (bosons) come back
to themselves after a full turn, and states of half-integer spin (fermions) change sign. So a
space of integer spin is never equivalent to a space of half-integer spin.

For `n = 1` the spin states are the vectors of `ℂ²`, and the `SL(2, ℂ)` matrix of the Wigner
element itself multiplies them. For `n = 0` the action is the scalar action
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero`. There the wave functions take values in `ℂ¹`
rather than `ℂ`. The unitary equivalence `Lorentz.Vector.spinZeroEquiv` of the two spin spaces
carries one action to the other.

The standard boosts depend continuously on the momentum. So a small Poincaré transformation changes
each state only a little, and the representation is strongly continuous for every spin.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin` : the action of the Poincaré cover on
  massive states of spin `n / 2`.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpin_eq_smul` : the action formula, with the
  matrix of the Wigner element in the basis of spin states.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem` : a rotation in `SU(2)`
  turns the spin of a moving particle by `spinRepresentation`, exactly as it turns the spin of the
  particle at rest.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis_two_pi` and
  `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_axisAngleRotation_two_pi` : a rotation
  by `2 π`, about a coordinate axis or about any axis, acts by `(-1) ^ n`.
- `Lorentz.ISL2C.neg_one_pow_eq_of_inducedUnitaryRepresentationSpin_equiv` : equivalent spaces of
  spin `n / 2` and `n' / 2` have the same sign under a full turn.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationSpin` : invariance of transition amplitudes.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpin_one_eq_smul` : for `n = 1` the matrix of
  the Wigner element itself acts on the spin state.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpin_zero_eq_smul` : for `n = 0` a Poincaré
  transformation only relabels momenta and multiplies by the translation phase.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_zero_inducedUnitaryRepresentationCongr` : for
  `n = 0` it is the scalar action.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpin_ofTranslation_mul_ofSL2C` : strong
  continuity.
- `Lorentz.ISL2C.continuous_inducedUnitaryRepresentationSpin_apply` :
  joint continuity in the element of the Poincaré cover and the state.

## iii. Table of contents

- A. The spin `j` representation on the massive positive-energy mass shell
- B. Rotations
- C. Unitarity
- D. Spin one-half
- E. Spin zero
- F. Strong continuity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), induction.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.5, the massive one-particle states
  and the Wigner rotation. [ref: weinberg1995_qft1]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, pp. 184–193, the reduction of the unitary representations of the
  inhomogeneous Lorentz group to representations of the little group.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/184>.
  [ref: wigner_1939]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, p. 197. For a positive mass the little group acts by an irreducible
  representation of the rotation group, which fixes the spin.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) (n : ℕ)

/-!

## A. The spin `j` representation on the massive positive-energy mass shell

-/

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- The unitary action of the Poincaré cover for a particle of positive mass `m` and spin `n / 2`.
Here `c` is the speed of light and `ℏ` is the reduced Planck constant. -/
def inducedUnitaryRepresentationSpin :
    Representation ℂ ISL2C (Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :=
  inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinRepresentation c m n) continuous_spinRepresentation_apply
    (norm_spinRepresentation_apply hm.ne') μₘ

/-- At almost every momentum the action agrees with induction from the spin `n / 2`
representation of the rest momentum's little group. -/
lemma coeFn_inducedUnitaryRepresentationSpin (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n g f =ᵐ[μₘ]
      inducedRepresentation ℏ (standardBoost c hm) (spinRepresentation c m n) g f :=
  coeFn_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- The new spin state at the momentum `k` comes from the old one at the inverse-transformed
momentum. The matrix of the Wigner element in the basis of spin states acts on it, and the
translation phase multiplies it. -/
lemma coeFn_inducedUnitaryRepresentationSpin_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (LinearMap.toMatrix (spinStateBasis n) (spinStateBasis n)
            (homogeneousPolynomialRepresentation n
              (wignerElement (standardBoost c hm) g (toRestrictedLorentzGroup g⁻¹.lorentz • k))))
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin ℏ c hm n g f] with k hk
  rw [hk, inducedRepresentation_apply, spinRepresentation_apply]

/-- A translation by `a` contributes only the plane-wave phase at momentum `k`. The spin is
unchanged. Here `ℏ` is the reduced Planck constant. -/
lemma coeFn_inducedUnitaryRepresentationSpin_ofTranslation (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) f =ᵐ[μₘ]
      fun k => (Circle.exp (⟪(k : Vector 3), a⟫ₘ / ℏ) : ℂ) • f k :=
  coeFn_inducedUnitaryRepresentation_ofTranslation _ _ _ _ _ _ _ a f

/-!

## B. Rotations

-/

/-- Let `R` be a lifted rotation, an element of the little group `SU(2)` of the rest momentum.
At almost every momentum `k`, the new spin state is the spin `n / 2` representation of `R` acting
on the old spin state at the momentum `toRestrictedLorentzGroup R⁻¹ • k`. So a rotation turns the
spin of a moving particle as it turns the spin of the particle at rest. -/
lemma coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f =ᵐ[μₘ]
      fun k => spinRepresentation c m n ⟨R, hR⟩ (f (toRestrictedLorentzGroup R⁻¹ • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f] with k hk
  rw [hk, inducedRepresentation_standardBoost_ofSL2C_apply_of_mem hm ℏ _ hR]

/-- A rotation by `2 π` about any coordinate axis multiplies every state of spin `n / 2` by
`(-1) ^ n`. The lifted rotation is the matrix `-1`, which moves no momentum. So states of integer
spin come back to themselves after a full turn, and states of half-integer spin change sign. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis_two_pi (i : Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C (rotationAxis i (2 * Real.pi))) f =
      (-1 : ℂ) ^ n • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_ofSL2C_of_mem ℏ c hm n
    (rotationAxis_mem_comap_stabilizer_restMomentum hm.ne' i _) f,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k hk hk'
  rw [hk, hk', map_inv, toRestrictedLorentzGroup_rotationAxis_two_pi, inv_one, one_smul,
    spinRepresentation_rotationAxis_two_pi hm.ne', Pi.smul_apply]

/-- A rotation by `2 π` about any axis multiplies every massive state of spin `n / 2` by
`(-1) ^ n`. Here the axis is a unit vector `u`. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_axisAngleRotation_two_pi (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n
      (ofSL2C (axisAngleRotation u hu (2 * Real.pi))) f = (-1 : ℂ) ^ n • f := by
  rw [axisAngleRotation_two_pi, ← rotationAxis_two_pi 2,
    inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis_two_pi]

/-- Equivalent one-particle spaces of spins `n / 2` and `n' / 2`, for natural numbers `n` and
`n'`, have the same sign `(-1) ^ n = (-1) ^ n'` under the lifted rotation by `2 π`. Both spaces
have the same positive mass `m`. -/
lemma neg_one_pow_eq_of_inducedUnitaryRepresentationSpin_equiv {n' : ℕ}
    (e : (inducedUnitaryRepresentationSpin ℏ c hm n).Equiv
      (inducedUnitaryRepresentationSpin ℏ c hm n')) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ n' :=
  e.eq_of_forall_apply_eq_smul
    (inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis_two_pi ℏ c hm n 2)
    (inducedUnitaryRepresentationSpin_ofSL2C_rotationAxis_two_pi ℏ c hm n' 2)

/-!

## C. Unitarity

-/

/-- Poincaré transformations preserve the norm of a massive state of spin `n / 2`. -/
lemma norm_inducedUnitaryRepresentationSpin (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ‖inducedUnitaryRepresentationSpin ℏ c hm n g f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f

/-- Transition amplitudes between massive states of spin `n / 2` are Poincaré invariant. -/
lemma inner_inducedUnitaryRepresentationSpin (g : ISL2C)
    (f f' : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationSpin ℏ c hm n g f)
      (inducedUnitaryRepresentationSpin ℏ c hm n g f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentation _ _ _ _ _ _ _ g f f'

/-!

## D. Spin one-half

-/

/-- For a massive particle of spin one-half, the new spin state in `ℂ²` at the momentum `k` comes
from the old one at the inverse-transformed momentum. The `SL(2, ℂ)` matrix of the Wigner element
acts on it by matrix multiplication, and the translation phase multiplies it. -/
lemma coeFn_inducedUnitaryRepresentationSpin_one_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm 1 g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (wignerElement (standardBoost c hm) g (toRestrictedLorentzGroup g⁻¹.lorentz • k)).1
          (f (toRestrictedLorentzGroup g⁻¹.lorentz • k)) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin_eq_smul ℏ c hm 1 g f] with k hk
  rw [hk, toMatrix_homogeneousPolynomialRepresentation_one_eq_coe]

/-!

## E. Spin zero

-/

/-- For `n = 0` a Poincaré transformation `g` only relabels momenta and multiplies by the
translation phase. The single spin state is not turned. At almost every momentum `k`, the new wave
function is the translation phase times the old one at `toRestrictedLorentzGroup g⁻¹.lorentz • k`.
This is the same formula as for the scalar action
`Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinZero_eq_smul`. -/
lemma coeFn_inducedUnitaryRepresentationSpin_zero_eq_smul (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 1)) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm 0 g f =ᵐ[μₘ] fun k =>
      (translationPhase ℏ g (toRestrictedLorentzGroup g⁻¹.lorentz • k) : ℂ) •
        f (toRestrictedLorentzGroup g⁻¹.lorentz • k) := by
  filter_upwards [coeFn_inducedUnitaryRepresentationSpin ℏ c hm 0 g f] with k hk
  rw [hk, inducedRepresentation_apply, spinRepresentation_zero_apply]

/-- For `n = 0` the action on massive states of spin `n / 2` is the scalar action
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero`. The scalar wave function `f` is turned into
a wave function with values in `ℂ¹` by `Lorentz.ISL2C.inducedUnitaryRepresentationCongr`. It
applies the unitary equivalence `Lorentz.Vector.spinZeroEquiv` at each momentum. Transforming `f`
by the scalar action and then mapping it to `ℂ¹` gives the same as mapping it first and then
transforming it by the spin `0` action. -/
lemma inducedUnitaryRepresentationSpin_zero_inducedUnitaryRepresentationCongr (g : ISL2C)
    (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm 0 g
        (inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          (spinZeroEquiv c m) (norm_spinZeroEquiv_apply c m) continuous_snd (fun _ _ => rfl)
          continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ f) =
      inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
        (spinZeroEquiv c m) (norm_spinZeroEquiv_apply c m) continuous_snd (fun _ _ => rfl)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ
        (inducedUnitaryRepresentationSpinZero ℏ c hm g f) :=
  (inducedUnitaryRepresentationCongr_inducedUnitaryRepresentation _ _ _ _ _ _ _ _ _ _ g f).symm

/-!

## F. Strong continuity

-/

/-- A massive state of spin `n / 2` changes continuously with the lift `A` in `SL(2, ℂ)` of a
Lorentz transformation. -/
lemma continuous_inducedUnitaryRepresentationSpin_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    Continuous fun A : SL(2, ℂ) => inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C A) f :=
  continuous_inducedUnitaryRepresentation_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm)) f

/-- A massive state of spin `n / 2` transformed by `ofTranslation x.1 * ofSL2C x.2` depends
continuously on the translation four-vector `x.1` and the lift `x.2` of a Lorentz transformation
together. -/
lemma continuous_inducedUnitaryRepresentationSpin_ofTranslation_mul_ofSL2C
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    Continuous fun x : SpaceTime 3 × SL(2, ℂ) =>
      inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation x.1 * ofSL2C x.2) f :=
  continuous_inducedUnitaryRepresentation_ofTranslation_mul_ofSL2C _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm)) f

/-- A massive state of spin `n / 2` transformed by an element of the Poincaré cover depends
continuously on the element and the state together. -/
lemma continuous_inducedUnitaryRepresentationSpin_apply :
    Continuous fun x : ISL2C × Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ =>
      inducedUnitaryRepresentationSpin ℏ c hm n x.1 x.2 :=
  continuous_inducedUnitaryRepresentation_apply _ _ _ _ _ _ _
    (ae_of_all _ (continuousAt_coe_standardBoost hm))

end Lorentz.ISL2C
