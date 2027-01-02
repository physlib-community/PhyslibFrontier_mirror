/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ParitySpin
public import PhyslibFrontier.Relativity.Poincare.TimeReversalSpinZero
/-!

# Parity of massive spin-zero one-particle states

## i. Overview

Parity reflects space through the origin. It sends a particle moving with momentum `p⃗` to a
particle moving with momentum `-p⃗`, and keeps its energy. In quantum mechanics it acts by a unitary
operator. For a spinless particle this operator only reverses the momentum in the wave function. In
this module we build parity on the one-particle space of a particle of positive mass `m` and spin
zero, the space of `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero`, with complex wave
functions. Here `c` is the speed of light.

Parity is `Lorentz.ISL2C.paritySpinZero c hm`. The new wave function at each four-momentum is the
old wave function at the four-momentum with reversed momentum, `Lorentz.Vector.momentumReversal`.
Momentum reversal keeps the invariant measure `d³p / (2 p⁰)` on the mass shell, so parity keeps the
norm. A particle may also carry an intrinsic parity, a sign multiplying every state. Here it is
`1`, as for a scalar particle. Applying parity twice gives back every state.

Parity turns every Poincaré transformation into its reflection by parity. The reflected
transformation translates by the parity transform `LorentzGroup.parity • a` of the old translation
`a`, the four-vector with the same time component and the opposite spatial part. Its Lorentz part
is the parity conjugate `Lorentz.SL2C.parityConjugation`. So parity commutes with rotations and
reverses boosts. It turns the four-momentum operator `Lorentz.ISL2C.fourMomentumOperator` along `a`
into the one along `LorentzGroup.parity • a`. It commutes with time reversal
`Lorentz.ISL2C.timeReversalSpinZero`.

Parity of a state reflects its field `Lorentz.ISL2C.planeWaveIntegral` in space. The new field at
the event `x` is the old field at the reflected event `LorentzGroup.parity • x`. This is the usual
parity of a scalar field.

The same particle is described by the spin `0` states of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 0`, whose wave functions take values in
`ℂ¹`. The equivalence `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv` of the two
descriptions turns `paritySpinZero` into the parity `Lorentz.ISL2C.paritySpin` of spin `0`.

Parity is also defined for every induced representation, as `Lorentz.ISL2C.inducedUnitaryParity`.
For the trivial spin representation, built with the standard boosts and with the identity as the
`SL(2, ℂ)` matrix taking the rest momentum to its parity transform, it is `paritySpinZero`.

## ii. Key results

- `Lorentz.ISL2C.paritySpinZero` : parity of massive spin-zero states, a unitary operator.
- `Lorentz.ISL2C.coeFn_paritySpinZero` : the new wave function is the old one at the reversed
  momentum.
- `Lorentz.ISL2C.paritySpinZero_paritySpinZero` : applied twice it gives back every state.
- `Lorentz.ISL2C.paritySpinZero_inducedUnitaryRepresentationSpinZero` : parity turns every Poincaré
  transformation into its reflection by parity.
- `Lorentz.ISL2C.paritySpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_mem` : parity
  commutes with rotations.
- `Lorentz.ISL2C.paritySpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_isHermitian` :
  parity reverses pure boosts.
- `Lorentz.ISL2C.fourMomentumOperator_paritySpinZero` : parity turns the four-momentum operator
  along a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.paritySpinZero_timeReversalSpinZero` : parity commutes with time reversal.
- `Lorentz.ISL2C.planeWaveIntegral_paritySpinZero` : parity reflects the field of a state in space.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv_paritySpinZero` : on wave functions
  with values in `ℂ¹` it is the parity of spin `0`.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_trivial` : parity of Wigner's induced
  representation of the trivial spin representation, with the standard boosts, is this parity.

## iii. Table of contents

- A. Parity
- B. Poincaré transformations
- C. Four-momentum and time reversal
- D. The scalar field
- E. Wave functions with values in `ℂ¹`
- F. Parity of Wigner's induced representation

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on massive
  one-particle states, which reverses the momentum, and the conjugation of Poincaré transformations
  by parity. [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Quantum mechanics, parity as a unitary operator
  which reverses the momentum.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_mechanics>.
  [ref: wikipedia_parity_physics]
* Wikipedia contributors, Parity (physics), section Quantum field theory, the parity of a scalar
  field, which reflects its argument in space.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

local notation "hRev" => measurePreserving_momentumReversal (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-!

## A. Parity

-/

/-- Parity of the states of a particle of positive mass `m` and spin zero, with complex wave
functions. Here `c` is the speed of light. The new wave function at the four-momentum `k` is the old
wave function at the four-momentum with reversed momentum. It is unitary. -/
def paritySpinZero : Lp ℂ 2 μₘ ≃ₗᵢ[ℂ] Lp ℂ 2 μₘ :=
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofInvolutive (Lp.compMeasurePreservingₗ ℂ _ hR) fun f => by
      refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hR).trans ?_)
      filter_upwards [hR.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hR)]
        with k hk
      exact hk.trans (congrArg f (momentumReversal_momentumReversal k))
    norm_map' f := Lp.norm_compMeasurePreserving f hR }

/-- At almost every four-momentum `k`, the parity-transformed wave function of a massive spin-zero
state is the old wave function at the four-momentum with reversed momentum. -/
lemma coeFn_paritySpinZero (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm f =ᵐ[μₘ] fun k => f (momentumReversal _ k) :=
  Lp.coeFn_compMeasurePreserving f hRev

/-- Applying parity twice gives back every massive spin-zero state. -/
lemma paritySpinZero_paritySpinZero (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (paritySpinZero c hm f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinZero c hm (paritySpinZero c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpinZero c hm f)] with k h1 h2
  rw [h1, h2, momentumReversal_momentumReversal]

/-!

## B. Poincaré transformations

-/

/-- Parity turns every Poincaré transformation of massive spin-zero states into the one with the
parity-reflected translation and the parity-conjugated Lorentz part. -/
lemma paritySpinZero_inducedUnitaryRepresentationSpinZero (ℏ : ℝ) (g : ISL2C) (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm g f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm
        ⟨(LorentzGroup.parity : LorentzGroup 3) • g.translation,
          SL2C.parityConjugation g.lorentz⟩ (paritySpinZero c hm f) := by
  set b := (LorentzGroup.parity : LorentzGroup 3) • g.translation
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm g f),
    coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm _ (paritySpinZero c hm f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_paritySpinZero c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_trivial_apply, inducedRepresentation_trivial_apply, h4]
  exact congrArg₂ (· • ·)
    (congrArg _ (translationPhase_inv_lorentz_smul_momentumReversal ℏ g k))
    (congrArg f (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k))

/-- Parity turns a translation by the four-vector `a` of massive spin-zero states into the
translation by the parity transform of `a`. -/
lemma paritySpinZero_inducedUnitaryRepresentationSpinZero_ofTranslation (ℏ : ℝ) (a : SpaceTime 3)
    (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofTranslation a) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm
        (ofTranslation ((LorentzGroup.parity : LorentzGroup 3) • a)) (paritySpinZero c hm f) := by
  rw [paritySpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Parity commutes with every rotation in the little group `SU(2)` of a massive spin-zero
particle. -/
lemma paritySpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_mem (ℏ : ℝ) {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C R) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C R) (paritySpinZero c hm f) := by
  rw [paritySpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_mem_specialUnitaryGroup
    ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Parity turns every pure boost of massive spin-zero states, a Poincaré transformation whose
Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma paritySpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_isHermitian (ℏ : ℝ)
    {B : SL(2, ℂ)} (hB : B.1.IsHermitian) (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C B) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C B⁻¹) (paritySpinZero c hm f) := by
  rw [paritySpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_isHermitian hB)

/-!

## C. Four-momentum and time reversal

-/

/-- Parity sends the domain of the four-momentum operator along the four-vector `a` to the domain
of the one along the parity transform of `a`, for massive spin-zero states. -/
lemma paritySpinZero_mem_domain_fourMomentumOperator (a : SpaceTime 3) {f : Lp ℂ 2 μₘ}
    (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    paritySpinZero c hm f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving
    hRev).ae_eq ?_
  filter_upwards [coeFn_paritySpinZero c hm f] with k hk
  rw [Function.comp_apply, hk, minkowskiProduct_momentumReversal]

/-- Parity turns the four-momentum operator along the four-vector `a` into the one along the parity
transform of `a`, for massive spin-zero states. -/
lemma fourMomentumOperator_paritySpinZero (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := ℂ) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, paritySpinZero_mem_domain_fourMomentumOperator c hm a f.2⟩ =
      paritySpinZero c hm (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, paritySpinZero_mem_domain_fourMomentumOperator c hm a f.2⟩,
    coeFn_paritySpinZero c hm (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_paritySpinZero c hm f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, minkowskiProduct_momentumReversal]

/-- Parity commutes with time reversal on the states of a massive spin-zero particle. -/
lemma paritySpinZero_timeReversalSpinZero (f : Lp ℂ 2 μₘ) :
    paritySpinZero c hm (timeReversalSpinZero c hm f) =
      timeReversalSpinZero c hm (paritySpinZero c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinZero c hm (timeReversalSpinZero c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpinZero c hm f),
    coeFn_timeReversalSpinZero c hm (paritySpinZero c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpinZero c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-!

## D. The scalar field

-/

/-- Parity turns the field of a massive spin-zero state into the old field at the event reflected
in space. -/
lemma planeWaveIntegral_paritySpinZero (ℏ : ℝ) (f : Lp ℂ 2 μₘ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ μₘ ⇑(paritySpinZero c hm f) x =
      planeWaveIntegral ℏ μₘ ⇑f ((LorentzGroup.parity : LorentzGroup 3) • x) := by
  rw [planeWaveIntegral_congr_ae ℏ μₘ (coeFn_paritySpinZero c hm f)]
  exact planeWaveIntegral_momentumReversal ℏ μₘ hRev f x

/-!

## E. Wave functions with values in `ℂ¹`

-/

/-- Changing from complex wave functions to wave functions with values in `ℂ¹`, by
`inducedUnitaryRepresentationSpinZeroEquiv`, turns parity of massive spin-zero states into the
parity of spin `0`. -/
lemma inducedUnitaryRepresentationSpinZeroEquiv_paritySpinZero (ℏ : ℝ) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm (paritySpinZero c hm f) =
      paritySpin c hm 0 (inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm (paritySpinZero c hm f),
    coeFn_paritySpinZero c hm f,
    coeFn_paritySpin c hm 0 (inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f)]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-!

## F. Parity of Wigner's induced representation

-/

/-- Parity of massive spin-zero states is parity of Wigner's induced representation of the trivial
spin representation, built with the standard boosts and with the identity as the `SL(2, ℂ)` matrix
taking the rest momentum to its parity transform. -/
lemma inducedUnitaryParity_standardBoost_trivial
    (hJ : SL2C.toLorentzGroup 1 • (restMomentum c m : Lorentz.Vector 3) =
      (LorentzGroup.parity : LorentzGroup 3) • restMomentum c m) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ
        (Representation.trivial ℂ _ ℂ) continuous_snd (fun _ _ => rfl) μₘ hRev f =
      paritySpinZero c hm f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryParity_standardBoost hm hJ (Representation.trivial ℂ _ ℂ)
    continuous_snd (fun _ _ => rfl) μₘ hRev f, coeFn_paritySpinZero c hm f] with k h1 h2
  rw [h1, h2]

end Lorentz.ISL2C
