/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinZero
public import PhyslibFrontier.Relativity.Poincare.TimeReversalSpin
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinZeroEquiv
public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
public import PhyslibFrontier.Relativity.Poincare.PlaneWaveIntegral
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
/-!

# Time reversal of massive spin-zero one-particle states

## i. Overview

Time reversal sends a particle moving with momentum `p⃗` to a particle moving with momentum `-p⃗`,
and keeps its energy. In quantum mechanics it acts by an antiunitary operator, which turns every
transition amplitude into its complex conjugate. For a spinless particle this operator is simply
complex conjugation of the wave function, after the momentum is reversed. In this module we build
time reversal on the one-particle space of a particle of positive mass `m` and spin zero, the
space of `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero`. Here `c` is the speed of light.

Time reversal is `Lorentz.ISL2C.timeReversalSpinZero c hm`. The new wave function at each
four-momentum is the complex conjugate of the old wave function at the four-momentum with reversed
momentum, `Lorentz.Vector.momentumReversal`. Momentum reversal keeps the invariant measure
`d³p / (2 p⁰)` on the mass shell, so the new wave function is again square integrable, with the
same norm. Applying time reversal twice gives back every state.

Time reversal turns every Poincaré transformation into its time reversal. The time-reversed
transformation translates by the old translation with opposite time component. Its Lorentz part
is the parity conjugate `Lorentz.SL2C.parityConjugation`. So time reversal commutes with rotations
and reverses boosts. It turns the four-momentum operator `Lorentz.ISL2C.fourMomentumOperator`
along the four-vector `a` into the one along its parity transform `LorentzGroup.parity • a`. So it
keeps the energy and reverses the momentum.

Time reversal of a state reverses its field `Lorentz.ISL2C.planeWaveIntegral` in time. The new
field at the event `x` is the complex conjugate of the old field at the event reflected in time,
`-(LorentzGroup.parity • x)`. This is the usual time reversal of a complex scalar field.

The same particle is described by the spin `0` states of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 0`, whose wave functions take values in
`ℂ¹`. The equivalence `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv` of the two
descriptions turns `timeReversalSpinZero` into the time reversal `Lorentz.ISL2C.timeReversalSpin`
of spin `0`.

## ii. Key results

- `Lorentz.ISL2C.timeReversalSpinZero` : time reversal of massive spin-zero states, an antiunitary
  operator.
- `Lorentz.ISL2C.coeFn_timeReversalSpinZero` : the new wave function is the complex conjugate of
  the old one at the reversed momentum.
- `Lorentz.ISL2C.inner_timeReversalSpinZero_timeReversalSpinZero` : it turns overlaps into their
  complex conjugates.
- `Lorentz.ISL2C.timeReversalSpinZero_timeReversalSpinZero` : applied twice it gives back every
  state.
- `Lorentz.ISL2C.timeReversalSpinZero_inducedUnitaryRepresentationSpinZero` : time reversal turns
  every Poincaré transformation into its time reversal.
- `Lorentz.ISL2C.timeReversalSpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_mem` : time
  reversal commutes with rotations.
- `Lorentz.ISL2C.timeReversalSpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_isHermitian` :
  time reversal reverses pure boosts.
- `Lorentz.ISL2C.fourMomentumOperator_timeReversalSpinZero` : time reversal turns the
  four-momentum operator along a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.planeWaveIntegral_timeReversalSpinZero` : time reversal conjugates the field of a
  state and reverses it in time.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv_timeReversalSpinZero` : on wave
  functions with values in `ℂ¹` it is the time reversal of spin `0`.

## iii. Table of contents

- A. Time reversal
- B. Poincaré transformations
- C. Four-momentum
- D. The scalar field
- E. Wave functions with values in `ℂ¹`

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of time reversal on
  massive one-particle states, which reverses the momentum. [ref: weinberg1995_qft1]
* Wikipedia, T-symmetry, section Anti-unitary representation of time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Anti-unitary_representation_of_time_reversal>.
  [ref: wikipedia_t_symmetry]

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

## A. Time reversal

-/

/-- Time reversal of the states of a particle of positive mass `m` and spin zero. Here `c` is the
speed of light. The new wave function at the four-momentum `k` is the complex conjugate of the old
wave function at the four-momentum with reversed momentum. It is antiunitary. -/
def timeReversalSpinZero : Lp ℂ 2 μₘ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μₘ :=
  let J : ℂ →SL[starRingEnd ℂ] ℂ := (starₗᵢ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let J' : ℂ →SL[starRingEnd ℂ] ℂ := (starₗᵢ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofLinearMap
      ((J.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      ((J'.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      (J.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J' (starₗᵢ ℂ).apply_symm_apply hR hR
        momentumReversal_momentumReversal)
      (J'.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J (starₗᵢ ℂ).symm_apply_apply hR hR
        momentumReversal_momentumReversal)
    norm_map' f := (ContinuousLinearMap.norm_compLp_of_isometry (starₗᵢ ℂ).isometry _).trans
      (Lp.norm_compMeasurePreserving f hR) }

/-- At almost every four-momentum `k`, the time-reversed wave function is the complex conjugate of
the old wave function at the four-momentum with reversed momentum. -/
lemma coeFn_timeReversalSpinZero (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm f =ᵐ[μₘ] fun k => starRingEnd ℂ (f (momentumReversal _ k)) := by
  have h : timeReversalSpinZero c hm f =ᵐ[μₘ] fun k =>
      (starₗᵢ ℂ).toContinuousLinearEquiv.toContinuousLinearMap (f (momentumReversal _ k)) :=
    ContinuousLinearMap.coeFn_compLpₗ_comp_compMeasurePreservingₗ _ hRev f
  filter_upwards [h] with k hk
  rw [hk, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    starₗᵢ_apply, Complex.star_def]

/-- Time reversal turns the overlap of two massive spin-zero states into its complex conjugate. -/
lemma inner_timeReversalSpinZero_timeReversalSpinZero (f g : Lp ℂ 2 μₘ) :
    inner ℂ (timeReversalSpinZero c hm f) (timeReversalSpinZero c hm g) = inner ℂ g f := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc ∫ k, inner ℂ ((timeReversalSpinZero c hm f) k) ((timeReversalSpinZero c hm g) k) ∂μₘ
      = ∫ k, inner ℂ (g (momentumReversal _ k)) (f (momentumReversal _ k)) ∂μₘ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_timeReversalSpinZero c hm f, coeFn_timeReversalSpinZero c hm g]
          with k hf hg
        rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    _ = ∫ k, inner ℂ (g k) (f k) ∂μₘ :=
        (hRev).integral_comp' fun k => inner ℂ (g k) (f k)

/-- Applying time reversal twice gives back every massive spin-zero state. -/
lemma timeReversalSpinZero_timeReversalSpinZero (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm (timeReversalSpinZero c hm f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpinZero c hm (timeReversalSpinZero c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpinZero c hm f)] with k h1 h2
  rw [h1, h2, momentumReversal_momentumReversal, Complex.conj_conj]

/-!

## B. Poincaré transformations

-/

/-- Time reversal turns every Poincaré transformation of massive spin-zero states into the one
with the time-reversed translation and the parity-conjugated Lorentz part. -/
lemma timeReversalSpinZero_inducedUnitaryRepresentationSpinZero (ℏ : ℝ) (g : ISL2C)
    (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm g f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm
        ⟨-((LorentzGroup.parity : LorentzGroup 3) • g.translation),
          SL2C.parityConjugation g.lorentz⟩ (timeReversalSpinZero c hm f) := by
  set b := -((LorentzGroup.parity : LorentzGroup 3) • g.translation)
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm g f),
    coeFn_inducedUnitaryRepresentationSpinZero ℏ c hm _ (timeReversalSpinZero c hm f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_timeReversalSpinZero c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_trivial_apply, inducedRepresentation_trivial_apply, h4,
    smul_eq_mul, smul_eq_mul, map_mul]
  exact congrArg₂ (· * ·)
    (by rw [← Circle.coe_inv_eq_conj, translationPhase_neg_inv_lorentz_smul_momentumReversal])
    (congrArg (fun p => starRingEnd ℂ (f p))
      (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k))

/-- Time reversal turns a translation by the four-vector `a` of massive spin-zero states into the
translation by the time-reversed four-vector, with opposite time component and the same spatial
part. -/
lemma timeReversalSpinZero_inducedUnitaryRepresentationSpinZero_ofTranslation (ℏ : ℝ)
    (a : SpaceTime 3) (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofTranslation a) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm
        (ofTranslation (-((LorentzGroup.parity : LorentzGroup 3) • a)))
        (timeReversalSpinZero c hm f) := by
  rw [timeReversalSpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Time reversal commutes with every rotation in the little group `SU(2)` of a massive spin-zero
particle. -/
lemma timeReversalSpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_mem (ℏ : ℝ)
    {R : SL(2, ℂ)} (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C R) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C R) (timeReversalSpinZero c hm f) := by
  rw [timeReversalSpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_mem_specialUnitaryGroup
      ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Time reversal turns every pure boost of massive spin-zero states, a Poincaré transformation
whose Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma timeReversalSpinZero_inducedUnitaryRepresentationSpinZero_ofSL2C_of_isHermitian (ℏ : ℝ)
    {B : SL(2, ℂ)} (hB : B.1.IsHermitian) (f : Lp ℂ 2 μₘ) :
    timeReversalSpinZero c hm (inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C B) f) =
      inducedUnitaryRepresentationSpinZero ℏ c hm (ofSL2C B⁻¹) (timeReversalSpinZero c hm f) := by
  rw [timeReversalSpinZero_inducedUnitaryRepresentationSpinZero]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_isHermitian hB)

/-!

## C. Four-momentum

-/

/-- Time reversal sends the domain of the four-momentum operator along the four-vector `a` to the
domain of the one along the parity transform of `a`, for massive spin-zero states. -/
lemma timeReversalSpinZero_mem_domain_fourMomentumOperator (a : SpaceTime 3) {f : Lp ℂ 2 μₘ}
    (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    timeReversalSpinZero c hm f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (ContinuousLinearMap.comp_memLp'
    (starₗᵢ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving hRev)).ae_eq ?_
  filter_upwards [coeFn_timeReversalSpinZero c hm f] with k hk
  rw [Function.comp_apply, Function.comp_apply, hk, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.map_smulₛₗ,
    minkowskiProduct_momentumReversal, Complex.conj_ofReal, starₗᵢ_apply, Complex.star_def]

/-- Time reversal turns the four-momentum operator along the four-vector `a` into the one along
the parity transform of `a`, for massive spin-zero states. -/
lemma fourMomentumOperator_timeReversalSpinZero (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := ℂ) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, timeReversalSpinZero_mem_domain_fourMomentumOperator c hm a f.2⟩ =
      timeReversalSpinZero c hm (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, timeReversalSpinZero_mem_domain_fourMomentumOperator c hm a f.2⟩,
    coeFn_timeReversalSpinZero c hm (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_timeReversalSpinZero c hm f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, smul_eq_mul, map_mul, minkowskiProduct_momentumReversal,
    Complex.conj_ofReal]

/-!

## D. The scalar field

-/

/-- Time reversal turns the field of a massive spin-zero state into the complex conjugate of the
old field at the event reflected in time. -/
lemma planeWaveIntegral_timeReversalSpinZero (ℏ : ℝ) (f : Lp ℂ 2 μₘ) (x : SpaceTime 3) :
    planeWaveIntegral ℏ μₘ ⇑(timeReversalSpinZero c hm f) x =
      starRingEnd ℂ
        (planeWaveIntegral ℏ μₘ ⇑f (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  rw [planeWaveIntegral_congr_ae ℏ μₘ (coeFn_timeReversalSpinZero c hm f)]
  exact planeWaveIntegral_star_momentumReversal ℏ μₘ hRev f x

/-!

## E. Wave functions with values in `ℂ¹`

-/

/-- Changing from complex wave functions to wave functions with values in `ℂ¹`, by
`inducedUnitaryRepresentationSpinZeroEquiv`, turns time reversal of massive spin-zero states into
the time reversal of spin `0`. -/
lemma inducedUnitaryRepresentationSpinZeroEquiv_timeReversalSpinZero (ℏ : ℝ) (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm (timeReversalSpinZero c hm f) =
      timeReversalSpin c hm 0 (inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm
      (timeReversalSpinZero c hm f), coeFn_timeReversalSpinZero c hm f,
    coeFn_timeReversalSpin c hm 0 (inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f)]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, spinFlip_zero_spinZeroEquiv, Complex.star_def]

end Lorentz.ISL2C
