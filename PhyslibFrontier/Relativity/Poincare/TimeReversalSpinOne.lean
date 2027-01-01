/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ParitySpinOne
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneFlip
/-!

# Time reversal of massive one-particle states of spin one on polarization vectors

## i. Overview

Time reversal sends a particle moving with momentum `p⃗` and spin component `s` along an axis to a
particle moving with momentum `-p⃗` and spin component `-s`. It keeps the energy. In quantum
mechanics it acts by an antiunitary operator. A massive vector boson is described by the Proca
four-vector potential, and its polarization vector at rest is the spatial part of that potential.
The spatial part of a vector potential changes sign under time reversal, as a current does. In
this module we build time reversal on the one-particle space of a particle of positive mass `m`
and spin one, with complex polarization vectors in `ℂ³` as spin states. This is the space of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`. Here `c` is the speed of light.

Time reversal is `Lorentz.ISL2C.timeReversalSpinOne c hm`. At each four-momentum, the new
polarization vector is the spin flip `Lorentz.Vector.spinOneFlip` of the old polarization vector at
the four-momentum with reversed momentum, `Lorentz.Vector.momentumReversal`. The spin flip sends a
polarization vector to minus its complex conjugate. Momentum reversal keeps the invariant measure
`d³p / (2 p⁰)` on the mass shell, so the new wave function is again square integrable, with the
same norm. Applying time reversal twice gives back every state, as it must for integer spin.

Time reversal turns every Poincaré transformation into its time reversal, as on the states of spin
`j`. The time-reversed transformation translates by the old translation with opposite time
component. Its Lorentz part is the parity conjugate `Lorentz.SL2C.parityConjugation`. So time
reversal commutes with rotations and reverses boosts. It turns each spin operator
`Lorentz.ISL2C.spinOneOperator` into its negative. It turns the four-momentum operator
`Lorentz.ISL2C.fourMomentumOperator` along the four-vector `a` into the one along its parity
transform `LorentzGroup.parity • a`. It commutes with parity `Lorentz.ISL2C.paritySpinOne`.

The same particle is described by the spin `1` states of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 2`, with time reversal
`Lorentz.ISL2C.timeReversalSpin`. The change from polarization vectors to spin states is the
equivalence `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv`, which applies
`Lorentz.Vector.spinOneEquiv` at each momentum. It turns `timeReversalSpinOne` into that time
reversal.

Time reversal of a state reverses its real Proca field
`ElectromagneticPotential.procaPlaneWaveIntegral` in time, as a vector potential. The new field at
the event `x` is the parity transform of the old field at the event reflected in time,
`-(LorentzGroup.parity • x)`. Its time component is kept and its spatial components change sign.
The complex Proca field is also complex conjugated. The new field strength of the real Proca field
is minus the parity reflection of the old one, at the event reflected in time. So its electric
components, those with one time index, are kept. Its magnetic components, those with two spatial
indices, change sign. This is how time reversal acts on the electric and magnetic fields in
classical electromagnetism.

## ii. Key results

- `Lorentz.ISL2C.timeReversalSpinOne` : time reversal of massive states of spin one on
  polarization vectors, an antiunitary operator.
- `Lorentz.ISL2C.coeFn_timeReversalSpinOne` : the new polarization vector is the spin flip of the
  old one at the reversed momentum.
- `Lorentz.ISL2C.inner_timeReversalSpinOne_timeReversalSpinOne` : it turns overlaps into their
  complex conjugates.
- `Lorentz.ISL2C.timeReversalSpinOne_timeReversalSpinOne` : applied twice it gives back every
  state.
- `Lorentz.ISL2C.timeReversalSpinOne_inducedUnitaryRepresentationSpinOne` : time reversal turns
  every Poincaré transformation into its time reversal.
- `Lorentz.ISL2C.timeReversalSpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem` : time
  reversal commutes with rotations.
- `Lorentz.ISL2C.timeReversalSpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_isHermitian` :
  time reversal reverses pure boosts.
- `Lorentz.ISL2C.timeReversalSpinOne_spinOneOperator` : time reversal reverses the spin.
- `Lorentz.ISL2C.fourMomentumOperator_timeReversalSpinOne` : time reversal turns the four-momentum
  operator along a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.paritySpinOne_timeReversalSpinOne` : parity and time reversal commute.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv_timeReversalSpinOne` : on spin states it
  is the time reversal of spin `1`.
- `Lorentz.ISL2C.planeWaveIntegral_procaMomentumSpacePotential_timeReversalSpinOne` : time
  reversal conjugates the complex Proca field of a state and reverses it in time.
- `Lorentz.ISL2C.procaPlaneWaveIntegral_timeReversalSpinOne` : time reversal reverses the real
  Proca field of a state in time, as a vector potential.
- `Lorentz.ISL2C.toFieldStrength_procaPlaneWaveIntegral_timeReversalSpinOne` : time reversal turns
  the field strength of the real Proca field of a state into minus its parity reflection.
- `Lorentz.ISL2C.toFieldStrength_eval_procaPlaneWaveIntegral_timeReversalSpinOne` : time reversal
  keeps its electric components and reverses its magnetic components.

## iii. Table of contents

- A. Time reversal
- B. Poincaré transformations
- C. Spin, four-momentum and parity
- D. Polarization vectors and spin states
- E. The Proca field

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of time reversal on
  massive one-particle states, which reverses the momentum and flips the spin.
  [ref: weinberg1995_qft1]
* Wikipedia, T-symmetry, section Anti-unitary representation of time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Anti-unitary_representation_of_time_reversal>.
  [ref: wikipedia_t_symmetry]
* Wikipedia, T-symmetry, section Effect of time reversal on some variables of classical physics,
  subsection Odd, the vector potential changes sign under time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Odd>. [ref: wikipedia_t_symmetry]
* Wikipedia, T-symmetry, section Effect of time reversal on some variables of classical physics,
  subsections Even and Odd. The electric field is kept by time reversal and the magnetic field
  changes sign. <https://en.wikipedia.org/wiki/T-symmetry#Even>. [ref: wikipedia_t_symmetry]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector MeasureTheory MatrixGroups Electromagnetism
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

/-- Time reversal of the states of a particle of positive mass `m` and spin one, with complex
polarization vectors as spin states. Here `c` is the speed of light. The new polarization vector
at the four-momentum `k` is the spin flip of the old polarization vector at the four-momentum with
reversed momentum. It is antiunitary. -/
def timeReversalSpinOne :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ ≃ₗᵢ⋆[ℂ] Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ :=
  let J : EuclideanSpace ℂ (Fin 3) →SL[starRingEnd ℂ] EuclideanSpace ℂ (Fin 3) :=
    spinOneFlip.toContinuousLinearEquiv.toContinuousLinearMap
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofLinearMap
      ((J.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      ((J.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      (J.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J spinOneFlip_spinOneFlip hR hR
        momentumReversal_momentumReversal)
      (J.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J spinOneFlip_spinOneFlip hR hR
        momentumReversal_momentumReversal)
    norm_map' f := (ContinuousLinearMap.norm_compLp_of_isometry spinOneFlip.isometry _).trans
      (Lp.norm_compMeasurePreserving f hR) }

/-- At almost every four-momentum `k`, the time-reversed polarization vector is the spin flip of
the old polarization vector at the four-momentum with reversed momentum. -/
lemma coeFn_timeReversalSpinOne (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm f =ᵐ[μₘ] fun k => spinOneFlip (f (momentumReversal _ k)) :=
  ContinuousLinearMap.coeFn_compLpₗ_comp_compMeasurePreservingₗ _ hRev f

/-- Time reversal turns the overlap of two massive states of spin one into its complex
conjugate. -/
lemma inner_timeReversalSpinOne_timeReversalSpinOne (f g : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inner ℂ (timeReversalSpinOne c hm f) (timeReversalSpinOne c hm g) = inner ℂ g f := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc ∫ k, inner ℂ ((timeReversalSpinOne c hm f) k) ((timeReversalSpinOne c hm g) k) ∂μₘ
      = ∫ k, inner ℂ (g (momentumReversal _ k)) (f (momentumReversal _ k)) ∂μₘ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_timeReversalSpinOne c hm f, coeFn_timeReversalSpinOne c hm g]
          with k hf hg
        rw [hf, hg, inner_spinOneFlip_spinOneFlip]
    _ = ∫ k, inner ℂ (g k) (f k) ∂μₘ :=
        (hRev).integral_comp' fun k => inner ℂ (g k) (f k)

/-- Applying time reversal twice gives back every massive state of spin one. -/
lemma timeReversalSpinOne_timeReversalSpinOne (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (timeReversalSpinOne c hm f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpinOne c hm (timeReversalSpinOne c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpinOne c hm f)] with k h1 h2
  rw [h1, h2, momentumReversal_momentumReversal, spinOneFlip_spinOneFlip]

/-!

## B. Poincaré transformations

-/

/-- Time reversal turns every Poincaré transformation of massive states of spin one into the one
with the time-reversed translation and the parity-conjugated Lorentz part. -/
lemma timeReversalSpinOne_inducedUnitaryRepresentationSpinOne (ℏ : ℝ) (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm g f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm
        ⟨-((LorentzGroup.parity : LorentzGroup 3) • g.translation),
          SL2C.parityConjugation g.lorentz⟩ (timeReversalSpinOne c hm f) := by
  set b := -((LorentzGroup.parity : LorentzGroup 3) • g.translation)
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f),
    coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm _ (timeReversalSpinOne c hm f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_timeReversalSpinOne c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_apply, inducedRepresentation_apply, h4,
    LinearIsometryEquiv.map_smulₛₗ, ← spinOneRepresentation_spinOneFlip hm.ne']
  exact congrArg₂ (· • ·)
    (by rw [← Circle.coe_inv_eq_conj, translationPhase_neg_inv_lorentz_smul_momentumReversal])
    (congrArg₂ (fun A v => spinOneRepresentation c hm.ne' A (spinOneFlip v))
      (Subtype.ext (wignerElement_standardBoost_inv_lorentz_smul_momentumReversal hm g b k))
      (congrArg f (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k)))

/-- Time reversal turns a translation by the four-vector `a` of massive states of spin one into
the translation by the time-reversed four-vector, with opposite time component and the same
spatial part. -/
lemma timeReversalSpinOne_inducedUnitaryRepresentationSpinOne_ofTranslation (ℏ : ℝ)
    (a : SpaceTime 3) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm
        (ofTranslation (-((LorentzGroup.parity : LorentzGroup 3) • a)))
        (timeReversalSpinOne c hm f) := by
  rw [timeReversalSpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Time reversal commutes with every rotation in the little group `SU(2)` of a massive particle of
spin one. -/
lemma timeReversalSpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem (ℏ : ℝ)
    {R : SL(2, ℂ)} (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) (timeReversalSpinOne c hm f) := by
  rw [timeReversalSpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_mem_specialUnitaryGroup
      ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Time reversal turns every pure boost of massive states of spin one, a Poincaré transformation
whose Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma timeReversalSpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_isHermitian (ℏ : ℝ)
    {B : SL(2, ℂ)} (hB : B.1.IsHermitian) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C B) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C B⁻¹) (timeReversalSpinOne c hm f) := by
  rw [timeReversalSpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_isHermitian hB)

/-!

## C. Spin, four-momentum and parity

-/

/-- Time reversal turns the spin operator along each coordinate axis of a massive particle of spin
one into its negative. -/
lemma timeReversalSpinOne_spinOneOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    timeReversalSpinOne c hm (spinOneOperator μₘ i f) =
      -spinOneOperator μₘ i (timeReversalSpinOne c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpinOne c hm (spinOneOperator μₘ i f),
    (hRev).quasiMeasurePreserving.ae (coeFn_spinOneOperator μₘ i f),
    Lp.coeFn_neg (spinOneOperator μₘ i (timeReversalSpinOne c hm f)),
    coeFn_spinOneOperator μₘ i (timeReversalSpinOne c hm f),
    coeFn_timeReversalSpinOne c hm f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.neg_apply, h4, h5, spinOneFlip_toEuclideanCLM_spinOneMatrix_apply]

/-- Time reversal sends the domain of the four-momentum operator along the four-vector `a` to the
domain of the one along the parity transform of `a`, for massive states of spin one. -/
lemma timeReversalSpinOne_mem_domain_fourMomentumOperator (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ} (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    timeReversalSpinOne c hm f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (ContinuousLinearMap.comp_memLp'
    spinOneFlip.toContinuousLinearEquiv.toContinuousLinearMap
    (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving hRev)).ae_eq ?_
  filter_upwards [coeFn_timeReversalSpinOne c hm f] with k hk
  rw [Function.comp_apply, Function.comp_apply, hk, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.map_smulₛₗ,
    minkowskiProduct_momentumReversal, Complex.conj_ofReal]

/-- Time reversal turns the four-momentum operator along the four-vector `a` into the one along
the parity transform of `a`, for massive states of spin one. -/
lemma fourMomentumOperator_timeReversalSpinOne (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin 3)) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, timeReversalSpinOne_mem_domain_fourMomentumOperator c hm a f.2⟩ =
      timeReversalSpinOne c hm (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, timeReversalSpinOne_mem_domain_fourMomentumOperator c hm a f.2⟩,
    coeFn_timeReversalSpinOne c hm (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_timeReversalSpinOne c hm f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, LinearIsometryEquiv.map_smulₛₗ, minkowskiProduct_momentumReversal,
    Complex.conj_ofReal]

/-- Parity commutes with time reversal on the states of a massive particle of spin one. -/
lemma paritySpinOne_timeReversalSpinOne (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (timeReversalSpinOne c hm f) =
      timeReversalSpinOne c hm (paritySpinOne c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinOne c hm (timeReversalSpinOne c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpinOne c hm f),
    coeFn_timeReversalSpinOne c hm (paritySpinOne c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpinOne c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_neg]

/-!

## D. Polarization vectors and spin states

-/

/-- Changing from polarization vectors to spin states, by `spinOneEquiv` at each momentum, turns
time reversal of massive states of spin one into the time reversal of spin `1`. -/
lemma inducedUnitaryRepresentationSpinOneEquiv_timeReversalSpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneEquiv ℏ c hm (timeReversalSpinOne c hm f) =
      timeReversalSpin c hm 2 (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOneEquiv ℏ c hm
      (timeReversalSpinOne c hm f),
    coeFn_timeReversalSpinOne c hm f,
    coeFn_timeReversalSpin c hm 2 (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f)]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact spinOneEquiv_spinOneFlip hm.ne' _

/-!

## E. The Proca field

-/

/-- Time reversal turns the complex Proca field of a massive state of spin one into the complex
conjugate of the parity-reflected field at the event reflected in time. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_timeReversalSpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ μₘ (fun k => procaMomentumSpacePotential (standardBoost c hm)
        ⇑(timeReversalSpinOne c hm f) k μ) x =
      (minkowskiMatrix μ μ : ℂ) * starRingEnd ℂ (planeWaveIntegral ℏ μₘ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ⇑f k μ)
        (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  rw [planeWaveIntegral_congr_ae ℏ μₘ (φ := fun k => procaMomentumSpacePotential
    (standardBoost c hm) (fun k => spinOneFlip (f (momentumReversal _ k))) k μ)
    ((coeFn_timeReversalSpinOne c hm f).mono fun k hk => by
      simp only [procaMomentumSpacePotential_def, hk])]
  exact planeWaveIntegral_procaMomentumSpacePotential_standardBoost_spinOneFlip_momentumReversal
    hm ℏ hRev f x μ

/-- Time reversal turns the real Proca field of a massive state of spin one into the parity
reflection of the old field at the event reflected in time, as for a vector potential. -/
lemma procaPlaneWaveIntegral_timeReversalSpinOne (ℏ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (x : SpaceTime 3) :
    ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(timeReversalSpinOne c hm f) x =
      (LorentzGroup.parity : LorentzGroup 3) •
        ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f (-((LorentzGroup.parity : LorentzGroup 3) • x)) := by
  rw [ElectromagneticPotential.procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (coeFn_timeReversalSpinOne c hm f)]
  exact ElectromagneticPotential.procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal
    ℏ μₘ hm hRev f x

open ElectromagneticPotential in
/-- Time reversal turns the field strength of the real Proca field of a massive state of spin one
into minus its parity reflection at the event reflected in time. -/
lemma toFieldStrength_procaPlaneWaveIntegral_timeReversalSpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf₁ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ) (x : SpaceTime 3) :
    (ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(timeReversalSpinOne c hm f)).toFieldStrength x =
      -((LorentzGroup.parity : LorentzGroup 3) •
        (ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f).toFieldStrength (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  have hL := measurable_coe_standardBoost (c := c) hm
  have hf := Lp.aestronglyMeasurable f
  rw [ElectromagneticPotential.procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (coeFn_timeReversalSpinOne c hm f)]
  exact toFieldStrength_procaPlaneWaveIntegral_standardBoost_spinOneFlip_momentumReversal ℏ μₘ hm
    hRev (integrable_procaMomentumSpacePotential _ hm.ne' hL hf hf₁)
    (by simpa using integrable_pow_mul_norm_procaMomentumSpacePotential _ hm.ne' hL hf (n := 1) hf₂)
    x

open TensorSpecies.Tensor (toScalar) in
/-- Time reversal keeps the electric components of the field strength of the real Proca field of a
massive state of spin one and reverses its magnetic components. -/
lemma toFieldStrength_eval_procaPlaneWaveIntegral_timeReversalSpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf₁ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {(ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(timeReversalSpinOne c hm f)).toFieldStrength x | [μ] [ν]}ᵀ =
      -(minkowskiMatrix μ μ * minkowskiMatrix ν ν *
        toScalar {(ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f).toFieldStrength (-((LorentzGroup.parity : LorentzGroup 3) • x)) | [μ] [ν]}ᵀ) := by
  rw [toFieldStrength_procaPlaneWaveIntegral_timeReversalSpinOne c hm ℏ f hf₁ hf₂,
    Lorentz.Vector.toScalar_eval_eval_eq_tensorProduct_repr, map_neg, _root_.neg_apply,
    ← Lorentz.Vector.toScalar_eval_eval_eq_tensorProduct_repr,
    ElectromagneticPotential.parity_smul_toFieldStrength_eval]

end Lorentz.ISL2C
