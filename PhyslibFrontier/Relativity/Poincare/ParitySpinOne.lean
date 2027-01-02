/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ParitySpin
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOneEquiv
public import PhyslibFrontier.Relativity.Poincare.SpinOneOperator
public import PhyslibFrontier.Relativity.Poincare.ProcaMomentumSpacePotential.ProcaPlaneWaveIntegral
/-!

# Parity of massive one-particle states of spin one on polarization vectors

## i. Overview

Parity reflects space through the origin. It reverses the momentum of a particle and keeps its
energy and its spin. A particle may also carry an intrinsic parity, a sign multiplying every state.
A massive vector boson is described by a polar four-vector field, the Proca field. Its
polarization vector at rest is an ordinary spatial vector, and parity reverses it. So its intrinsic
parity is `-1`. In this module we build parity with this sign on the one-particle
space of a particle of positive mass `m` and spin one, with complex polarization vectors in `ℂ³` as
spin states. This is the space of `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`. Here `c` is
the speed of light.

Parity is `Lorentz.ISL2C.paritySpinOne c hm`. The new polarization vector at each four-momentum is
minus the old polarization vector at the four-momentum with reversed momentum,
`Lorentz.Vector.momentumReversal`. Momentum reversal keeps the invariant measure `d³p / (2 p⁰)` on
the mass shell, so parity is unitary. Applying it twice gives back every state.

Parity turns every Poincaré transformation into its reflection by parity, as on the states of spin
`j`. The reflected transformation translates by the parity transform of the old translation, and
its Lorentz part is the parity conjugate `Lorentz.SL2C.parityConjugation`. So parity commutes with
rotations and reverses boosts. It commutes with every spin operator `Lorentz.ISL2C.spinOneOperator`.
It turns the four-momentum operator along the four-vector `a` into the one along its parity
transform `LorentzGroup.parity • a`.

The same particle is described by the spin `1` states of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 2`. There parity
`Lorentz.ISL2C.paritySpin` has intrinsic parity `1`. The change from polarization vectors to spin
states is the equivalence `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv`, which applies
`Lorentz.Vector.spinOneEquiv` at each momentum. It turns `paritySpinOne` into minus that parity.
So the two differ only by the intrinsic parity.

The intrinsic parity `-1` is the one of the Proca field. Parity of a state reflects its real Proca
field `ElectromagneticPotential.procaPlaneWaveIntegral` as a polar four-vector
field. The new field at the event `x` is the parity transform of the old field at the reflected
event `LorentzGroup.parity • x`. Its time component is kept and its spatial components change sign.
The field strength of the real Proca field is reflected by parity as a tensor field. Its electric
components, those with one time index, change sign. Its magnetic components, those with two
spatial indices, are kept. This is how parity acts on the electric and magnetic fields in
classical electromagnetism.

Parity is also defined for every induced representation, as `Lorentz.ISL2C.inducedUnitaryParity`.
Built with the standard boosts and with the identity as the `SL(2, ℂ)` matrix taking the rest
momentum to its parity transform, it has intrinsic parity `1`. On polarization vectors it is minus
`paritySpinOne`.

## ii. Key results

- `Lorentz.ISL2C.paritySpinOne` : parity of massive states of spin one on polarization vectors, a
  unitary operator.
- `Lorentz.ISL2C.coeFn_paritySpinOne` : the new polarization vector is minus the old one at the
  reversed momentum.
- `Lorentz.ISL2C.paritySpinOne_paritySpinOne` : applied twice it gives back every state.
- `Lorentz.ISL2C.paritySpinOne_inducedUnitaryRepresentationSpinOne` : parity turns every Poincaré
  transformation into its reflection by parity.
- `Lorentz.ISL2C.paritySpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem` : parity
  commutes with rotations.
- `Lorentz.ISL2C.paritySpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_isHermitian` :
  parity reverses pure boosts.
- `Lorentz.ISL2C.paritySpinOne_spinOneOperator` : parity keeps the spin.
- `Lorentz.ISL2C.fourMomentumOperator_paritySpinOne` : parity turns the four-momentum operator
  along a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv_paritySpinOne` : on spin states it is
  minus the parity of spin `1`.
- `Lorentz.ISL2C.procaPlaneWaveIntegral_paritySpinOne` : parity reflects the real Proca field of a
  state as a polar four-vector field.
- `Lorentz.ISL2C.toFieldStrength_procaPlaneWaveIntegral_paritySpinOne` : parity reflects the field
  strength of the real Proca field of a state as a tensor field.
- `Lorentz.ISL2C.toFieldStrength_eval_procaPlaneWaveIntegral_paritySpinOne` : parity reverses its
  electric components and keeps its magnetic components.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_spinOneRepresentation` : parity of Wigner's
  induced representation, with the standard boosts, is minus this parity.

## iii. Table of contents

- A. Parity
- B. Poincaré transformations
- C. Spin and four-momentum
- D. Polarization vectors and spin states
- E. The Proca field
- F. Parity of Wigner's induced representation

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on massive
  one-particle states, which reverses the momentum and keeps the spin, up to an intrinsic parity.
  [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Quantum mechanics, parity as a unitary operator
  which reverses the momentum and keeps the angular momentum.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_mechanics>.
  [ref: wikipedia_parity_physics]
* Wikipedia contributors, Parity (physics), section Quantum field theory, the odd intrinsic parity
  of vector bosons. <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]
* Wikipedia contributors, Parity (physics), section Effect of spatial inversion on some variables
  of classical physics, subsections Odd and Even. The electric field changes sign under parity and
  the magnetic field is kept. <https://en.wikipedia.org/wiki/Parity_(physics)#Odd>.
  [ref: wikipedia_parity_physics]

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

## A. Parity

-/

/-- Parity of the states of a particle of positive mass `m` and spin one, with complex polarization
vectors as spin states. Here `c` is the speed of light. The new polarization vector at the
four-momentum `k` is minus the old polarization vector at the four-momentum with reversed momentum,
so the intrinsic parity is `-1`. It is unitary. -/
def paritySpinOne :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ :=
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofInvolutive (-Lp.compMeasurePreservingₗ ℂ _ hR) fun f => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
      refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hR).trans ?_)
      filter_upwards [hR.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hR)]
        with k hk
      exact hk.trans (congrArg f (momentumReversal_momentumReversal k))
    norm_map' f := (norm_neg _).trans (Lp.norm_compMeasurePreserving f hR) }

lemma paritySpinOne_apply (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm f = -Lp.compMeasurePreserving _ hRev f := rfl

/-- At almost every four-momentum `k`, the parity-transformed polarization vector is minus the old
polarization vector at the four-momentum with reversed momentum. -/
lemma coeFn_paritySpinOne (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm f =ᵐ[μₘ] fun k => -f (momentumReversal _ k) := by
  rw [paritySpinOne_apply]
  filter_upwards [Lp.coeFn_neg (Lp.compMeasurePreserving _ hRev f),
    Lp.coeFn_compMeasurePreserving f hRev] with k h1 h2
  rw [h1, Pi.neg_apply, h2, Function.comp_apply]

/-- Applying parity twice gives back every massive state of spin one. -/
lemma paritySpinOne_paritySpinOne (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (paritySpinOne c hm f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinOne c hm (paritySpinOne c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpinOne c hm f)] with k h1 h2
  rw [h1, h2, momentumReversal_momentumReversal, neg_neg]

/-!

## B. Poincaré transformations

-/

/-- Parity turns every Poincaré transformation of massive states of spin one into the one with the
parity-reflected translation and the parity-conjugated Lorentz part. -/
lemma paritySpinOne_inducedUnitaryRepresentationSpinOne (ℏ : ℝ) (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm g f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm
        ⟨(LorentzGroup.parity : LorentzGroup 3) • g.translation,
          SL2C.parityConjugation g.lorentz⟩ (paritySpinOne c hm f) := by
  set b := (LorentzGroup.parity : LorentzGroup 3) • g.translation
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm g f),
    coeFn_inducedUnitaryRepresentationSpinOne ℏ c hm _ (paritySpinOne c hm f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_paritySpinOne c hm f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_apply, inducedRepresentation_apply, h4, map_neg,
    _root_.smul_neg]
  exact congrArg Neg.neg (congrArg₂ (· • ·)
    (congrArg _ (translationPhase_inv_lorentz_smul_momentumReversal ℏ g k))
    (congrArg₂ (fun A v => spinOneRepresentation c hm.ne' A v)
      (Subtype.ext (wignerElement_standardBoost_inv_lorentz_smul_momentumReversal hm g b k))
      (congrArg f (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k))))

/-- Parity turns a translation by the four-vector `a` of massive states of spin one into the
translation by the parity transform of `a`. -/
lemma paritySpinOne_inducedUnitaryRepresentationSpinOne_ofTranslation (ℏ : ℝ) (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofTranslation a) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm
        (ofTranslation ((LorentzGroup.parity : LorentzGroup 3) • a)) (paritySpinOne c hm f) := by
  rw [paritySpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Parity commutes with every rotation in the little group `SU(2)` of a massive particle of spin
one. -/
lemma paritySpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_mem (ℏ : ℝ) {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C R) (paritySpinOne c hm f) := by
  rw [paritySpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_mem_specialUnitaryGroup
    ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Parity turns every pure boost of massive states of spin one, a Poincaré transformation whose
Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma paritySpinOne_inducedUnitaryRepresentationSpinOne_ofSL2C_of_isHermitian (ℏ : ℝ)
    {B : SL(2, ℂ)} (hB : B.1.IsHermitian) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C B) f) =
      inducedUnitaryRepresentationSpinOne ℏ c hm (ofSL2C B⁻¹) (paritySpinOne c hm f) := by
  rw [paritySpinOne_inducedUnitaryRepresentationSpinOne]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_isHermitian hB)

/-!

## C. Spin and four-momentum

-/

/-- Parity commutes with the spin operator along each coordinate axis of a massive particle of
spin one. -/
lemma paritySpinOne_spinOneOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    paritySpinOne c hm (spinOneOperator μₘ i f) =
      spinOneOperator μₘ i (paritySpinOne c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpinOne c hm (spinOneOperator μₘ i f),
    (hRev).quasiMeasurePreserving.ae (coeFn_spinOneOperator μₘ i f),
    coeFn_spinOneOperator μₘ i (paritySpinOne c hm f), coeFn_paritySpinOne c hm f]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_neg]

/-- Parity sends the domain of the four-momentum operator along the four-vector `a` to the domain
of the one along the parity transform of `a`, for massive states of spin one. -/
lemma paritySpinOne_mem_domain_fourMomentumOperator (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ} (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    paritySpinOne c hm f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving
    hRev).neg.ae_eq ?_
  filter_upwards [coeFn_paritySpinOne c hm f] with k hk
  rw [Pi.neg_apply, Function.comp_apply, hk, minkowskiProduct_momentumReversal, _root_.smul_neg]

/-- Parity turns the four-momentum operator along the four-vector `a` into the one along the parity
transform of `a`, for massive states of spin one. -/
lemma fourMomentumOperator_paritySpinOne (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin 3)) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, paritySpinOne_mem_domain_fourMomentumOperator c hm a f.2⟩ =
      paritySpinOne c hm (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, paritySpinOne_mem_domain_fourMomentumOperator c hm a f.2⟩,
    coeFn_paritySpinOne c hm (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_paritySpinOne c hm f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, minkowskiProduct_momentumReversal, _root_.smul_neg]

/-!

## D. Polarization vectors and spin states

-/

/-- Changing from polarization vectors to spin states, by `spinOneEquiv` at each momentum, turns
parity of massive states of spin one into minus the parity of spin `1`. -/
lemma inducedUnitaryRepresentationSpinOneEquiv_paritySpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneEquiv ℏ c hm (paritySpinOne c hm f) =
      -paritySpin c hm 2 (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryRepresentationSpinOneEquiv ℏ c hm (paritySpinOne c hm f),
    coeFn_paritySpinOne c hm f,
    Lp.coeFn_neg (paritySpin c hm 2 (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f)),
    coeFn_paritySpin c hm 2 (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f)]
    with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.neg_apply, h4, h5, map_neg]

/-!

## E. The Proca field

-/

/-- Parity reflects the complex Proca field of a massive state of spin one as a polar four-vector
field. -/
lemma planeWaveIntegral_procaMomentumSpacePotential_paritySpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    planeWaveIntegral ℏ μₘ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ⇑(paritySpinOne c hm f) k μ) x =
      (minkowskiMatrix μ μ : ℂ) * planeWaveIntegral ℏ μₘ
        (fun k => procaMomentumSpacePotential (standardBoost c hm) ⇑f k μ)
        ((LorentzGroup.parity : LorentzGroup 3) • x) := by
  rw [planeWaveIntegral_congr_ae ℏ μₘ (φ := fun k => procaMomentumSpacePotential
    (standardBoost c hm) (fun k => -f (momentumReversal _ k)) k μ)
    ((coeFn_paritySpinOne c hm f).mono fun k hk => by
      simp only [procaMomentumSpacePotential_def, hk])]
  exact planeWaveIntegral_procaMomentumSpacePotential_standardBoost_neg_momentumReversal hm ℏ hRev
    f x μ

/-- Parity reflects the real Proca field of a massive state of spin one as a polar four-vector
field. -/
lemma procaPlaneWaveIntegral_paritySpinOne (ℏ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (x : SpaceTime 3) :
    ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(paritySpinOne c hm f) x =
      (LorentzGroup.parity : LorentzGroup 3) •
        ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f ((LorentzGroup.parity : LorentzGroup 3) • x) := by
  rw [ElectromagneticPotential.procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (coeFn_paritySpinOne c hm f)]
  exact ElectromagneticPotential.procaPlaneWaveIntegral_standardBoost_neg_momentumReversal
    ℏ μₘ hm hRev f x

open ElectromagneticPotential in
/-- Parity reflects the field strength of the real Proca field of a massive state of spin one as a
tensor field. -/
lemma toFieldStrength_procaPlaneWaveIntegral_paritySpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf₁ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ) (x : SpaceTime 3) :
    (ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(paritySpinOne c hm f)).toFieldStrength x =
      (LorentzGroup.parity : LorentzGroup 3) •
        (ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f).toFieldStrength ((LorentzGroup.parity : LorentzGroup 3) • x) := by
  have hL := measurable_coe_standardBoost (c := c) hm
  have hf := Lp.aestronglyMeasurable f
  rw [ElectromagneticPotential.procaPlaneWaveIntegral_congr_ae ℏ _ μₘ
    (coeFn_paritySpinOne c hm f)]
  exact toFieldStrength_procaPlaneWaveIntegral_standardBoost_neg_momentumReversal ℏ μₘ hm hRev
    (integrable_procaMomentumSpacePotential _ hm.ne' hL hf hf₁)
    (by simpa using integrable_pow_mul_norm_procaMomentumSpacePotential _ hm.ne' hL hf (n := 1) hf₂)
    x

open TensorSpecies.Tensor (toScalar) in
/-- Parity reverses the electric components of the field strength of the real Proca field of a
massive state of spin one and keeps its magnetic components. -/
lemma toFieldStrength_eval_procaPlaneWaveIntegral_paritySpinOne (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ)
    (hf₁ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ * ‖f k‖) μₘ)
    (hf₂ : Integrable (fun k : MulAction.orbit (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3) => ‖(k : Vector 3)‖ ^ 2 * ‖f k‖) μₘ) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    toScalar {(ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
        ⇑(paritySpinOne c hm f)).toFieldStrength x | [μ] [ν]}ᵀ =
      minkowskiMatrix μ μ * minkowskiMatrix ν ν *
        toScalar {(ElectromagneticPotential.procaPlaneWaveIntegral ℏ (standardBoost c hm) μₘ
          ⇑f).toFieldStrength ((LorentzGroup.parity : LorentzGroup 3) • x) | [μ] [ν]}ᵀ := by
  rw [toFieldStrength_procaPlaneWaveIntegral_paritySpinOne c hm ℏ f hf₁ hf₂,
    ElectromagneticPotential.parity_smul_toFieldStrength_eval]

/-!

## F. Parity of Wigner's induced representation

-/

/-- Parity of massive states of spin one on polarization vectors is minus parity of Wigner's
induced representation, built with the standard boosts and with the identity as the `SL(2, ℂ)`
matrix taking the rest momentum to its parity transform. -/
lemma inducedUnitaryParity_standardBoost_spinOneRepresentation
    (hJ : SL2C.toLorentzGroup 1 • (restMomentum c m : Lorentz.Vector 3) =
      (LorentzGroup.parity : LorentzGroup 3) • restMomentum c m)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ
        (spinOneRepresentation c hm.ne') (continuous_spinOneRepresentation_apply hm.ne')
        (norm_spinOneRepresentation_apply hm.ne') μₘ hRev f =
      -paritySpinOne c hm f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryParity_standardBoost hm hJ _ _ _ μₘ hRev f,
    Lp.coeFn_neg (paritySpinOne c hm f), coeFn_paritySpinOne c hm f] with k h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, neg_neg]

end Lorentz.ISL2C
