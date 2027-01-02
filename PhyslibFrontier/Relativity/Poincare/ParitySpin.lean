/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.TimeReversalSpin
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryParity
/-!

# Parity of massive one-particle states of spin `j`

## i. Overview

Parity reflects space through the origin. It sends a particle moving with momentum `p⃗` to a
particle moving with momentum `-p⃗`. It keeps the energy and, unlike time reversal, it keeps the
spin, since angular momentum does not change sign under a reflection of space. In quantum mechanics
parity acts by a unitary operator. In this module we build parity on the one-particle space of a
particle of positive mass `m` and spin `j = n / 2`, the space of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`. Here `c` is the speed of light.

Parity is `Lorentz.ISL2C.paritySpin c hm n`. The new wave function at each four-momentum is the old
wave function at the four-momentum with reversed momentum, `Lorentz.Vector.momentumReversal`. The
spin state is not changed. Momentum reversal keeps the invariant measure `d³p / (2 p⁰)` on the mass
shell, so parity keeps the norm. As in Weinberg's treatment of the states built with the standard
boosts `Lorentz.ISL2C.standardBoost`, no Wigner rotation enters. A particle may also carry an
intrinsic parity, a sign multiplying every state. Here it is `1`.

Applying parity twice gives back every state. Parity commutes with every rotation and with every
spin operator `Lorentz.ISL2C.spinOperator`. It turns a translation by the four-vector `a` into the
translation by `LorentzGroup.parity • a`, the four-vector with the same time component and the
opposite spatial part. It turns the four-momentum operator `Lorentz.ISL2C.fourMomentumOperator`
along `a` into the one along `LorentzGroup.parity • a`. Parity commutes with time reversal
`Lorentz.ISL2C.timeReversalSpin`.

Parity acts on boosts too. It turns every Poincaré transformation into its reflection by parity.
The reflected transformation translates by the parity transform of the old translation. Its
Lorentz part is the parity conjugate `Lorentz.SL2C.parityConjugation`, the lift to `SL(2, ℂ)` of
conjugation by parity. So parity turns a boost with velocity `v⃗` into the boost with velocity
`-v⃗`, and leaves rotations unchanged. The proof uses that the reflected transformation has the
same Wigner elements at the reflected four-momenta, for the standard boosts.

Helicity is the spin along the direction of motion. Parity reverses the direction of motion and
keeps the spin, so it reverses the helicity. The helicity operator
`Lorentz.ISL2C.helicityOperator` after parity is minus parity after the helicity operator. A
state of definite helicity `s` goes to a state of helicity `-s`. For spin `n / 2` the helicities
are `n / 2 - l`, for `l = 0, 1, …, n`, and the opposite of `n / 2 - l` is `n / 2 - (n - l)`. Parity
turns the projection `Lorentz.ISL2C.helicityProjection` onto the first into the projection onto the
second. So it exchanges the probabilities of opposite helicities. For the standard boosts, parity
also reverses the time component of the Pauli–Lubanski operator
`Lorentz.ISL2C.pauliLubanskiOperator`, the spin along the spatial momentum. It keeps the spatial
components, since the Pauli–Lubanski vector is a pseudovector.

For spin one-half, with spin states in `ℂ²`, a state gives a Dirac spinor field through the
spinors `u(p)` of `Fermion.Dirac.uSpinor`, as in `Fermion.Dirac.planeWaveIntegral`. Parity of the
state acts on this field as parity of Dirac fields. The new field at the event `x` is the time
gamma matrix `γ⁰`, which is `Fermion.Dirac.gamma (Sum.inl 0)`, applied to the old field at the
event `LorentzGroup.parity • x` reflected in space. The charge conjugate of the field, the
antiparticle field, picks up `-γ⁰` instead. So a fermion and its antiparticle have opposite
intrinsic parity.

Parity is also defined for every induced representation, as `Lorentz.ISL2C.inducedUnitaryParity`.
Built with the standard boosts and with the identity as the `SL(2, ℂ)` matrix taking the rest
momentum to its parity transform, it is `paritySpin` on the states of spin `n / 2`.

## ii. Key results

- `Lorentz.ISL2C.paritySpin` : parity of massive states of spin `n / 2`, a unitary operator.
- `Lorentz.ISL2C.coeFn_paritySpin` : the new wave function is the old one at the reversed
  momentum.
- `Lorentz.ISL2C.paritySpin_paritySpin` : applied twice it gives back every state.
- `Lorentz.ISL2C.paritySpin_inducedUnitaryRepresentationSpin` : parity turns every Poincaré
  transformation into its reflection by parity.
- `Lorentz.ISL2C.paritySpin_inducedUnitaryRepresentationSpin_ofTranslation` : parity reverses the
  spatial part of a translation.
- `Lorentz.ISL2C.paritySpin_inducedUnitaryRepresentationSpin_ofSL2C_of_mem` : parity commutes with
  rotations.
- `Lorentz.ISL2C.paritySpin_inducedUnitaryRepresentationSpin_ofSL2C_of_isHermitian` : parity
  reverses pure boosts.
- `Lorentz.ISL2C.paritySpin_spinOperator` : parity keeps the spin.
- `Lorentz.ISL2C.fourMomentumOperator_paritySpin` : parity turns the four-momentum operator along
  a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.paritySpin_timeReversalSpin` : parity commutes with time reversal.
- `Lorentz.ISL2C.paritySpin_helicityOperator` : parity reverses the helicity.
- `Lorentz.ISL2C.helicityOperator_paritySpin_of_helicityOperator_eq_smul` : parity sends a state
  of definite helicity to a state of the opposite helicity.
- `Lorentz.ISL2C.paritySpin_helicityProjection` : parity turns the projection onto each helicity
  into the projection onto the opposite helicity.
- `Lorentz.ISL2C.norm_helicityProjection_paritySpin` : parity exchanges the probabilities of
  opposite helicities.
- `Lorentz.ISL2C.paritySpin_pauliLubanskiOperator` : for the standard boosts, parity reverses the
  time component of the Pauli–Lubanski operator and keeps its spatial components.
- `Lorentz.ISL2C.planeWaveIntegral_paritySpin_one` : parity acts on the Dirac spinor field of a
  spin one-half state as `γ⁰` with the reflection of space.
- `Lorentz.ISL2C.chargeConjugation_planeWaveIntegral_paritySpin_one` : the charge conjugate field
  picks up the opposite sign, so antiparticles have the opposite intrinsic parity.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_spinRepresentation` : parity of Wigner's
  induced representation, with the standard boosts, is this parity.

## iii. Table of contents

- A. Parity
- B. Poincaré transformations
- C. Spin, four-momentum and time reversal
- D. Helicity and the Pauli–Lubanski vector
- E. The Dirac field of a spin one-half state
- F. Parity of Wigner's induced representation

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on massive
  one-particle states, which reverses the momentum and keeps the spin, and the conjugation of
  Poincaré transformations by parity. [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Quantum mechanics, parity as a unitary operator
  which reverses the momentum and keeps the angular momentum.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_mechanics>.
  [ref: wikipedia_parity_physics]
* Wikipedia contributors, Parity (physics), section Odd, helicity as a quantity odd under parity.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Odd>. [ref: wikipedia_parity_physics]
* Wikipedia, Pseudovector, section Details, a pseudovector as a quantity which picks up an extra
  sign under improper transformations such as parity.
  <https://en.wikipedia.org/wiki/Pseudovector#Details>. [ref: wikipedia_pseudovector]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, parity of the Dirac
  field through the time gamma matrix, and the opposite intrinsic parity of fermions and
  antifermions. [ref: peskin_schroeder_qft]
* Wikipedia contributors, Parity (physics), section Quantum field theory, for the opposite
  intrinsic parity of fermions and antifermions.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_field_theory>.
  [ref: wikipedia_parity_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable (c : SpeedOfLight) {m : ℝ} (hm : 0 < m) (n : ℕ)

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

/-- Parity of the states of a particle of positive mass `m` and spin `n / 2`. Here `c` is the
speed of light. The new wave function at the four-momentum `k` is the old wave function at the
four-momentum with reversed momentum. It is unitary. -/
def paritySpin :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ :=
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofInvolutive (Lp.compMeasurePreservingₗ ℂ _ hR) fun f => by
      refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hR).trans ?_)
      filter_upwards [hR.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hR)]
        with k hk
      exact hk.trans (congrArg f (momentumReversal_momentumReversal k))
    norm_map' f := Lp.norm_compMeasurePreserving f hR }

/-- At almost every four-momentum `k`, the parity-transformed wave function is the old wave
function at the four-momentum with reversed momentum. -/
lemma coeFn_paritySpin (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n f =ᵐ[μₘ] fun k => f (momentumReversal _ k) :=
  Lp.coeFn_compMeasurePreserving f hRev

/-- Applying parity twice gives back every massive state of spin `n / 2`. -/
lemma paritySpin_paritySpin (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (paritySpin c hm n f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (paritySpin c hm n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpin c hm n f)] with k h1 h2
  rw [h1, h2, momentumReversal_momentumReversal]

/-!

## B. Poincaré transformations

-/

/-- Parity turns every Poincaré transformation of massive states of spin `n / 2` into the one with
the parity-reflected translation and the parity-conjugated Lorentz part. -/
lemma paritySpin_inducedUnitaryRepresentationSpin (ℏ : ℝ) (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n g f) =
      inducedUnitaryRepresentationSpin ℏ c hm n
        ⟨(LorentzGroup.parity : LorentzGroup 3) • g.translation,
          SL2C.parityConjugation g.lorentz⟩ (paritySpin c hm n f) := by
  set b := (LorentzGroup.parity : LorentzGroup 3) • g.translation
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpin ℏ c hm n g f),
    coeFn_inducedUnitaryRepresentationSpin ℏ c hm n _ (paritySpin c hm n f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_paritySpin c hm n f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_apply, inducedRepresentation_apply, h4]
  exact congrArg₂ (· • ·)
    (congrArg _ (translationPhase_inv_lorentz_smul_momentumReversal ℏ g k))
    (congrArg₂ (fun A v => spinRepresentation c m n A v)
      (Subtype.ext (wignerElement_standardBoost_inv_lorentz_smul_momentumReversal hm g b k))
      (congrArg f (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k)))

/-- Parity turns a translation by the four-vector `a` into the translation by the parity transform
of `a`. -/
lemma paritySpin_inducedUnitaryRepresentationSpin_ofTranslation (ℏ : ℝ) (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n
        (ofTranslation ((LorentzGroup.parity : LorentzGroup 3) • a)) (paritySpin c hm n f) := by
  rw [paritySpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Parity commutes with every rotation in the little group `SU(2)` of a massive particle of spin
`n / 2`. -/
lemma paritySpin_inducedUnitaryRepresentationSpin_ofSL2C_of_mem (ℏ : ℝ) {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) (paritySpin c hm n f) := by
  rw [paritySpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_mem_specialUnitaryGroup
    ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Parity turns every pure boost of massive states of spin `n / 2`, a Poincaré transformation
whose Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma paritySpin_inducedUnitaryRepresentationSpin_ofSL2C_of_isHermitian (ℏ : ℝ) {B : SL(2, ℂ)}
    (hB : B.1.IsHermitian) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C B) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C B⁻¹) (paritySpin c hm n f) := by
  rw [paritySpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext (_root_.smul_zero _) (SL2C.parityConjugation_of_isHermitian hB)

/-!

## C. Spin, four-momentum and time reversal

-/

/-- Parity commutes with the spin operator along each coordinate axis of a massive particle of
spin `n / 2`. -/
lemma paritySpin_spinOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (spinOperator μₘ n i f) = spinOperator μₘ n i (paritySpin c hm n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (spinOperator μₘ n i f),
    (hRev).quasiMeasurePreserving.ae (coeFn_spinOperator μₘ n i f),
    coeFn_spinOperator μₘ n i (paritySpin c hm n f), coeFn_paritySpin c hm n f]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Parity sends the domain of the four-momentum operator along the four-vector `a` to the domain
of the one along the parity transform of `a`. -/
lemma paritySpin_mem_domain_fourMomentumOperator (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ} (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    paritySpin c hm n f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving
    hRev).ae_eq ?_
  filter_upwards [coeFn_paritySpin c hm n f] with k hk
  rw [Function.comp_apply, hk, minkowskiProduct_momentumReversal]

/-- Parity turns the four-momentum operator along the four-vector `a` into the one along the parity
transform of `a`. -/
lemma fourMomentumOperator_paritySpin (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin (n + 1))) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, paritySpin_mem_domain_fourMomentumOperator c hm n a f.2⟩ =
      paritySpin c hm n (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, paritySpin_mem_domain_fourMomentumOperator c hm n a f.2⟩,
    coeFn_paritySpin c hm n (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_paritySpin c hm n f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, minkowskiProduct_momentumReversal]

/-- Parity commutes with time reversal on the states of a massive particle of spin `n / 2`. -/
lemma paritySpin_timeReversalSpin (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (timeReversalSpin c hm n f) =
      timeReversalSpin c hm n (paritySpin c hm n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (timeReversalSpin c hm n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpin c hm n f),
    coeFn_timeReversalSpin c hm n (paritySpin c hm n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_paritySpin c hm n f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-!

## D. Helicity and the Pauli–Lubanski vector

-/

/-- Parity reverses the helicity of a massive particle of spin `n / 2`. -/
lemma paritySpin_helicityOperator (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (helicityOperator μₘ n f) = -helicityOperator μₘ n (paritySpin c hm n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (helicityOperator μₘ n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_helicityOperator μₘ n f),
    Lp.coeFn_neg (helicityOperator μₘ n (paritySpin c hm n f)),
    coeFn_helicityOperator μₘ n (paritySpin c hm n f),
    coeFn_paritySpin c hm n f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.neg_apply, h4, h5]
  simp only [momentumReversal_apply_inr, norm_spatialPart_momentumReversal, neg_div,
    Complex.ofReal_neg, _root_.neg_smul, Finset.sum_neg_distrib, map_neg, _root_.neg_apply]

/-- Parity sends a massive state of spin `n / 2` and definite helicity `s` to a state of helicity
`-s`. -/
lemma helicityOperator_paritySpin_of_helicityOperator_eq_smul
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ} {s : ℝ}
    (hf : helicityOperator μₘ n f = (s : ℂ) • f) :
    helicityOperator μₘ n (paritySpin c hm n f) = ((-s : ℝ) : ℂ) • paritySpin c hm n f := by
  rw [← neg_neg (helicityOperator μₘ n (paritySpin c hm n f)), ← paritySpin_helicityOperator, hf,
    LinearIsometryEquiv.map_smul, Complex.ofReal_neg, _root_.neg_smul]

/-- Parity turns the projection onto the helicity `n / 2 - l` of a massive particle of spin `n / 2`,
for `l = 0, 1, …, n`, into the projection onto the opposite helicity `n / 2 - (n - l)`. -/
lemma paritySpin_helicityProjection (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    paritySpin c hm n (helicityProjection μₘ n l f) =
      helicityProjection μₘ n l.rev (paritySpin c hm n f) := by
  refine (helicityProjection_apply_eq_of_forall_helicityOperator_eq_smul μₘ n
    (AddMonoidHom.ofClass (paritySpin c hm n)) Fin.rev_injective (fun l' g hg => ?_) l f
    (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero _ _ f)).symm
  have hrev : ((l'.rev : ℕ) : ℂ) = n - l' := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by rw [Fin.val_rev]; omega : (l'.rev : ℕ) + l' = n)
  simp only [AddMonoidHom.coe_ofClass]
  rw [← neg_neg (helicityOperator μₘ n (paritySpin c hm n g)), ← paritySpin_helicityOperator, hg,
    LinearIsometryEquiv.map_smul, ← _root_.neg_smul, hrev]
  ring_nf

/-- Parity exchanges the probabilities of opposite helicities `n / 2 - l` and `n / 2 - (n - l)` of
a massive particle of spin `n / 2`, for `l = 0, 1, …, n`. -/
lemma norm_helicityProjection_paritySpin (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ‖helicityProjection μₘ n l.rev (paritySpin c hm n f)‖ = ‖helicityProjection μₘ n l f‖ := by
  rw [← paritySpin_helicityProjection, LinearIsometryEquiv.norm_map]

/-- Parity sends the domain of each component of the Pauli–Lubanski operator of a massive particle
of spin `n / 2` to itself, for the standard boosts. -/
lemma paritySpin_mem_domain_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ}
    (hf : f ∈ (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain) :
    paritySpin c hm n f ∈ (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain := by
  refine ((((mem_domain_pauliLubanskiOperator_iff μₘ _ n μ f).1 hf).comp_measurePreserving
    hRev).const_smul ((-minkowskiMatrix μ μ : ℝ) : ℂ)).ae_eq ?_
  filter_upwards [coeFn_paritySpin c hm n f] with k hk
  rw [Pi.smul_apply, Function.comp_apply, hk, coe_momentumReversal_apply,
    pauliLubanskiMatrix_standardBoost_parity_smul, map_smul, _root_.smul_apply, smul_smul,
    ← Complex.ofReal_mul, neg_mul_neg, minkowskiMatrix.η_apply_mul_η_apply_diag,
    Complex.ofReal_one, one_smul]

/-- Parity reverses the time component of the Pauli–Lubanski operator of a massive particle of spin
`n / 2` and keeps its spatial components, for the standard boosts. -/
lemma paritySpin_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain) :
    paritySpin c hm n (pauliLubanskiOperator μₘ (standardBoost c hm) n μ f) =
      ((-minkowskiMatrix μ μ : ℝ) : ℂ) • pauliLubanskiOperator μₘ (standardBoost c hm) n μ
        ⟨_, paritySpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_paritySpin c hm n (pauliLubanskiOperator μₘ (standardBoost c hm) n μ f),
    (hRev).quasiMeasurePreserving.ae (coeFn_pauliLubanskiOperator μₘ _ n μ f),
    Lp.coeFn_smul ((-minkowskiMatrix μ μ : ℝ) : ℂ)
      (pauliLubanskiOperator μₘ (standardBoost c hm) n μ
        ⟨_, paritySpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩),
    coeFn_pauliLubanskiOperator μₘ _ n μ
      ⟨_, paritySpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩,
    coeFn_paritySpin c hm n f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, h5, coe_momentumReversal_apply,
    pauliLubanskiMatrix_standardBoost_parity_smul, map_smul, _root_.smul_apply]

/-!

## E. The Dirac field of a spin one-half state

-/

/-- Parity of a massive state of spin one-half acts on its Dirac spinor field as parity of Dirac
fields. -/
lemma planeWaveIntegral_paritySpin_one (ℏ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ)
    (x : SpaceTime 3) :
    Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
        (inducedRepresentationCongr ℏ (standardBoost c hm)
          (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑(paritySpin c hm 1 f)) x =
      Fermion.Dirac.gamma (Sum.inl 0) (Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
        (inducedRepresentationCongr ℏ (standardBoost c hm)
          (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑f)
        ((LorentzGroup.parity : LorentzGroup 3) • x)) := by
  rw [Fermion.Dirac.planeWaveIntegral_congr_ae ℏ _ _ (φ := inducedRepresentationCongr ℏ
    (standardBoost c hm) (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm
      fun k => f (momentumReversal _ k)) ?_]
  · refine Fermion.Dirac.planeWaveIntegral_eq_gamma_inl_zero_planeWaveIntegral_parity_smul
      _ _ hRev (fun k => ?_) x
    simp only [
      Fermion.Dirac.rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply]
    rw [Fermion.Dirac.gamma_inl_zero_uSpinor_apply, coe_momentumReversal_apply,
      LorentzGroup.parity_smul_parity_smul]
  · filter_upwards [coeFn_paritySpin c hm 1 f] with k hk
    rw [inducedRepresentationCongr_apply, inducedRepresentationCongr_apply, hk]

/-- The antiparticle field of a massive state of spin one-half has the opposite intrinsic parity
to its Dirac spinor field. -/
lemma chargeConjugation_planeWaveIntegral_paritySpin_one (ℏ : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ) (x : SpaceTime 3) :
    Fermion.Dirac.chargeConjugation (Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
        (inducedRepresentationCongr ℏ (standardBoost c hm)
          (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑(paritySpin c hm 1 f)) x) =
      -Fermion.Dirac.gamma (Sum.inl 0) (Fermion.Dirac.chargeConjugation
        (Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
          (inducedRepresentationCongr ℏ (standardBoost c hm)
            (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑f)
          ((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  rw [planeWaveIntegral_paritySpin_one, Fermion.Dirac.chargeConjugation_gamma_apply]

/-!

## F. Parity of Wigner's induced representation

-/

/-- Parity of massive states of spin `n / 2` is parity of Wigner's induced representation, built
with the standard boosts and with the identity as the `SL(2, ℂ)` matrix taking the rest momentum
to its parity transform. -/
lemma inducedUnitaryParity_standardBoost_spinRepresentation
    (hJ : SL2C.toLorentzGroup 1 • (restMomentum c m : Lorentz.Vector 3) =
      (LorentzGroup.parity : LorentzGroup 3) • restMomentum c m)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ
        (spinRepresentation c m n) continuous_spinRepresentation_apply
        (norm_spinRepresentation_apply hm.ne') μₘ hRev f =
      paritySpin c hm n f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryParity_standardBoost hm hJ _ _ _ μₘ hRev f,
    coeFn_paritySpin c hm n f] with k h1 h2
  rw [h1, h2]

end Lorentz.ISL2C
