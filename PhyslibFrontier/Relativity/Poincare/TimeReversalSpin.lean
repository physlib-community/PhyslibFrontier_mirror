/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.LpSpace.Basic
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.PlaneWaveIntegral
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
public import PhyslibFrontier.Relativity.Poincare.HelicityProjection
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinFlip
/-!

# Time reversal of massive one-particle states of spin `j`

## i. Overview

Time reversal sends a particle moving with momentum `p⃗` and spin component `s` along an axis to a
particle moving with momentum `-p⃗` and spin component `-s`. It keeps the energy. In quantum
mechanics it acts by an antiunitary operator. Such an operator is antilinear and turns every
overlap of two states into its complex conjugate. In this module we build time reversal on the
one-particle space of a particle of positive mass `m` and spin `j = n / 2`, the space of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`. Here `c` is the speed of light.

Time reversal is `Lorentz.ISL2C.timeReversalSpin c hm n`. At each four-momentum, the new spin
state is the spin flip `Lorentz.Vector.spinFlip n` of the old spin state at the four-momentum with
reversed momentum. Momentum reversal on the mass shell is `Lorentz.Vector.momentumReversal`. The
spin flip is time reversal of the spin states at rest. Momentum reversal keeps the invariant
measure `d³p / (2 p⁰)` on the mass shell, so the new wave function is again square integrable,
with the same norm. As in Weinberg's
treatment of the states built with the standard boosts `Lorentz.ISL2C.standardBoost`, no Wigner
rotation enters.

Applying time reversal twice multiplies every state by `(-1) ^ n`. For half-integer spin every
state is then orthogonal to its time reverse, and no nonzero state is sent to a multiple of itself.
This is Kramers' theorem for a free massive particle.

Time reversal turns a translation by the four-vector `a` into the translation by
`-(LorentzGroup.parity • a)`, the four-vector with opposite time component and the same spatial
part. This is the time-reversed translation. Time reversal commutes with every rotation, an element
of the little group `SU(2)` of the rest momentum.

Time reversal reverses the spin. It turns each spin operator `Lorentz.ISL2C.spinOperator` into
its negative. It also reverses the momentum and keeps the energy. The four-momentum operator
`Lorentz.ISL2C.fourMomentumOperator` along the four-vector `a` becomes the one along the parity
transform `LorentzGroup.parity • a`. So the energy operator, along the time axis, commutes with
time reversal, and each momentum component changes sign.

Time reversal acts on boosts too. It turns every Poincaré transformation into its time reversal.
The time-reversed transformation translates by the time-reversed old translation. Its Lorentz
part is the parity conjugate `Lorentz.SL2C.parityConjugation`, the lift to `SL(2, ℂ)` of
conjugation by parity. Conjugation by time reversal and by parity agree on restricted Lorentz
transformations. So time reversal turns a boost with velocity `v⃗` into the boost with velocity
`-v⃗`, and leaves rotations unchanged.

Helicity is the spin along the direction of motion. Time reversal reverses both, so it keeps the
helicity. It commutes with the helicity operator `Lorentz.ISL2C.helicityOperator`, and a state of
definite helicity goes to a state of the same helicity. Time reversal commutes with the projection
`Lorentz.ISL2C.helicityProjection` onto each helicity, so it keeps the probability of measuring
each helicity. For the standard boosts, time reversal
also keeps the time component of the Pauli–Lubanski operator `Lorentz.ISL2C.pauliLubanskiOperator`,
the spin along the spatial momentum. It reverses the spatial components.

For spin one-half, with spin states in `ℂ²`, a state gives a Dirac spinor field through the
spinors `u(p)` of `Fermion.Dirac.uSpinor`, as in `Fermion.Dirac.planeWaveIntegral`. Time reversal
of the state acts on this field as time reversal of Dirac fields. The new field at the event `x`
is the antilinear time reversal `Fermion.Dirac.timeReversal` of the old field at the event
`-(LorentzGroup.parity • x)` reflected in time. The spin flip of the spin state at rest is what
this antilinear map does to the spinors `u(p)`.

## ii. Key results

- `Lorentz.ISL2C.timeReversalSpin` : time reversal of massive states of spin `n / 2`, an
  antiunitary operator.
- `Lorentz.ISL2C.coeFn_timeReversalSpin` : the new spin state is the spin flip of the old one at
  the reversed momentum.
- `Lorentz.ISL2C.inner_timeReversalSpin_timeReversalSpin` : it turns overlaps into their complex
  conjugates.
- `Lorentz.ISL2C.timeReversalSpin_timeReversalSpin` : applied twice it multiplies every state by
  `(-1) ^ n`.
- `Lorentz.ISL2C.inner_timeReversalSpin_eq_zero` and `Lorentz.ISL2C.timeReversalSpin_ne_smul_self` :
  Kramers' theorem for half-integer spin.
- `Lorentz.ISL2C.timeReversalSpin_inducedUnitaryRepresentationSpin` : time reversal turns every
  Poincaré transformation into its time reversal.
- `Lorentz.ISL2C.timeReversalSpin_inducedUnitaryRepresentationSpin_ofTranslation` : time reversal
  reverses the time component of a translation.
- `Lorentz.ISL2C.timeReversalSpin_inducedUnitaryRepresentationSpin_ofSL2C_of_mem` : time reversal
  commutes with rotations.
- `Lorentz.ISL2C.timeReversalSpin_inducedUnitaryRepresentationSpin_ofSL2C_of_isHermitian` : time
  reversal reverses pure boosts.
- `Lorentz.ISL2C.timeReversalSpin_spinOperator` : time reversal reverses the spin.
- `Lorentz.ISL2C.fourMomentumOperator_timeReversalSpin` : time reversal turns the four-momentum
  operator along a four-vector into the one along its parity transform.
- `Lorentz.ISL2C.timeReversalSpin_helicityOperator` : time reversal keeps the helicity.
- `Lorentz.ISL2C.helicityOperator_timeReversalSpin_of_helicityOperator_eq_smul` : time reversal
  sends a state of definite helicity to a state of the same helicity.
- `Lorentz.ISL2C.timeReversalSpin_helicityProjection` : time reversal commutes with the projection
  onto each helicity.
- `Lorentz.ISL2C.norm_helicityProjection_timeReversalSpin` : time reversal keeps the probability of
  each helicity.
- `Lorentz.ISL2C.timeReversalSpin_pauliLubanskiOperator` : for the standard boosts, time reversal
  keeps the time component of the Pauli–Lubanski operator and reverses its spatial components.
- `Lorentz.ISL2C.planeWaveIntegral_timeReversalSpin_one` : time reversal acts on the Dirac spinor
  field of a spin one-half state as time reversal of Dirac fields.

## iii. Table of contents

- A. Time reversal
- B. The square of time reversal and Kramers' theorem
- C. Poincaré transformations
- D. Spin and four-momentum
- E. Helicity and the Pauli–Lubanski vector
- F. The Dirac field of a spin one-half state

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of time reversal on
  massive one-particle states, which reverses the momentum and flips the spin.
  [ref: weinberg1995_qft1]
* Wikipedia, Kramers' theorem, section Mathematical statement and proof, time reversal of spin
  states as an antiunitary operator with square `-1` for half-integer spin.
  <https://en.wikipedia.org/wiki/Kramers%27_theorem#Mathematical_statement_and_proof>.
  [ref: wikipedia_kramers_theorem]
* Wikipedia, T-symmetry, section Anti-unitary representation of time reversal.
  <https://en.wikipedia.org/wiki/T-symmetry#Anti-unitary_representation_of_time_reversal>.
  [ref: wikipedia_t_symmetry]
* Wikipedia, T-symmetry, section Odd, momentum and angular momentum, spin included, as quantities
  odd under time reversal, so that the helicity is even.
  <https://en.wikipedia.org/wiki/T-symmetry#Odd>. [ref: wikipedia_t_symmetry]
* Wikipedia, Helicity (particle physics), section Overview, helicity as the projection of the spin
  onto the direction of the momentum.
  <https://en.wikipedia.org/wiki/Helicity_(particle_physics)#Overview>.
  [ref: wikipedia_helicity_particle_physics]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, time reversal of the
  Dirac field, an antilinear map built from gamma matrices and complex conjugation.
  [ref: peskin_schroeder_qft]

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

## A. Time reversal

-/

/-- Time reversal of the states of a particle of positive mass `m` and spin `n / 2`. Here `c` is
the speed of light. The new wave function at the four-momentum `k` is the spin flip of the old
wave function at the four-momentum with reversed momentum. It is antiunitary. -/
def timeReversalSpin :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ ≃ₗᵢ⋆[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ :=
  let J : EuclideanSpace ℂ (Fin (n + 1)) →SL[starRingEnd ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (spinFlip n).toContinuousLinearEquiv.toContinuousLinearMap
  let J' : EuclideanSpace ℂ (Fin (n + 1)) →SL[starRingEnd ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (spinFlip n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let hR := hRev
  { toLinearEquiv := LinearEquiv.ofLinearMap
      ((J.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      ((J'.compLpₗ 2 μₘ).comp (Lp.compMeasurePreservingₗ ℂ _ hR))
      (J.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J' (spinFlip n).apply_symm_apply hR hR
        momentumReversal_momentumReversal)
      (J'.compLpₗ_comp_compMeasurePreservingₗ_comp_eq_id J (spinFlip n).symm_apply_apply hR hR
        momentumReversal_momentumReversal)
    norm_map' f := (ContinuousLinearMap.norm_compLp_of_isometry (spinFlip n).isometry _).trans
      (Lp.norm_compMeasurePreserving f hR) }

/-- At almost every four-momentum `k`, the time-reversed wave function is the spin flip of the old
wave function at the four-momentum with reversed momentum. -/
lemma coeFn_timeReversalSpin (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n f =ᵐ[μₘ] fun k => spinFlip n (f (momentumReversal _ k)) :=
  ContinuousLinearMap.coeFn_compLpₗ_comp_compMeasurePreservingₗ _ hRev f

/-- Time reversal turns the overlap of two massive states of spin `n / 2` into its complex
conjugate. -/
lemma inner_timeReversalSpin_timeReversalSpin (f g : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inner ℂ (timeReversalSpin c hm n f) (timeReversalSpin c hm n g) = inner ℂ g f := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc ∫ k, inner ℂ ((timeReversalSpin c hm n f) k) ((timeReversalSpin c hm n g) k) ∂μₘ
      = ∫ k, inner ℂ (g (momentumReversal _ k)) (f (momentumReversal _ k)) ∂μₘ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_timeReversalSpin c hm n f, coeFn_timeReversalSpin c hm n g]
          with k hf hg
        rw [hf, hg, inner_spinFlip_spinFlip]
    _ = ∫ k, inner ℂ (g k) (f k) ∂μₘ :=
        (hRev).integral_comp' fun k => inner ℂ (g k) (f k)

/-!

## B. The square of time reversal and Kramers' theorem

-/

/-- Applying time reversal twice multiplies every massive state of spin `n / 2` by `(-1) ^ n`. -/
lemma timeReversalSpin_timeReversalSpin (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (timeReversalSpin c hm n f) = (-1 : ℂ) ^ n • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpin c hm n (timeReversalSpin c hm n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_timeReversalSpin c hm n f),
    Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k h1 h2 h3
  rw [h1, h2, h3, momentumReversal_momentumReversal, spinFlip_spinFlip, Pi.smul_apply]

/-- For half-integer spin every massive one-particle state is orthogonal to its time reverse. -/
lemma inner_timeReversalSpin_eq_zero (hn : Odd n) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inner ℂ f (timeReversalSpin c hm n f) = 0 := by
  have h := inner_timeReversalSpin_timeReversalSpin c hm n (timeReversalSpin c hm n f) f
  rw [timeReversalSpin_timeReversalSpin, hn.neg_one_pow, neg_one_smul, inner_neg_left] at h
  linear_combination -h / 2

/-- For half-integer spin time reversal sends no nonzero massive one-particle state to a multiple
of itself. -/
lemma timeReversalSpin_ne_smul_self (hn : Odd n)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ} (hf : f ≠ 0) (a : ℂ) :
    timeReversalSpin c hm n f ≠ a • f := by
  intro h
  have h0 := inner_timeReversalSpin_eq_zero c hm n hn f
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_eq_zero] at h0
  rcases h0 with ha | h0
  · rw [ha, zero_smul, LinearIsometryEquiv.map_eq_zero_iff] at h
    exact hf h
  · exact hf (by simpa using h0)

/-!

## C. Poincaré transformations

-/

/-- Time reversal turns every Poincaré transformation of massive states of spin `n / 2` into the
one with the time-reversed translation and the parity-conjugated Lorentz part. -/
lemma timeReversalSpin_inducedUnitaryRepresentationSpin (ℏ : ℝ) (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n g f) =
      inducedUnitaryRepresentationSpin ℏ c hm n
        ⟨-((LorentzGroup.parity : LorentzGroup 3) • g.translation),
          SL2C.parityConjugation g.lorentz⟩ (timeReversalSpin c hm n f) := by
  set b := -((LorentzGroup.parity : LorentzGroup 3) • g.translation)
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n g f),
    (hRev).quasiMeasurePreserving.ae (coeFn_inducedUnitaryRepresentationSpin ℏ c hm n g f),
    coeFn_inducedUnitaryRepresentationSpin ℏ c hm n _ (timeReversalSpin c hm n f),
    (measurePreserving_smul (SL2C.toRestrictedLorentzGroup
      (⟨b, SL2C.parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz) μₘ).quasiMeasurePreserving.ae
      (coeFn_timeReversalSpin c hm n f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, inducedRepresentation_apply, inducedRepresentation_apply, h4,
    LinearIsometryEquiv.map_smulₛₗ, ← spinRepresentation_spinFlip hm.ne']
  exact congrArg₂ (· • ·)
    (by rw [← Circle.coe_inv_eq_conj, translationPhase_neg_inv_lorentz_smul_momentumReversal])
    (congrArg₂ (fun A v => spinRepresentation c m n A (spinFlip n v))
      (Subtype.ext (wignerElement_standardBoost_inv_lorentz_smul_momentumReversal hm g b k))
      (congrArg f (toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k)))

/-- Time reversal turns a translation by the four-vector `a` into the translation by the
time-reversed four-vector, with opposite time component and the same spatial part. -/
lemma timeReversalSpin_inducedUnitaryRepresentationSpin_ofTranslation (ℏ : ℝ) (a : SpaceTime 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofTranslation a) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n
        (ofTranslation (-((LorentzGroup.parity : LorentzGroup 3) • a)))
        (timeReversalSpin c hm n f) := by
  rw [timeReversalSpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext rfl (map_one _)

/-- Time reversal commutes with every rotation in the little group `SU(2)` of a massive particle of
spin `n / 2`. -/
lemma timeReversalSpin_inducedUnitaryRepresentationSpin_ofSL2C_of_mem (ℏ : ℝ) {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap SL2C.toRestrictedLorentzGroup)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) (timeReversalSpin c hm n f) := by
  rw [timeReversalSpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_mem_specialUnitaryGroup
      ((mem_comap_stabilizer_restMomentum_iff hm.ne' R).mp hR))

/-- Time reversal turns every pure boost of massive states of spin `n / 2`, a Poincaré
transformation whose Lorentz part is a Hermitian matrix, into the opposite boost. -/
lemma timeReversalSpin_inducedUnitaryRepresentationSpin_ofSL2C_of_isHermitian (ℏ : ℝ)
    {B : SL(2, ℂ)} (hB : B.1.IsHermitian) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C B) f) =
      inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C B⁻¹) (timeReversalSpin c hm n f) := by
  rw [timeReversalSpin_inducedUnitaryRepresentationSpin]
  congr 2
  exact ISL2C.ext (neg_eq_zero.2 (_root_.smul_zero _))
    (SL2C.parityConjugation_of_isHermitian hB)

/-!

## D. Spin and four-momentum

-/

/-- Time reversal turns the spin operator along each coordinate axis of a massive particle of spin
`n / 2` into its negative. -/
lemma timeReversalSpin_spinOperator (i : Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (spinOperator μₘ n i f) =
      -spinOperator μₘ n i (timeReversalSpin c hm n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpin c hm n (spinOperator μₘ n i f),
    (hRev).quasiMeasurePreserving.ae (coeFn_spinOperator μₘ n i f),
    Lp.coeFn_neg (spinOperator μₘ n i (timeReversalSpin c hm n f)),
    coeFn_spinOperator μₘ n i (timeReversalSpin c hm n f),
    coeFn_timeReversalSpin c hm n f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.neg_apply, h4, h5, spinFlip_toEuclideanCLM_spinMatrix_apply]

/-- Time reversal sends the domain of the four-momentum operator along the four-vector `a` to the
domain of the one along the parity transform of `a`. -/
lemma timeReversalSpin_mem_domain_fourMomentumOperator (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ} (hf : f ∈ (fourMomentumOperator μₘ a).domain) :
    timeReversalSpin c hm n f ∈
      (fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)).domain := by
  refine (ContinuousLinearMap.comp_memLp'
    (spinFlip n).toContinuousLinearEquiv.toContinuousLinearMap
    (((mem_domain_fourMomentumOperator_iff μₘ a f).1 hf).comp_measurePreserving hRev)).ae_eq ?_
  filter_upwards [coeFn_timeReversalSpin c hm n f] with k hk
  rw [Function.comp_apply, Function.comp_apply, hk, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.map_smulₛₗ,
    minkowskiProduct_momentumReversal, Complex.conj_ofReal]

/-- Time reversal turns the four-momentum operator along the four-vector `a` into the one along
the parity transform of `a`. -/
lemma fourMomentumOperator_timeReversalSpin (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin (n + 1))) μₘ a).domain) :
    fourMomentumOperator μₘ ((LorentzGroup.parity : LorentzGroup 3) • a)
        ⟨_, timeReversalSpin_mem_domain_fourMomentumOperator c hm n a f.2⟩ =
      timeReversalSpin c hm n (fourMomentumOperator μₘ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μₘ _
      ⟨_, timeReversalSpin_mem_domain_fourMomentumOperator c hm n a f.2⟩,
    coeFn_timeReversalSpin c hm n (fourMomentumOperator μₘ a f),
    (hRev).quasiMeasurePreserving.ae (coeFn_fourMomentumOperator μₘ a f),
    coeFn_timeReversalSpin c hm n f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, LinearIsometryEquiv.map_smulₛₗ, minkowskiProduct_momentumReversal,
    Complex.conj_ofReal]

/-!

## E. Helicity and the Pauli–Lubanski vector

-/

/-- Time reversal keeps the helicity of a massive particle of spin `n / 2`. -/
lemma timeReversalSpin_helicityOperator (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (helicityOperator μₘ n f) =
      helicityOperator μₘ n (timeReversalSpin c hm n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpin c hm n (helicityOperator μₘ n f),
    (hRev).quasiMeasurePreserving.ae (coeFn_helicityOperator μₘ n f),
    coeFn_helicityOperator μₘ n (timeReversalSpin c hm n f),
    coeFn_timeReversalSpin c hm n f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [momentumReversal_apply_inr, norm_spatialPart_momentumReversal, neg_div,
    Complex.ofReal_neg, _root_.neg_smul, Finset.sum_neg_distrib, map_neg,
    _root_.neg_apply]
  rw [spinFlip_toEuclideanCLM_sum_smul_spinMatrix_apply, neg_neg]

/-- Time reversal sends a massive state of spin `n / 2` and definite helicity `s` to a state of
the same helicity. -/
lemma helicityOperator_timeReversalSpin_of_helicityOperator_eq_smul
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ} {s : ℝ}
    (hf : helicityOperator μₘ n f = (s : ℂ) • f) :
    helicityOperator μₘ n (timeReversalSpin c hm n f) = (s : ℂ) • timeReversalSpin c hm n f := by
  rw [← timeReversalSpin_helicityOperator, hf, LinearIsometryEquiv.map_smulₛₗ,
    Complex.conj_ofReal]

/-- Time reversal commutes with the projection onto each helicity of a massive particle of spin
`n / 2`. -/
lemma timeReversalSpin_helicityProjection (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    timeReversalSpin c hm n (helicityProjection μₘ n l f) =
      helicityProjection μₘ n l (timeReversalSpin c hm n f) := by
  refine (helicityProjection_apply_eq_of_forall_helicityOperator_eq_smul μₘ n
    (AddMonoidHom.ofClass (timeReversalSpin c hm n)) (σ := id) Function.injective_id
    (fun l' g hg => ?_) l f
    (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero _ _ f)).symm
  have hc : (starRingEnd ℂ) ((n / 2 : ℂ) - l') = (n / 2 : ℂ) - l' := by
    simp [map_sub, map_div₀, map_ofNat]
  simp only [AddMonoidHom.coe_ofClass, id]
  rw [← timeReversalSpin_helicityOperator, hg, LinearIsometryEquiv.map_smulₛₗ, hc]

/-- Time reversal keeps the probability of each helicity of a massive particle of spin `n / 2`. -/
lemma norm_helicityProjection_timeReversalSpin (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    ‖helicityProjection μₘ n l (timeReversalSpin c hm n f)‖ = ‖helicityProjection μₘ n l f‖ := by
  rw [← timeReversalSpin_helicityProjection, LinearIsometryEquiv.norm_map]

/-- Time reversal sends the domain of each component of the Pauli–Lubanski operator of a massive
particle of spin `n / 2` to itself, for the standard boosts. -/
lemma timeReversalSpin_mem_domain_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ}
    (hf : f ∈ (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain) :
    timeReversalSpin c hm n f ∈ (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain := by
  refine ((ContinuousLinearMap.comp_memLp'
    (spinFlip n).toContinuousLinearEquiv.toContinuousLinearMap
    (((mem_domain_pauliLubanskiOperator_iff μₘ _ n μ f).1 hf).comp_measurePreserving
      hRev)).const_smul ((minkowskiMatrix μ μ : ℝ) : ℂ)).ae_eq ?_
  filter_upwards [coeFn_timeReversalSpin c hm n f] with k hk
  rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, hk, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_momentumReversal_apply,
    spinFlip_toEuclideanCLM_pauliLubanskiMatrix_standardBoost_parity_smul_apply, smul_smul,
    ← Complex.ofReal_mul, minkowskiMatrix.η_apply_mul_η_apply_diag, Complex.ofReal_one, one_smul]

/-- Time reversal keeps the time component of the Pauli–Lubanski operator of a massive particle of
spin `n / 2` and reverses its spatial components, for the standard boosts. -/
lemma timeReversalSpin_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator μₘ (standardBoost c hm) n μ).domain) :
    timeReversalSpin c hm n (pauliLubanskiOperator μₘ (standardBoost c hm) n μ f) =
      ((minkowskiMatrix μ μ : ℝ) : ℂ) • pauliLubanskiOperator μₘ (standardBoost c hm) n μ
        ⟨_, timeReversalSpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_timeReversalSpin c hm n
      (pauliLubanskiOperator μₘ (standardBoost c hm) n μ f),
    (hRev).quasiMeasurePreserving.ae (coeFn_pauliLubanskiOperator μₘ _ n μ f),
    Lp.coeFn_smul ((minkowskiMatrix μ μ : ℝ) : ℂ) (pauliLubanskiOperator μₘ (standardBoost c hm) n μ
      ⟨_, timeReversalSpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩),
    coeFn_pauliLubanskiOperator μₘ _ n μ
      ⟨_, timeReversalSpin_mem_domain_pauliLubanskiOperator c hm n μ f.2⟩,
    coeFn_timeReversalSpin c hm n f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, h5, coe_momentumReversal_apply,
    spinFlip_toEuclideanCLM_pauliLubanskiMatrix_standardBoost_parity_smul_apply]

/-!

## F. The Dirac field of a spin one-half state

-/

/-- Time reversal of a massive state of spin one-half acts on its Dirac spinor field as time
reversal of Dirac fields. -/
lemma planeWaveIntegral_timeReversalSpin_one (ℏ : ℝ) (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μₘ)
    (x : SpaceTime 3) :
    Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
        (inducedRepresentationCongr ℏ (standardBoost c hm)
          (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑(timeReversalSpin c hm 1 f)) x =
      Fermion.Dirac.timeReversal (Fermion.Dirac.planeWaveIntegral ℏ (standardBoost c hm) μₘ
        (inducedRepresentationCongr ℏ (standardBoost c hm)
          (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm ⇑f)
        (-((LorentzGroup.parity : LorentzGroup 3) • x))) := by
  rw [Fermion.Dirac.planeWaveIntegral_congr_ae ℏ _ _ (φ := inducedRepresentationCongr ℏ
    (standardBoost c hm) (Fermion.Dirac.spinOneHalfEquiv c hm.ne').symm
      fun k => spinFlip 1 (f (momentumReversal _ k))) ?_]
  · refine Fermion.Dirac.planeWaveIntegral_eq_timeReversal_planeWaveIntegral _ _ hRev
      (fun k => ?_) x
    simp only [
      Fermion.Dirac.rep_standardBoost_inducedRepresentationCongr_spinOneHalfEquiv_symm_apply]
    rw [Fermion.Dirac.timeReversal_uSpinor_apply,
      coe_momentumReversal_apply, LorentzGroup.parity_smul_parity_smul,
      ← ofLp_spinFlip_one_eq_metricRaw_mulVec_star, WithLp.toLp_ofLp]
  · filter_upwards [coeFn_timeReversalSpin c hm 1 f] with k hk
    rw [inducedRepresentationCongr_apply, inducedRepresentationCongr_apply, hk]

end Lorentz.ISL2C
