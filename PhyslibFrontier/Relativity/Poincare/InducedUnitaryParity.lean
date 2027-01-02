/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedParity
public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationHelicity
/-!

# Parity on the one-particle Hilbert space

## i. Overview

Parity reflects space. On the states of a single particle it should act by an operator that keeps
transition amplitudes. It should also turn each Poincaré transformation into its parity
reflection. The states are square-integrable wave functions on a momentum orbit, with values in a
spin space. Parity on wave functions is `Lorentz.ISL2C.inducedParity`. The new wave function at a
four-momentum is the old one at the reversed momentum, turned by the Wigner element of parity.

In this module parity acts on the one-particle Hilbert space `Lp E 2 μ`. Here `E` is the spin
space and `μ` a measure on the orbit. The conditions are those for the Poincaré transformations.
The standard Lorentz transformations must depend measurably on the four-momentum. The spin
representation must be continuous and unitary. In addition, momentum reversal must keep the
measure `μ`. This holds for the invariant measures on the massive and the massless orbits. Then
parity is a linear isometry, `Lorentz.ISL2C.inducedUnitaryParity`, and it keeps the inner product
of any two states.

Parity does not keep the spin representation in general. It turns the unitary induced
representation of the spin representation `D` into that of `D` composed with parity on the
little group, `Lorentz.SL2C.parityLittleGroupEquiv`. For a massless particle this reverses the
helicity. For a massive particle, take the identity as the matrix taking the rest momentum to its
parity transform. Then parity on the little group is the identity
(`Lorentz.SL2C.parityLittleGroupEquiv_one_restMomentum`), so the spin is kept. Applying
parity twice turns the spin at every momentum by one fixed element of the little group.

For a massive particle with the standard boosts `Lorentz.ISL2C.standardBoost`, parity only
reverses the momentum. Applying it twice gives back every state, so every state is the parity
transform of a state. For a massless particle of helicity `-n / 2`, for an integer `n`, applying
parity twice multiplies every state by the sign `(-1) ^ n`. This
holds for every choice of the standard Lorentz transformations and of the `SL(2, ℂ)` matrix
reversing the reference momentum. So here too every state is a parity transform.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryParity` : parity on the one-particle Hilbert space.
- `Lorentz.ISL2C.coeFn_inducedUnitaryParity` : at almost every momentum, it acts by parity on the
  wave function.
- `Lorentz.ISL2C.inner_inducedUnitaryParity` : it keeps transition amplitudes.
- `Lorentz.ISL2C.inducedUnitaryParity_inducedUnitaryRepresentation` : it turns each Poincaré
  transformation into its parity reflection, with the spin representation composed with parity
  on the little group.
- `Lorentz.ISL2C.coeFn_inducedUnitaryParity_inducedUnitaryParity` : applying it twice turns the
  spin at almost every momentum by one fixed element of the little group.
- `Lorentz.ISL2C.inducedUnitaryParity_inducedUnitaryRepresentationHelicity` : it turns a massless
  particle of one helicity into a massless particle of the opposite helicity.
- `Lorentz.ISL2C.inducedUnitaryParity_inducedUnitaryParity_helicityRepresentation` : applied twice
  to a massless particle of helicity `-n / 2`, it multiplies every state by `(-1) ^ n`.
- `Lorentz.ISL2C.inducedUnitaryParity_helicityRepresentation_surjective` : every massless state of
  definite helicity is a parity transform.
- `Lorentz.ISL2C.coeFn_inducedUnitaryParity_standardBoost` : with the standard boosts, parity on a
  massive particle only reverses the momentum.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_inducedUnitaryParity` : with the standard
  boosts, applying parity twice gives back every massive state.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_surjective` : with the standard boosts, every
  massive state is a parity transform.
- `Lorentz.ISL2C.inducedUnitaryParity_standardBoost_inducedUnitaryRepresentation` : with the
  standard boosts, parity keeps the spin representation of a massive particle.

## iii. Table of contents

- A. Parity on square-integrable wave functions
- B. Poincaré transformations
- C. Massless particles
- D. Massive particles

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the unitary parity operator on
  massive one-particle states, which keeps the spin, and on massless ones, which reverses the
  helicity. [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Quantum mechanics, parity as a unitary operator
  on the states. <https://en.wikipedia.org/wiki/Parity_(physics)#Quantum_mechanics>.
  [ref: wikipedia_parity_physics]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the one-particle Hilbert space with the invariant measure on the orbit.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory
open Lorentz.Vector (momentumReversal)

section General

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
  {J : SL(2, ℂ)} (hJ : toLorentzGroup J • q = (parity : LorentzGroup 3) • q)
  (D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  (μ : Measure (MulAction.orbit (restricted 3) q))
  (hμ : MeasurePreserving (momentumReversal q) μ μ)

/-!

## A. Parity on square-integrable wave functions

-/

/-- Parity on the one-particle Hilbert space of Wigner's induced representation. The states are
the square-integrable wave functions on the orbit of the reference momentum, for a measure `μ`
that momentum reversal keeps. The matrices of the standard Lorentz transformations `L` depend
measurably on the four-momentum. The spin representation `D` is continuous and unitary. The
matrix `J` in `SL(2, ℂ)` takes the reference momentum to its parity transform. Parity acts on a
state by `Lorentz.ISL2C.inducedParity`, applied to any wave function of the state. -/
def inducedUnitaryParity : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ where
  toFun f := (memLp_inducedParity L J hJ hL D hD hD' hμ (Lp.memLp f)).toLp
    (inducedParity L J hJ D f)
  map_add' f f' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [inducedParity_ae_eq L J hJ D hμ (Lp.coeFn_add f f')] with k hk
    rw [hk, map_add]
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [inducedParity_ae_eq L J hJ D hμ (Lp.coeFn_smul a f)] with k hk
    rw [hk, map_smul]
  norm_map' f := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      eLpNorm_inducedParity L J hJ hL D hD hD' hμ (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- At almost every four-momentum, parity on a state acts by parity on its wave function. -/
lemma coeFn_inducedUnitaryParity (f : Lp E 2 μ) :
    inducedUnitaryParity L hL hJ D hD hD' μ hμ f =ᵐ[μ] inducedParity L J hJ D f :=
  MemLp.coeFn_toLp (memLp_inducedParity L J hJ hL D hD hD' hμ (Lp.memLp f))

/-- Parity keeps the norm of every one-particle state. -/
lemma norm_inducedUnitaryParity (f : Lp E 2 μ) :
    ‖inducedUnitaryParity L hL hJ D hD hD' μ hμ f‖ = ‖f‖ :=
  (inducedUnitaryParity L hL hJ D hD hD' μ hμ).norm_map f

/-- Parity keeps the transition amplitude between any two one-particle states. -/
lemma inner_inducedUnitaryParity (f f' : Lp E 2 μ) :
    inner ℂ (inducedUnitaryParity L hL hJ D hD hD' μ hμ f)
      (inducedUnitaryParity L hL hJ D hD hD' μ hμ f') = inner ℂ f f' :=
  (inducedUnitaryParity L hL hJ D hD hD' μ hμ).inner_map_map f f'

/-- Applying parity twice to a one-particle state turns its spin at almost every four-momentum by
one fixed element of the lifted little group of the reference momentum. -/
lemma coeFn_inducedUnitaryParity_inducedUnitaryParity (f : Lp E 2 μ) :
    inducedUnitaryParity L hL hJ (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom)
        (continuous_comp_parityLittleGroupEquiv_apply J hJ D hD) (fun _ v => hD' _ v) μ hμ
        (inducedUnitaryParity L hL hJ D hD hD' μ hμ f) =ᵐ[μ]
      fun k => D ⟨parityConjugation J * J, parityConjugation_mul_mem_comap_stabilizer hJ⟩
        (f k) := by
  filter_upwards [coeFn_inducedUnitaryParity L hL hJ _ _ _ μ hμ
      (inducedUnitaryParity L hL hJ D hD hD' μ hμ f),
    inducedParity_ae_eq L J hJ (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom) hμ
      (coeFn_inducedUnitaryParity L hL hJ D hD hD' μ hμ f)] with k h1 h2
  rw [h1, h2, inducedParity_inducedParity]

/-!

## B. Poincaré transformations

-/

variable [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-- Parity turns every Poincaré transformation of the one-particle Hilbert space into its parity
reflection, with the spin representation composed with parity on the little group. -/
lemma inducedUnitaryParity_inducedUnitaryRepresentation (ℏ : ℝ) (g : ISL2C) (f : Lp E 2 μ) :
    inducedUnitaryParity L hL hJ D hD hD' μ hμ
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f) =
      inducedUnitaryRepresentation ℏ L hL (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom)
        (continuous_comp_parityLittleGroupEquiv_apply J hJ D hD) (fun _ v => hD' _ v) μ
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedUnitaryParity L hL hJ D hD hD' μ hμ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryParity L hL hJ D hD hD' μ hμ
      (inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f),
    inducedParity_ae_eq L J hJ D hμ (coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f),
    coeFn_inducedUnitaryRepresentation ℏ L hL _ _ _ μ
      ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
      (inducedUnitaryParity L hL hJ D hD hD' μ hμ f),
    inducedRepresentation_ae_eq ℏ L (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom)
      ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
      (coeFn_inducedUnitaryParity L hL hJ D hD hD' μ hμ f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, inducedParity_inducedRepresentation]

end General

/-!

## C. Massless particles

-/

section Massless

open Lorentz.Vector (masslessMomentum helicityRepresentation masslessOrbitMeasure
  minkowskiProduct_masslessMomentum_self timeComponent_pos_of_mem_massShell
  masslessMomentum_mem_massShell continuous_helicityRepresentation_apply
  norm_helicityRepresentation_apply)

variable (ℏ : ℝ) (c : SpeedOfLight) {E : ℝ} (hE : 0 < E) (n : ℤ)

local notation "μ₀" => masslessOrbitMeasure
  (minkowskiProduct_masslessMomentum_self (c := c) (E := E) (2 : Fin 3))
  (timeComponent_pos_of_mem_massShell (masslessMomentum_mem_massShell hE 2))

/-- Parity on the one-particle Hilbert space turns a massless particle of helicity `-n / 2`, for an
integer `n`, into a massless particle of helicity `n / 2`. -/
lemma inducedUnitaryParity_inducedUnitaryRepresentationHelicity {J : SL(2, ℂ)}
    (hJ : toLorentzGroup J • masslessMomentum c E (2 : Fin 3) =
      (parity : LorentzGroup 3) • masslessMomentum c E (2 : Fin 3)) (g : ISL2C) (f : Lp ℂ 2 μ₀) :
    inducedUnitaryParity (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE) hJ
        (helicityRepresentation c hE.ne' n) (continuous_helicityRepresentation_apply hE.ne' n)
        (norm_helicityRepresentation_apply hE.ne' n) μ₀
        (Vector.measurePreserving_momentumReversal_masslessOrbitMeasure _ _)
        (inducedUnitaryRepresentationHelicity ℏ c hE n g f) =
      inducedUnitaryRepresentationHelicity ℏ c hE (-n)
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedUnitaryParity (lightFrontBoost c hE) (measurable_coe_lightFrontBoost hE) hJ
          (helicityRepresentation c hE.ne' n) (continuous_helicityRepresentation_apply hE.ne' n)
          (norm_helicityRepresentation_apply hE.ne' n) μ₀
          (Vector.measurePreserving_momentumReversal_masslessOrbitMeasure _ _) f) := by
  rw [inducedUnitaryRepresentationHelicity_eq, inducedUnitaryRepresentationHelicity_eq,
    inducedUnitaryParity_inducedUnitaryRepresentation]
  simp only [Vector.helicityRepresentation_comp_parityLittleGroupEquiv]

end Massless

section MasslessParityTwice

open Lorentz.Vector (masslessMomentum helicityRepresentation continuous_helicityRepresentation_apply
  norm_helicityRepresentation_apply)

variable (c : SpeedOfLight) (n : ℤ) {E : ℝ} (hE : E ≠ 0)
  (L : StandardLorentzTransformation (masslessMomentum c E (2 : Fin 3)))
  (hL : Measurable fun p => (L p).1) {J : SL(2, ℂ)}
  (hJ : toLorentzGroup J • masslessMomentum c E (2 : Fin 3) =
    (parity : LorentzGroup 3) • masslessMomentum c E (2 : Fin 3))
  (μ : Measure (MulAction.orbit (restricted 3) (masslessMomentum c E (2 : Fin 3))))
  (hμ : MeasurePreserving (momentumReversal _) μ μ)

/-- Applying parity twice to a state of a massless particle of helicity `-n / 2`, for an integer
`n`, multiplies it by the sign `(-1) ^ n`. -/
lemma inducedUnitaryParity_inducedUnitaryParity_helicityRepresentation (f : Lp ℂ 2 μ) :
    inducedUnitaryParity L hL hJ (helicityRepresentation c hE (-n))
        (continuous_helicityRepresentation_apply hE (-n))
        (norm_helicityRepresentation_apply hE (-n)) μ hμ
        (inducedUnitaryParity L hL hJ (helicityRepresentation c hE n)
          (continuous_helicityRepresentation_apply hE n) (norm_helicityRepresentation_apply hE n)
          μ hμ f) = ((-1 : ℂ) ^ n) • f := by
  have h := coeFn_inducedUnitaryParity_inducedUnitaryParity L hL hJ
    (helicityRepresentation c hE n) (continuous_helicityRepresentation_apply hE n)
    (norm_helicityRepresentation_apply hE n) μ hμ f
  simp only [Vector.helicityRepresentation_comp_parityLittleGroupEquiv] at h
  refine Lp.ext (h.trans ?_)
  filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with k hk
  rw [hk, Vector.helicityRepresentation_parityConjugation_mul_apply hE n hJ, Pi.smul_apply,
    smul_eq_mul]

/-- Every state of a massless particle of helicity `n / 2`, for an integer `n`, is the parity
transform of a state of helicity `-n / 2`. -/
lemma inducedUnitaryParity_helicityRepresentation_surjective :
    Function.Surjective (inducedUnitaryParity L hL hJ (helicityRepresentation c hE n)
      (continuous_helicityRepresentation_apply hE n) (norm_helicityRepresentation_apply hE n)
      μ hμ) := by
  intro f
  have h := inducedUnitaryParity_inducedUnitaryParity_helicityRepresentation c (-n) hE L hL hJ μ hμ
    (((-1 : ℂ) ^ n) • f)
  simp only [neg_neg] at h
  refine ⟨_, h.trans ?_⟩
  rw [smul_smul, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), neg_add_cancel, zpow_zero, one_smul]

end MasslessParityTwice

/-!

## D. Massive particles

-/

section Massive

open Lorentz.Vector (restMomentum)

variable {c : SpeedOfLight} {m : ℝ} (hm : 0 < m) {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
  (hJ : toLorentzGroup 1 • (restMomentum c m : Vector 3) =
    (parity : LorentzGroup 3) • restMomentum c m)
  (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  (μ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  (hμ : MeasurePreserving (momentumReversal _) μ μ)

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, parity on a state of a massive particle reverses the momentum at almost every
four-momentum and leaves the spin state unchanged. -/
lemma coeFn_inducedUnitaryParity_standardBoost (f : Lp E 2 μ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD' μ hμ
      f =ᵐ[μ] fun k => f (momentumReversal _ k) := by
  filter_upwards [coeFn_inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm)
    hJ D hD hD' μ hμ f] with k hk
  rw [hk, inducedParity_standardBoost_apply]

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, applying parity twice gives back every state of a massive particle. -/
lemma inducedUnitaryParity_standardBoost_inducedUnitaryParity (f : Lp E 2 μ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD' μ hμ
      (inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD'
        μ hμ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedUnitaryParity_standardBoost hm hJ D hD hD' μ hμ
      (inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD'
        μ hμ f),
    hμ.quasiMeasurePreserving.ae (coeFn_inducedUnitaryParity_standardBoost hm hJ D hD hD' μ hμ f)]
    with k h1 h2
  rw [h1, h2, Vector.momentumReversal_momentumReversal]

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, every state of a massive particle is the parity transform of a state. -/
lemma inducedUnitaryParity_standardBoost_surjective :
    Function.Surjective (inducedUnitaryParity (standardBoost c hm)
      (measurable_coe_standardBoost hm) hJ D hD hD' μ hμ) :=
  fun f => ⟨_, inducedUnitaryParity_standardBoost_inducedUnitaryParity hm hJ D hD hD' μ hμ f⟩

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, parity turns every Poincaré transformation of the one-particle Hilbert space
of a massive particle into its parity reflection, with the same spin representation. -/
lemma inducedUnitaryParity_standardBoost_inducedUnitaryRepresentation
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3)
      (restMomentum c m : Vector 3)) μ] (ℏ : ℝ) (g : ISL2C) (f : Lp E 2 μ) :
    inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD' μ hμ
        (inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
          D hD hD' μ g f) =
      inducedUnitaryRepresentation ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
        D hD hD' μ ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedUnitaryParity (standardBoost c hm) (measurable_coe_standardBoost hm) hJ D hD hD'
          μ hμ f) := by
  rw [inducedUnitaryParity_inducedUnitaryRepresentation]
  simp only [parityLittleGroupEquiv_one_restMomentum hm.ne', MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_refl, MonoidHom.comp_id]

end Massive

end Lorentz.ISL2C
