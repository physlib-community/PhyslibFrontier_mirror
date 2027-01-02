/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ParityWignerElement
public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
public import PhyslibFrontier.Relativity.Poincare.StandardBoost
public import PhyslibFrontier.Relativity.SL2C.ParityLittleGroupEquiv
/-!

# Parity on Wigner's induced representations

## i. Overview

Parity reflects space. It is not part of the restricted Poincaré group, but it conjugates every
restricted Poincaré transformation into another one. On the one-particle states it should act
by an operator `P` with `P U(g) = U(g') P`. Here `g'` is the parity reflection of the element `g`
of the Poincaré cover. Its translation is reflected and its Lorentz part is parity-conjugated.

In Wigner's construction the states are wave functions on a momentum orbit. Their values are
spin states, on which the lifted little group of a reference momentum `q` acts by a
representation `D`. Parity reverses the momentum. So the new wave function at the four-momentum
`k` is the old one at the reversed momentum, turned by the Wigner element of parity at `k`. This
is `Lorentz.ISL2C.inducedParity L J hJ D`. Here `L` gives the standard Lorentz transformations.
The matrix `J` in `SL(2, ℂ)` takes `q` to its parity transform.

Parity does not in general keep the spin representation. It turns the induced representation of
`D` into the induced representation of `D` composed with parity on the little group,
`Lorentz.SL2C.parityLittleGroupEquiv J hJ`. For a massless particle of helicity `-n / 2`, parity
gives the helicity `n / 2`. For a massive particle with the standard boosts
`Lorentz.ISL2C.standardBoost`, the matrix `J` can be the identity. Parity then just reverses the
momentum, and keeps the spin representation.

Parity keeps the length of the spin state, and momentum reversal keeps the invariant measures on
the orbits. So parity sends square-integrable wave functions to square-integrable ones, with the
same norm. Parity on the one-particle Hilbert space is `Lorentz.ISL2C.inducedUnitaryParity`.

## ii. Key results

- `Lorentz.ISL2C.inducedParity` : parity on the wave functions of an induced representation.
- `Lorentz.ISL2C.inducedParity_inducedRepresentation` : parity turns each Poincaré transformation
  into its parity reflection, with the spin representation composed with parity on the little
  group.
- `Lorentz.ISL2C.inducedParity_inducedParity` : applying parity twice turns the spin by one fixed
  element of the lifted little group of the reference momentum.
- `Lorentz.ISL2C.norm_inducedParity_apply` : for a unitary spin representation, parity keeps the
  length of the spin state.
- `Lorentz.ISL2C.inducedParity_inducedRepresentation_helicityRepresentation` : parity turns a
  massless particle of one helicity into a massless particle of the opposite helicity.
- `Lorentz.ISL2C.inducedParity_standardBoost_apply` : with the standard boosts, parity on a
  massive particle only reverses the momentum.
- `Lorentz.ISL2C.inducedParity_standardBoost_inducedRepresentation` : with the standard boosts,
  parity keeps the spin representation of a massive particle.
- `Lorentz.ISL2C.memLp_inducedParity` : parity keeps square-integrable wave functions square
  integrable.

## iii. Table of contents

- A. Parity on wave functions
- B. Poincaré transformations
- C. Massless particles
- D. Massive particles
- E. Square-integrable wave functions

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on massive
  one-particle states, which keeps the spin, and on massless ones, which reverses the helicity.
  [ref: weinberg1995_qft1]
* Wikipedia contributors, Parity (physics), section Odd, helicity as a quantity odd under parity.
  <https://en.wikipedia.org/wiki/Parity_(physics)#Odd>. [ref: wikipedia_parity_physics]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (11)–(13), the induced representations.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup
open Lorentz.Vector (momentumReversal coe_momentumReversal_apply momentumReversal_momentumReversal)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q : Vector 3}

/-!

## A. Parity on wave functions

-/

/-- Parity on the wave functions of Wigner's induced representation. Here `L` gives the standard
Lorentz transformations. The matrix `J` in `SL(2, ℂ)` takes the reference momentum to its parity
transform. `D` is the spin representation of the lifted little group. The new wave function at
the four-momentum `k` is the old one at the reversed momentum, turned by the Wigner element of
parity at `k`. -/
def inducedParity (L : StandardLorentzTransformation q) (J : SL(2, ℂ))
    (hJ : toLorentzGroup J • q = (parity : LorentzGroup 3) • q)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V) :
    (MulAction.orbit (restricted 3) q → V) →ₗ[ℂ] (MulAction.orbit (restricted 3) q → V) where
  toFun ψ k := D ⟨parityWignerElement L J k, parityWignerElement_mem_comap_stabilizer L hJ k.2⟩
    (ψ (momentumReversal q k))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

variable (L : StandardLorentzTransformation q) (J : SL(2, ℂ))
  (hJ : toLorentzGroup J • q = (parity : LorentzGroup 3) • q)
  (D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V)

lemma inducedParity_apply (ψ : MulAction.orbit (restricted 3) q → V)
    (k : MulAction.orbit (restricted 3) q) :
    inducedParity L J hJ D ψ k =
      D ⟨parityWignerElement L J k, parityWignerElement_mem_comap_stabilizer L hJ k.2⟩
        (ψ (momentumReversal q k)) := rfl

/-- For a unitary spin representation, the parity-transformed wave function at the four-momentum
`k` has the same length as the old wave function at the reversed momentum. -/
lemma norm_inducedParity_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : ∀ W v, ‖D W v‖ = ‖v‖) (ψ : MulAction.orbit (restricted 3) q → E)
    (k : MulAction.orbit (restricted 3) q) :
    ‖inducedParity L J hJ D ψ k‖ = ‖ψ (momentumReversal q k)‖ := by
  rw [inducedParity_apply, hD]

/-- Applying parity twice to a wave function of Wigner's induced representation turns its spin at
every four-momentum by one fixed element of the lifted little group of the reference momentum. -/
lemma inducedParity_inducedParity (ψ : MulAction.orbit (restricted 3) q → V) :
    inducedParity L J hJ (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom)
        (inducedParity L J hJ D ψ) =
      fun k => D ⟨parityConjugation J * J, parityConjugation_mul_mem_comap_stabilizer hJ⟩
        (ψ k) := by
  funext k
  rw [inducedParity_apply, inducedParity_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← mul_apply_eq_comp, ← map_mul]
  refine congrArg₂ (fun A v => D A v) (Subtype.ext ?_) (congrArg ψ
    (momentumReversal_momentumReversal k))
  rw [Subgroup.coe_mul, coe_parityLittleGroupEquiv_apply]
  dsimp only
  rw [coe_momentumReversal_apply]
  exact parityConjugation_mul_mul_inv_mul_parityWignerElement_parity_smul L J k

/-!

## B. Poincaré transformations

-/

/-- Parity turns every Poincaré transformation of Wigner's induced representation into its parity
reflection, with the spin representation composed with parity on the little group. -/
lemma inducedParity_inducedRepresentation (ℏ : ℝ) (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → V) :
    inducedParity L J hJ D (inducedRepresentation ℏ L D g ψ) =
      inducedRepresentation ℏ L (D.comp (parityLittleGroupEquiv J hJ).toMonoidHom)
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedParity L J hJ D ψ) := by
  funext k
  have hk := toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g
    ((parity : LorentzGroup 3) • g.translation) k
  have hk' : momentumAction.smul
      (⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩ : ISL2C)
      ((toRestrictedLorentzGroup (⟨(parity : LorentzGroup 3) • g.translation,
        parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • k : MulAction.orbit (restricted 3) q) :
        Vector 3) = k := by
    rw [MulAction.orbit.coe_smul, ← momentumAction_smul, momentumAction_smul_inv_smul]
  rw [inducedParity_apply, inducedRepresentation_apply, inducedRepresentation_apply,
    inducedParity_apply, map_smul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  refine congrArg₂ (· • ·) (congrArg _ (translationPhase_inv_lorentz_smul_momentumReversal ℏ g k))
    (congrArg₂ (fun A v => D A v) (Subtype.ext ?_) (congrArg ψ hk))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_parityLittleGroupEquiv_apply]
  dsimp only
  rw [toRestrictedLorentzGroup_inv_lorentz_smul_coe_momentumReversal g
    ((parity : LorentzGroup 3) • g.translation) k, coe_momentumReversal_apply,
    wignerElement_parity_smul L J g ((parity : LorentzGroup 3) • g.translation), hk']
  simp only [MulAction.orbit.coe_smul]
  group

/-!

## C. Massless particles

-/

/-- Parity turns a massless particle of helicity `-n / 2`, for an integer `n`, into a massless
particle of helicity `n / 2`. -/
lemma inducedParity_inducedRepresentation_helicityRepresentation (ℏ : ℝ) {c : SpeedOfLight}
    {E : ℝ} (hE : E ≠ 0) (n : ℤ)
    (L : StandardLorentzTransformation (Vector.masslessMomentum c E (2 : Fin 3)))
    {J : SL(2, ℂ)} (hJ : toLorentzGroup J • Vector.masslessMomentum c E (2 : Fin 3) =
      (parity : LorentzGroup 3) • Vector.masslessMomentum c E (2 : Fin 3))
    (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (Vector.masslessMomentum c E (2 : Fin 3)) → ℂ) :
    inducedParity L J hJ (Vector.helicityRepresentation c hE n)
        (inducedRepresentation ℏ L (Vector.helicityRepresentation c hE n) g ψ) =
      inducedRepresentation ℏ L (Vector.helicityRepresentation c hE (-n))
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedParity L J hJ (Vector.helicityRepresentation c hE n) ψ) := by
  rw [inducedParity_inducedRepresentation,
    Vector.helicityRepresentation_comp_parityLittleGroupEquiv]

/-!

## D. Massive particles

-/

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, parity on the wave functions of a massive particle reverses the momentum and
leaves the spin state unchanged. -/
lemma inducedParity_standardBoost_apply {c : SpeedOfLight} {m : ℝ} (hm : 0 < m)
    (hJ : toLorentzGroup 1 • (Vector.restMomentum c m : Vector 3) =
      (parity : LorentzGroup 3) • Vector.restMomentum c m)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (Vector.restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) V)
    (ψ : MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3) → V)
    (k : MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3)) :
    inducedParity (standardBoost c hm) 1 hJ D ψ k = ψ (momentumReversal _ k) := by
  have h : (⟨parityWignerElement (standardBoost c hm) 1 k,
      parityWignerElement_mem_comap_stabilizer _ hJ k.2⟩ : (MulAction.stabilizer (restricted 3)
        (Vector.restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) = 1 :=
    Subtype.ext (parityWignerElement_standardBoost hm k)
  rw [inducedParity_apply, h, map_one, one_apply_eq_self]

/-- With the standard boosts, and the identity as the `SL(2, ℂ)` matrix taking the rest momentum to
its parity transform, parity turns every Poincaré transformation of the wave functions of a massive
particle into its parity reflection, with the same spin representation. -/
lemma inducedParity_standardBoost_inducedRepresentation (ℏ : ℝ) {c : SpeedOfLight} {m : ℝ}
    (hm : 0 < m) (hJ : toLorentzGroup 1 • (Vector.restMomentum c m : Vector 3) =
      (parity : LorentzGroup 3) • Vector.restMomentum c m)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3)
      (Vector.restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) V) (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) (Vector.restMomentum c m : Vector 3) → V) :
    inducedParity (standardBoost c hm) 1 hJ D (inducedRepresentation ℏ (standardBoost c hm) D g ψ) =
      inducedRepresentation ℏ (standardBoost c hm) D
        ⟨(parity : LorentzGroup 3) • g.translation, parityConjugation g.lorentz⟩
        (inducedParity (standardBoost c hm) 1 hJ D ψ) := by
  rw [inducedParity_inducedRepresentation, parityLittleGroupEquiv_one_restMomentum hm.ne',
    MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl, MonoidHom.comp_id]

/-!

## E. Square-integrable wave functions

-/

section SquareIntegrable

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure (MulAction.orbit (restricted 3) q)}

/-- Parity sends wave functions that agree at almost every momentum to wave functions that agree
at almost every momentum. -/
lemma inducedParity_ae_eq (hμ : MeasurePreserving (momentumReversal q) μ μ)
    {ψ φ : MulAction.orbit (restricted 3) q → V} (h : ψ =ᵐ[μ] φ) :
    inducedParity L J hJ D ψ =ᵐ[μ] inducedParity L J hJ D φ := by
  filter_upwards [hμ.quasiMeasurePreserving.ae_eq_comp h] with k hk
  rw [inducedParity_apply, inducedParity_apply]
  exact congrArg _ hk

/-- Parity sends a measurable wave function on the orbit to a measurable one. -/
lemma aestronglyMeasurable_inducedParity (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hμ : MeasurePreserving (momentumReversal q) μ μ) {ψ : MulAction.orbit (restricted 3) q → E}
    (hψ : AEStronglyMeasurable ψ μ) : AEStronglyMeasurable (inducedParity L J hJ D ψ) μ :=
  hD.comp_aestronglyMeasurable ((aestronglyMeasurable_parityWignerElement L hL hJ μ).prodMk
    (hψ.comp_measurePreserving hμ))

/-- For a unitary spin representation and a measure on the orbit kept by momentum reversal,
parity sends a wave function whose norm is integrable to the power `p` to one with the same
property. -/
lemma memLp_inducedParity (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (hμ : MeasurePreserving (momentumReversal q) μ μ)
    {ψ : MulAction.orbit (restricted 3) q → E} {p : ENNReal} (hψ : MemLp ψ p μ) :
    MemLp (inducedParity L J hJ D ψ) p μ :=
  (hψ.comp_measurePreserving hμ).congr_norm
    (aestronglyMeasurable_inducedParity L J hJ hL D hD hμ hψ.aestronglyMeasurable)
    (ae_of_all _ fun k => (norm_inducedParity_apply L J hJ D hD' ψ k).symm)

/-- For a unitary spin representation and a measure on the orbit kept by momentum reversal,
parity keeps the norm of a wave function in the space of functions whose norm is integrable to the
power `p`. -/
lemma eLpNorm_inducedParity (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × E => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖) (hμ : MeasurePreserving (momentumReversal q) μ μ)
    {ψ : MulAction.orbit (restricted 3) q → E} (hψ : AEStronglyMeasurable ψ μ) (p : ENNReal) :
    eLpNorm (inducedParity L J hJ D ψ) p μ = eLpNorm ψ p μ := by
  rw [← eLpNorm_comp_measurePreserving hψ hμ]
  exact eLpNorm_congr_norm_ae (aestronglyMeasurable_inducedParity L J hJ hL D hD hμ hψ)
    (hψ.comp_measurePreserving hμ) (ae_of_all _ (norm_inducedParity_apply L J hJ D hD' ψ))

end SquareIntegrable

end Lorentz.ISL2C
