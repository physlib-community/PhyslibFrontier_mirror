/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.StandardLorentzTransformation
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
/-!

# The Wigner element of parity

## i. Overview

In Wigner's construction a standard Lorentz transformation `L p` is chosen for each four-momentum
`p` of an orbit. It takes a reference momentum `q` to `p`. Parity reverses the momentum `p`. It
also conjugates `L p`, and the parity conjugate takes the reversed reference momentum
`parity • q` to `parity • p`. This need not be the standard transformation `L (parity • p)`. An
`SL(2, ℂ)` matrix `J` taking `q` to `parity • q` brings the reference momentum back. What is left
is a matrix of the lifted little group of `q`.

This matrix is `Lorentz.ISL2C.parityWignerElement L J p`. It is the analogue for parity of the
Wigner element of a Lorentz transformation. That is the little-group element that a Lorentz
transformation induces at a momentum. In the induced representations, parity turns the spin at
`p` by it.

The Wigner element of a Poincaré transformation at a reversed momentum is determined by the
Wigner element of the parity-reflected transformation at the original momentum. The parity Wigner
elements relate the two. The standard transformation at the reversed momentum is the parity
conjugate of the one at `p`, corrected by the Wigner element of parity. This carries polarization
vectors from `p` to the reversed momentum.

When the standard transformations depend measurably on the four-momentum, so does the Wigner
element of parity. This lets parity act on square-integrable wave functions.

## ii. Key results

- `Lorentz.ISL2C.parityWignerElement` : the little-group element relating the parity conjugate of
  the standard transformation at `p` to the one at the reversed momentum.
- `Lorentz.ISL2C.parityWignerElement_mem_comap_stabilizer` : it belongs to the lifted little group
  of the reference momentum.
- `Lorentz.ISL2C.wignerElement_parity_smul` : the Wigner element at a reversed momentum, in terms
  of that of the parity-reflected Poincaré transformation.
- `Lorentz.ISL2C.toLorentzGroup_parity_smul_smul` : the standard transformation at the reversed
  momentum, in terms of the one at the original momentum and the Wigner element of parity.
- `Lorentz.ISL2C.parityConjugation_mul_mul_inv_mul_parityWignerElement_parity_smul` : applying the
  parity Wigner element twice gives a constant element of the little group.
- `Lorentz.ISL2C.aestronglyMeasurable_parityWignerElement` : measurable standard transformations
  give a measurable Wigner element of parity in the little group.

## iii. Table of contents

- A. The Wigner element of parity
- B. Wigner elements at reversed momenta
- C. Measurability

## iv. References

* Weinberg, The Quantum Theory of Fields, Volume 1, section 2.6, the action of parity on
  one-particle states through the standard Lorentz transformations, with the rotation by `π` about
  the y axis for massless particles. [ref: weinberg1995_qft1]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (11)–(13), the Wigner element of a Lorentz transformation.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory
open scoped Matrix
open Lorentz.Vector (momentumReversal parity_smul_mem_orbit)

/-!

## A. The Wigner element of parity

-/

/-- The Wigner element of parity at the four-momentum `p`. Here `L` gives the standard Lorentz
transformations. The matrix `J` in `SL(2, ℂ)` takes the reference momentum to its parity
transform. Apply the standard transformation at the reversed momentum `parity • p`. Then apply the
parity conjugate of `J * (L p)⁻¹`, which returns to the reference momentum. -/
def parityWignerElement (L : Vector 3 → SL(2, ℂ)) (J : SL(2, ℂ)) (p : Vector 3) : SL(2, ℂ) :=
  parityConjugation (J * (L p)⁻¹) * L ((parity : LorentzGroup 3) • p)

lemma parityWignerElement_eq (L : Vector 3 → SL(2, ℂ)) (J : SL(2, ℂ)) (p : Vector 3) :
    parityWignerElement L J p =
      parityConjugation (J * (L p)⁻¹) * L ((parity : LorentzGroup 3) • p) := rfl

variable {q : Vector 3}

/-- At a four-momentum `p` of the orbit, the Wigner element of parity belongs to the lifted little
group of the reference momentum `q`. -/
lemma parityWignerElement_mem_comap_stabilizer (L : StandardLorentzTransformation q)
    {J : SL(2, ℂ)} (hJ : toLorentzGroup J • q = (parity : LorentzGroup 3) • q) {p : Vector 3}
    (hp : p ∈ MulAction.orbit (restricted 3) q) :
    parityWignerElement L J p ∈ (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, parityWignerElement, map_mul, mul_smul,
    L.toLorentzGroup_smul_eq (parity_smul_mem_orbit hp),
    toLorentzGroup_parityConjugation_smul_parity_smul, map_mul, map_inv, mul_smul,
    inv_smul_eq_iff.2 (L.toLorentzGroup_smul_eq hp).symm, hJ, parity_smul_parity_smul]

/-!

## B. Wigner elements at reversed momenta

-/

/-- The Wigner element of a Poincaré transformation at a reversed momentum is determined by the
Wigner element of its parity reflection at the original momentum. -/
lemma wignerElement_parity_smul (L : Vector 3 → SL(2, ℂ)) (J : SL(2, ℂ)) (g : ISL2C)
    (b : SpaceTime 3) (p : Vector 3) :
    wignerElement L g ((parity : LorentzGroup 3) • p) =
      (parityWignerElement L J
        (momentumAction.smul (⟨b, parityConjugation g.lorentz⟩ : ISL2C) p))⁻¹ *
        parityConjugation (J * wignerElement L ⟨b, parityConjugation g.lorentz⟩ p * J⁻¹) *
        parityWignerElement L J p := by
  have h : momentumAction.smul g ((parity : LorentzGroup 3) • p) = (parity : LorentzGroup 3) •
      momentumAction.smul (⟨b, parityConjugation g.lorentz⟩ : ISL2C) p := by
    rw [momentumAction_smul, momentumAction_smul, Subgroup.smul_def, Subgroup.smul_def,
      coe_toRestrictedLorentzGroup, coe_toRestrictedLorentzGroup,
      ← toLorentzGroup_parityConjugation_smul_parity_smul, parityConjugation_parityConjugation]
  simp only [wignerElement, parityWignerElement, h, map_mul, map_inv,
    parityConjugation_parityConjugation]
  group

/-- For any `SL(2, ℂ)` matrix `J` used to bring the reversed reference momentum back, the standard
Lorentz transformation at the reversed momentum is the parity conjugate of the one at the original
momentum, corrected by the Wigner element of parity. -/
lemma toLorentzGroup_parity_smul_smul (L : Vector 3 → SL(2, ℂ)) (J : SL(2, ℂ)) (p v : Vector 3) :
    toLorentzGroup (L ((parity : LorentzGroup 3) • p)) • v =
      (parity : LorentzGroup 3) • toLorentzGroup (L p) • (toLorentzGroup J)⁻¹ •
        (parity : LorentzGroup 3) • toLorentzGroup (parityWignerElement L J p) • v := by
  have hP : (parity : LorentzGroup 3)⁻¹ = parity := inv_eq_of_mul_eq_one_right parity_mul_parity
  have h : L ((parity : LorentzGroup 3) • p) =
      (parityConjugation (J * (L p)⁻¹))⁻¹ * parityWignerElement L J p := by
    rw [parityWignerElement_eq, inv_mul_cancel_left]
  rw [h, map_mul, map_inv, toLorentzGroup_parityConjugation, map_mul, map_inv]
  simp only [_root_.mul_inv_rev, inv_inv, hP, mul_smul]

/-- Parity applied twice through its Wigner elements, at a four-momentum and at the reversed one,
gives a fixed `SL(2, ℂ)` matrix that does not depend on the four-momentum. -/
lemma parityConjugation_mul_mul_inv_mul_parityWignerElement_parity_smul
    (L : Vector 3 → SL(2, ℂ)) (J : SL(2, ℂ)) (p : Vector 3) :
    parityConjugation (J * parityWignerElement L J p * J⁻¹) *
        parityWignerElement L J ((parity : LorentzGroup 3) • p) = parityConjugation J * J := by
  simp only [parityWignerElement, map_mul, map_inv, parityConjugation_parityConjugation,
    parity_smul_parity_smul]
  group

/-!

## C. Measurability

-/

/-- Measurable standard Lorentz transformations give a measurable matrix of the Wigner element of
parity. -/
lemma measurable_coe_parityWignerElement {L : Vector 3 → SL(2, ℂ)}
    (hL : Measurable fun p => (L p).1) (J : SL(2, ℂ)) :
    Measurable fun p => (parityWignerElement L J p).1 := by
  have h1 : Measurable fun p => ((L p).1 * (J⁻¹ : SL(2, ℂ)).1)ᴴ :=
    (continuous_id.matrix_mul continuous_const).matrix_conjTranspose.measurable.comp hL
  have h2 : Measurable fun p => (L ((parity : LorentzGroup 3) • p)).1 :=
    hL.comp (continuous_const_smul _).measurable
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [parityWignerElement, Matrix.SpecialLinearGroup.coe_mul, coe_parityConjugation,
    mul_inv_rev, inv_inv, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => h1.eval_matrix.mul h2.eval_matrix

/-- Measurable standard Lorentz transformations give a Wigner element of parity that depends
measurably on the momentum on the orbit. -/
lemma aestronglyMeasurable_parityWignerElement (L : StandardLorentzTransformation q)
    (hL : Measurable fun p => (L p).1) {J : SL(2, ℂ)}
    (hJ : toLorentzGroup J • q = (parity : LorentzGroup 3) • q)
    (μ : Measure (MulAction.orbit (restricted 3) q)) :
    AEStronglyMeasurable (fun k : MulAction.orbit (restricted 3) q =>
      (⟨parityWignerElement L J k, parityWignerElement_mem_comap_stabilizer L hJ k.2⟩ :
        (MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)) μ :=
  SL2C.aestronglyMeasurable_comap_stabilizer_of_measurable_coe
    ((measurable_coe_parityWignerElement hL J).comp measurable_subtypeVal) μ

end Lorentz.ISL2C
