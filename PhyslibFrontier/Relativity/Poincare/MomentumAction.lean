/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ISL2C
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
public import PhyslibFrontier.Relativity.SL2C.ParityConjugation
/-!

# The action of the Poincaré cover on four-momenta

## i. Overview

A translation can change the phase of a momentum eigenstate but not its four-momentum.
Thus only the Lorentz part acts on the momentum label. This gives exactly the restricted
Lorentz orbits, but the stabilizer in the full cover includes all translations as well
as the lifted Lorentz little group.

Physlib uses the same Lean type for spacetime points and four-momenta. We pass the momentum
action explicitly so that the usual scalar action notation still denotes the affine action
on spacetime.

## ii. Key results

- `Lorentz.ISL2C.momentumAction` : the action through the restricted Lorentz group.
- `Lorentz.ISL2C.orbit_momentumAction` : passing to the cover leaves momentum orbits unchanged.
- `Lorentz.ISL2C.stabilizer_momentumAction` : the stabilizer is the inverse image of the
  Lorentz little group.
- `Lorentz.ISL2C.momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul` : a Lorentz
  transformation undoes its inverse on a momentum orbit.
- `Lorentz.ISL2C.momentumAction_smul_mem_massShell_iff` : positive-energy shells are invariant.
- `Lorentz.ISL2C.momentumAction_smul_parity_smul` : a Lorentz part conjugated by parity moves
  parity-reflected four-momenta like the original moves the original four-momenta.

## iii. Table of contents

- A. Momentum orbits and stabilizers

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orbits and stability subgroups.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open SL2C LorentzGroup Lorentz.Vector

/-!

## A. Momentum orbits and stabilizers

-/

/-- The action of the Poincaré cover on four-momentum forgets the translation and applies
only the Lorentz transformation. Unlike the spacetime action, this fixes zero. -/
@[instance_reducible]
noncomputable def momentumAction : MulAction ISL2C (Vector 3) :=
  MulAction.compHom _ (toRestrictedLorentzGroup.comp toSL2C)

/-- The momentum label transforms by the Lorentz part alone. -/
lemma momentumAction_smul (g : ISL2C) (p : Vector 3) :
    momentumAction.smul g p = toRestrictedLorentzGroup g.lorentz • p := rfl

/-- A four-momentum transformed by an element of the Poincaré cover, acting through its Lorentz
part, depends continuously on the element and the four-momentum. -/
lemma continuous_momentumAction_smul :
    Continuous fun x : ISL2C × Vector 3 => momentumAction.smul x.1 x.2 := by
  simp only [momentumAction_smul, Subgroup.smul_def, coe_toRestrictedLorentzGroup]
  exact (continuous_toLorentzGroup.comp (continuous_lorentz.comp continuous_fst)).smul
    continuous_snd

/-- A pure translation leaves every four-momentum unchanged. -/
@[simp]
lemma momentumAction_smul_ofTranslation (a : SpaceTime 3) (p : Vector 3) :
    momentumAction.smul (ofTranslation a) p = p := by
  rw [momentumAction_smul, lorentz_ofTranslation, map_one, one_smul]

/-- Transforming the four-momentum by the inverse of a Poincaré transformation and then by the
transformation itself gives back the original four-momentum. -/
@[simp]
lemma momentumAction_smul_inv_smul (g : ISL2C) (p : Vector 3) :
    momentumAction.smul g (momentumAction.smul g⁻¹ p) = p := by
  rw [momentumAction_smul, momentumAction_smul, ← mul_smul, ← map_mul, lorentz_inv,
    mul_inv_cancel, map_one, one_smul]

/-- Transforming the four-momentum by a Poincaré transformation and then by its inverse gives back
the original four-momentum. -/
@[simp]
lemma momentumAction_inv_smul_smul (g : ISL2C) (p : Vector 3) :
    momentumAction.smul g⁻¹ (momentumAction.smul g p) = p := by
  simpa only [inv_inv] using momentumAction_smul_inv_smul g⁻¹ p

open MatrixGroups in
/-- The Lorentz transformation given by the `SL(2, ℂ)` matrix `A` sends the four-momentum
`toRestrictedLorentzGroup A⁻¹ • k` back to `k`. Here `k` lies on the orbit of the four-momentum
`q` under the restricted Lorentz group. -/
lemma momentumAction_smul_ofSL2C_toRestrictedLorentzGroup_inv_smul (A : SL(2, ℂ))
    {q : Vector 3} (k : MulAction.orbit (restricted 3) q) :
    momentumAction.smul (ofSL2C A) ((toRestrictedLorentzGroup A⁻¹ • k :
      MulAction.orbit (restricted 3) q) : Vector 3) = k := by
  rw [momentumAction_smul, lorentz_ofSL2C, MulAction.orbit.coe_smul, map_inv, smul_inv_smul]

/-- Every restricted Lorentz transformation lifts to the cover, so the two groups give
exactly the same orbit of each four-momentum. -/
lemma orbit_momentumAction (p : Vector 3) :
    @MulAction.orbit ISL2C _ momentumAction.toSMul p = MulAction.orbit (restricted 3) p := by
  ext q
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨toRestrictedLorentzGroup g.lorentz, rfl⟩
  · rintro ⟨Λ, rfl⟩
    obtain ⟨A, rfl⟩ := toRestrictedLorentzGroup_surjective Λ
    exact ⟨ofSL2C A, rfl⟩

/-- The full momentum stabilizer consists of arbitrary translations together with the lifts
of the restricted Lorentz little group. -/
lemma stabilizer_momentumAction (p : Vector 3) :
    @MulAction.stabilizer ISL2C _ _ momentumAction p =
      (MulAction.stabilizer (restricted 3) p).comap (toRestrictedLorentzGroup.comp toSL2C) := by
  ext g
  rfl

/-- The cover preserves each positive-energy mass shell, including the massless shell. -/
lemma momentumAction_smul_mem_massShell_iff (g : ISL2C) {c : SpeedOfLight} {m : ℝ} {p : Vector 3} :
    momentumAction.smul g p ∈ massShell c m ↔ p ∈ massShell c m :=
  lorentzGroup_smul_mem_massShell_iff (isOrthochronous_of_restricted
    (toRestrictedLorentzGroup g.lorentz))

/-- Reflecting an element of the Poincaré cover by parity conjugation of its Lorentz part makes it
send parity-reflected four-momenta to the parity-reflected images. -/
lemma momentumAction_smul_parity_smul (g : ISL2C) (b : SpaceTime 3) (p : Vector 3) :
    momentumAction.smul (⟨b, parityConjugation g.lorentz⟩ : ISL2C)
        ((parity : LorentzGroup 3) • p) =
      (parity : LorentzGroup 3) • momentumAction.smul g p := by
  rw [momentumAction_smul, momentumAction_smul, Subgroup.smul_def, Subgroup.smul_def,
    coe_toRestrictedLorentzGroup, coe_toRestrictedLorentzGroup]
  exact toLorentzGroup_parityConjugation_smul_parity_smul g.lorentz p

/-- On an orbit of four-momenta, reversing the momentum and then undoing the Lorentz part of an
element of the Poincaré cover is the same as undoing the parity-conjugated Lorentz part and then
reversing the momentum. -/
lemma toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal (g : ISL2C) (b : SpaceTime 3)
    {q : Vector 3} (k : MulAction.orbit (restricted 3) q) :
    toRestrictedLorentzGroup g⁻¹.lorentz • momentumReversal q k =
      momentumReversal q (toRestrictedLorentzGroup
        (⟨b, parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • k) := by
  rw [lorentz_inv, lorentz_inv, ← map_inv,
    momentumReversal_toRestrictedLorentzGroup_parityConjugation_smul]

lemma toRestrictedLorentzGroup_inv_lorentz_smul_coe_momentumReversal (g : ISL2C) (b : SpaceTime 3)
    {q : Vector 3} (k : MulAction.orbit (restricted 3) q) :
    toRestrictedLorentzGroup g⁻¹.lorentz • (momentumReversal q k : Vector 3) =
      momentumReversal q (toRestrictedLorentzGroup
        (⟨b, parityConjugation g.lorentz⟩ : ISL2C)⁻¹.lorentz • k) := by
  rw [← MulAction.orbit.coe_smul, toRestrictedLorentzGroup_inv_lorentz_smul_momentumReversal g b k]

end Lorentz.ISL2C
