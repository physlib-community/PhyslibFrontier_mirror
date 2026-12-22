/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.ISL2C
public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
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
- `Lorentz.ISL2C.momentumAction_smul_mem_massShell_iff` : positive-energy shells are invariant.

## iii. Table of contents

- A. Momentum orbits and stabilizers
- B. Independence of units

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

/-!

## B. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- The transformation law for four-momentum holds in every system of units. -/
lemma momentumAction_smul_isDimensionallyCorrect (g : ISL2C) :
    IsDimensionallyCorrect (fun (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      momentumAction.smul g p.val = toRestrictedLorentzGroup g.lorentz • p.val) := by
  intro u v
  funext p
  simp only [scaleUnit_apply_fun_left, momentumAction_smul]

/-- Translations preserve momentum in any units of length and momentum. -/
lemma momentumAction_smul_ofTranslation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (a : WithDim L𝓭 (SpaceTime 3))
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      momentumAction.smul (ofTranslation a.val) p.val = p.val) := by
  intro u v
  funext a p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, momentumAction_smul_ofTranslation]

/-- The identification of momentum orbits holds in every system of units. -/
lemma orbit_momentumAction_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      @MulAction.orbit ISL2C _ momentumAction.toSMul p.val =
        MulAction.orbit (restricted 3) p.val) := by
  intro u v
  funext p
  simp only [scaleUnit_apply_fun_left, orbit_momentumAction]

/-- The description of the full momentum stabilizer holds in every system of units. -/
lemma stabilizer_momentumAction_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      @MulAction.stabilizer ISL2C _ _ momentumAction p.val =
        (MulAction.stabilizer (restricted 3) p.val).comap
          (toRestrictedLorentzGroup.comp toSL2C)) := by
  intro u v
  funext p
  simp only [scaleUnit_apply_fun_left, stabilizer_momentumAction]

/-- Mass shell invariance holds in every system of units. -/
lemma momentumAction_smul_mem_massShell_iff_isDimensionallyCorrect (g : ISL2C) :
    IsDimensionallyCorrect (fun (c : SpeedOfLight) (m : WithDim M𝓭 ℝ)
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      momentumAction.smul g p.val ∈ massShell c m.val ↔ p.val ∈ massShell c m.val) := by
  intro u v
  funext c m p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, momentumAction_smul_mem_massShell_iff]

end Lorentz.ISL2C
