/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.MomentumAction
/-!

# Wigner elements of the Poincaré cover

## i. Overview

To compare spin states at different momenta, choose a lifted Lorentz transformation from
one reference momentum to each momentum on its orbit. After transforming a state, undo the
choice at the new momentum. What remains fixes the reference momentum and can therefore
act on the internal states through a representation of its little group.

For massive particles this is the Wigner rotation in the double cover. The same construction
works for lightlike momenta, where the little group contains more than rotations.
We use a function on all momenta for convenience. Only its values on the orbit matter,
and we do not assume measurability here.

## ii. Key results

- `Lorentz.ISL2C.wignerElement_mem_comap_stabilizer` : the lifted little group property.
- `Lorentz.ISL2C.wignerElement_mul` : the cocycle law for successive transformations.

## iii. Table of contents

- A. Return to the reference momentum
- B. Independence of units

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (11)–(13).
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup

/-!

## A. Return to the reference momentum

-/

/-- The Wigner element of a lifted Poincaré transformation `g` at momentum `p`.
Choose lifted standard transformations `L` that take a fixed reference momentum to each
momentum on its orbit. Apply `L p`, then the Lorentz part of `g`, then undo the standard
transformation at the new momentum `momentumAction.smul g p`. The result fixes the reference
momentum. Keeping the lift retains the sign needed for half-integer spin. -/
noncomputable def wignerElement (L : Vector 3 → SL(2, ℂ)) (g : ISL2C) (p : Vector 3) :
    SL(2, ℂ) :=
  (L (momentumAction.smul g p))⁻¹ * g.lorentz * L p

variable (L : Vector 3 → SL(2, ℂ))

/-- If the standard transformations take the reference momentum to the initial and final
momenta respectively, the Wigner element belongs to the lifted little group. -/
lemma wignerElement_mem_comap_stabilizer (g : ISL2C) (q p : Vector 3)
    (hp : toRestrictedLorentzGroup (L p) • q = p)
    (hg : toRestrictedLorentzGroup (L (momentumAction.smul g p)) • q = momentumAction.smul g p) :
    wignerElement L g p ∈ (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup := by
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, wignerElement, map_mul, map_mul,
    map_inv, mul_smul, hp, mul_smul, inv_smul_eq_iff]
  exact hg.symm

/-- A pure translation contributes no little-group transformation. Its phase in a
momentum eigenstate is separate. -/
@[simp]
lemma wignerElement_ofTranslation (a : SpaceTime 3) (p : Vector 3) :
    wignerElement L (ofTranslation a) p = 1 := by
  simp [wignerElement]

/-- The cocycle law: the Wigner element of the composite transformation `g * h` at
momentum `p` acts by the Wigner element of `h` at `p`, followed by that of `g` at the
momentum produced by `h`. -/
lemma wignerElement_mul (g h : ISL2C) (p : Vector 3) :
    wignerElement L (g * h) p = wignerElement L g (momentumAction.smul h p) *
      wignerElement L h p := by
  simp only [wignerElement, momentumAction_smul, lorentz_mul, map_mul, mul_smul, mul_assoc,
    mul_inv_cancel_left]

/-!

## B. Independence of units

-/

open Dimension UnitDependent LTMCTUnitChoices

/-- Little-group membership holds in any momentum units, with the standard transformations
chosen for the numerical momenta in those units. -/
lemma wignerElement_mem_comap_stabilizer_isDimensionallyCorrect (g : ISL2C) :
    IsDimensionallyCorrect (fun (q p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      toRestrictedLorentzGroup (L p.val) • q.val = p.val →
      toRestrictedLorentzGroup (L (momentumAction.smul g p.val)) • q.val =
        momentumAction.smul g p.val →
      wignerElement L g p.val ∈ (MulAction.stabilizer (restricted 3) q.val).comap
        toRestrictedLorentzGroup) := by
  intro u v
  funext q p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left]
  exact propext ⟨fun _ => wignerElement_mem_comap_stabilizer L g _ _,
    fun _ => wignerElement_mem_comap_stabilizer L g _ _⟩

/-- Translation triviality holds in every system of length and momentum units. -/
lemma wignerElement_ofTranslation_isDimensionallyCorrect :
    IsDimensionallyCorrect (fun (a : WithDim L𝓭 (SpaceTime 3))
      (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      wignerElement L (ofTranslation a.val) p.val = 1) := by
  intro u v
  funext a p
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, wignerElement_ofTranslation]

/-- The cocycle law holds in every system of momentum units. -/
lemma wignerElement_mul_isDimensionallyCorrect (g h : ISL2C) :
    IsDimensionallyCorrect (fun (p : WithDim (M𝓭 * (L𝓭 * T𝓭⁻¹)) (Vector 3)) =>
      wignerElement L (g * h) p.val = wignerElement L g (momentumAction.smul h p.val) *
        wignerElement L h p.val) := by
  intro u v
  funext p
  simp only [scaleUnit_apply_fun_left, wignerElement_mul]

end Lorentz.ISL2C
