/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroupTopology
/-!

# Lorentz transformations of complex scattering momenta

## i. Overview

Complex Lorentz transformations keep the four momenta on shell and preserve all three
Mandelstam invariants.

## ii. Key results

- `TwoToTwoKinematics.mandelstam_complexLorentzGroup_smul` gives Lorentz invariance.
- `TwoToTwoKinematics.totalMomentum_complexLorentzGroup_smul` gives Lorentz covariance of the
  total momentum of a pair.
- `TwoToTwoKinematics.isOnShell_complexLorentzGroup_smul_iff` gives mass-shell invariance.

## iii. Table of contents

- A. Complex Lorentz transformations

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector HasMinkowskiProduct

noncomputable section

/-!

## A. Complex Lorentz transformations

-/

/-- The same complex Lorentz transformation acts on each external momentum. -/
instance : MulAction complexLorentzGroup (TwoToTwoKinematics ComplexVector) where
  smul L Z := Z.map L.val
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable (L : complexLorentzGroup) (Z : TwoToTwoKinematics ComplexVector)
variable {c : SpeedOfLight} {m : Fin 4 → ℝ}

@[simp]
lemma momentum_complexLorentzGroup_smul (i : Fin 4) :
    (L • Z).momentum i = L.val (Z.momentum i) := rfl

instance : ContinuousSMul complexLorentzGroup (TwoToTwoKinematics ComplexVector) where
  continuous_smul := by
    refine continuous_iff_momentum.mpr fun i => ?_
    simp only [momentum_complexLorentzGroup_smul]
    exact continuous_complexLorentzGroup_apply continuous_fst
      ((continuous_momentum i).comp continuous_snd)

/-- The choice of particle labels is independent of the Lorentz transformation. -/
instance : SMulCommClass complexLorentzGroup (Equiv.Perm (Fin 4))
    (TwoToTwoKinematics ComplexVector) where
  smul_comm L σ Z := Z.map_perm_smul L.val σ

/-- Complex Lorentz transformations preserve the Mandelstam invariant in every channel. -/
@[simp]
lemma mandelstam_complexLorentzGroup_smul (i j : Fin 4) :
    (L • Z).mandelstam i j = Z.mandelstam i j := by
  simp only [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply,
    momentum_complexLorentzGroup_smul, ← map_add, minkowskiProduct_complexLorentzGroup_apply]

/-- A complex Lorentz transformation of the momenta transforms the total momentum of particles
`0` and `1`. -/
@[simp]
lemma totalMomentum_complexLorentzGroup_smul :
    (L • Z).totalMomentum = L.val Z.totalMomentum := by
  simp only [totalMomentum_eq_momentum_zero_add_momentum_one, momentum_complexLorentzGroup_smul,
    map_add]

/-- Complex Lorentz transformations preserve the mass square of each particle. -/
@[simp]
lemma momentumSquare_complexLorentzGroup_smul (i : Fin 4) :
    (L • Z).momentumSquare i = (Z.momentumSquare i : ℂ) := by
  simp only [momentumSquare_eq_complexVector_minkowskiProduct, momentum_complexLorentzGroup_smul,
    minkowskiProduct_complexLorentzGroup_apply]

/-- The complex mass shell is invariant under complex Lorentz transformations. -/
@[simp]
lemma isOnShell_complexLorentzGroup_smul_iff : (L • Z).IsOnShell c m ↔ Z.IsOnShell c m := by
  simp only [isOnShell_iff_complexVector_minkowskiProduct, momentum_complexLorentzGroup_smul,
    minkowskiProduct_complexLorentzGroup_apply]

/-- A Mandelstam invariant is constant on a complex Lorentz orbit. -/
lemma mandelstam_eq_of_mem_complexLorentzGroup_orbit {W : TwoToTwoKinematics ComplexVector}
    (hW : W ∈ MulAction.orbit complexLorentzGroup Z) (i j : Fin 4) :
    W.mandelstam i j = Z.mandelstam i j := by
  obtain ⟨L, rfl⟩ := hW
  exact mandelstam_complexLorentzGroup_smul L Z i j

/-- Every point of the complex Lorentz orbit of on-shell kinematics stays on shell. -/
lemma IsOnShell.of_mem_complexLorentzGroup_orbit {Z W : TwoToTwoKinematics ComplexVector}
    (hZ : Z.IsOnShell c m)
    (hW : W ∈ MulAction.orbit complexLorentzGroup Z) : W.IsOnShell c m := by
  obtain ⟨L, rfl⟩ := hW
  exact (isOnShell_complexLorentzGroup_smul_iff L Z).mpr hZ

end

end TwoToTwoKinematics
