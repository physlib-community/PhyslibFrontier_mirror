/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.IsOnShell
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Topology
/-!

# Limits of two-particle scattering kinematics

## i. Overview

We use the subspace topology on conserved four-momenta. For complex momenta,
limits preserve the mass-shell constraints and fixed momentum transfer.
Strict sign conditions on the imaginary parts of invariants instead specify open sets.

## ii. Key results

- `TwoToTwoKinematics.continuous_iff_momentum` reduces continuity to individual legs.
- `TwoToTwoKinematics.continuous_mandelstam` gives continuity of all channel invariants.
- `TwoToTwoKinematics.isClosed_isOnShell` gives closedness of the complex shell.

## iii. Table of contents

- A. External momenta
- B. Complex invariants and mass shell

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz ComplexVector HasMinkowskiProduct

/-!

## A. External momenta

-/

section

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V]

instance : TopologicalSpace (TwoToTwoKinematics V) :=
  TopologicalSpace.induced momentum inferInstance

lemma isEmbedding_momentum : Topology.IsEmbedding (momentum (V := V)) :=
  ⟨⟨rfl⟩, fun _ _ => TwoToTwoKinematics.ext⟩

instance [T2Space V] : T2Space (TwoToTwoKinematics V) := isEmbedding_momentum.t2Space

variable {X : Type*} [TopologicalSpace X] {f : X → TwoToTwoKinematics V}

lemma continuous_iff_momentum : Continuous f ↔ ∀ i, Continuous fun x => (f x).momentum i :=
  continuous_induced_rng.trans continuous_pi_iff

lemma continuous_momentum (i : Fin 4) : Continuous fun K : TwoToTwoKinematics V => K.momentum i :=
  continuous_iff_momentum.mp continuous_id i

/-- Relabelling the external particles preserves continuity of the kinematics. -/
lemma continuous_perm_smul (σ : Equiv.Perm (Fin 4)) :
    Continuous fun K : TwoToTwoKinematics V => σ • K :=
  continuous_iff_momentum.mpr fun i => continuous_momentum (σ⁻¹ i)

end

/-!

## B. Complex invariants and mass shell

-/

/-- Each Mandelstam invariant varies continuously with the complex external momenta. -/
lemma continuous_mandelstam (i j : Fin 4) :
    Continuous fun K : TwoToTwoKinematics ComplexVector => K.mandelstam i j := by
  simp only [mandelstam_eq_minkowskiForm, minkowskiForm_complexVector_apply]
  have h := (continuous_momentum (V := ComplexVector) i).add (continuous_momentum j)
  exact continuous_minkowskiProduct h h

/-- The mass square of each particle varies continuously with the complex external momenta. -/
lemma continuous_momentumSquare (i : Fin 4) :
    Continuous fun K : TwoToTwoKinematics ComplexVector => K.momentumSquare i := by
  simp only [momentumSquare_eq_complexVector_minkowskiProduct]
  exact continuous_minkowskiProduct (continuous_momentum i) (continuous_momentum i)

/-- Fixing a Mandelstam invariant defines a closed set of complex kinematics. -/
lemma isClosed_mandelstam_eq (i j : Fin 4) (w : ℂ) :
    IsClosed {K : TwoToTwoKinematics ComplexVector | K.mandelstam i j = w} :=
  isClosed_eq (continuous_mandelstam i j) continuous_const

/-- The complex mass shell is closed under limits of conserved momenta. -/
lemma isClosed_isOnShell (c : SpeedOfLight) (m : Fin 4 → ℝ) :
    IsClosed {K : TwoToTwoKinematics ComplexVector | K.IsOnShell c m} := by
  simp only [isOnShell_iff_complexVector_minkowskiProduct, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq
    (continuous_minkowskiProduct (continuous_momentum i) (continuous_momentum i)) continuous_const

/-- Opposite strict imaginary signs for the s and u invariants define an open region. -/
lemma isOpen_mandelstam_im_pos_and_neg :
    IsOpen {K : TwoToTwoKinematics ComplexVector |
      0 < (K.mandelstam 0 1).im ∧ (K.mandelstam 0 3).im < 0} :=
  (isOpen_lt continuous_const (continuous_mandelstam 0 1).im).inter
    (isOpen_lt (continuous_mandelstam 0 3).im continuous_const)

end TwoToTwoKinematics
