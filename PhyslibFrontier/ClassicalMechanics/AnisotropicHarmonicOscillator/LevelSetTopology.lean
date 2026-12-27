/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.AnisotropicHarmonicOscillator.LevelSetHomeomorph
/-!

# Topology of the level sets of the anisotropic harmonic oscillator

## i. Overview

In the Arnold–Liouville theorem, a compact connected level set of a Liouville integrable system is
a torus. For the anisotropic harmonic oscillator, every level set of the axis energies is compact.
When every prescribed axis energy `c i` is positive, the level set is homeomorphic to a product of
circles, a torus. Otherwise the level set is empty.

Since it is compact, every level set is closed in phase space. When every prescribed axis energy
`c i` is positive, the level set is path connected and hence connected.

## ii. Key results

- `ClassicalMechanics.AnisotropicHarmonicOscillator.isCompact_liouvilleIntegrable_levelSet` :
  every level set of the anisotropic harmonic oscillator is compact.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.isClosed_liouvilleIntegrable_levelSet` :
  every level set of the anisotropic harmonic oscillator is closed in phase space.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.isPathConnected_liouvilleIntegrable_levelSet` :
  a level set with positive prescribed axis energies is path connected.
- `ClassicalMechanics.AnisotropicHarmonicOscillator.isConnected_liouvilleIntegrable_levelSet` :
  a level set with positive prescribed axis energies is connected.

## iii. Table of contents

- A. Compactness and closedness
- B. Path connectedness and connectedness

## iv. References

* A. Torrielli, Lectures on Classical Integrability, Section 2.2 (compactness and connectedness of
  the invariant tori in the Arnold–Liouville theorem).
  <https://ar5iv.labs.arxiv.org/html/1606.02946#S2.SS2>. [ref: torrielli2016integrability]
* V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Section 49 (compact
  connected level sets of an integrable system are invariant tori). [ref: arnold_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.AnisotropicHarmonicOscillator

variable {ι : Type} [Fintype ι] (S : AnisotropicHarmonicOscillator ι)

/-!

## A. Compactness and closedness

-/

/-- Every level set of the axis energies of an anisotropic harmonic oscillator is compact for any
prescribed axis energies `c`. -/
lemma isCompact_liouvilleIntegrable_levelSet (c : ι → ℝ) :
    IsCompact (S.liouvilleIntegrable.levelSet c) := by
  by_cases hc : ∀ i, 0 < c i
  · exact isCompact_iff_compactSpace.mpr (S.levelSetHomeomorph hc).symm.compactSpace
  · have hempty : S.liouvilleIntegrable.levelSet c = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (by rwa [S.liouvilleIntegrable_levelSet_nonempty_iff])
    rw [hempty]
    exact isCompact_empty

/-- Every level set of the axis energies of an anisotropic harmonic oscillator is closed in phase
space for any prescribed axis energies `c`. -/
lemma isClosed_liouvilleIntegrable_levelSet (c : ι → ℝ) :
    IsClosed (S.liouvilleIntegrable.levelSet c) :=
  (S.isCompact_liouvilleIntegrable_levelSet c).isClosed

/-!

## B. Path connectedness and connectedness

-/

/-- A level set of an anisotropic harmonic oscillator is path connected when every prescribed axis
energy `c i` is positive. -/
lemma isPathConnected_liouvilleIntegrable_levelSet {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    IsPathConnected (S.liouvilleIntegrable.levelSet c) :=
  isPathConnected_iff_pathConnectedSpace.mpr <|
    (S.levelSetHomeomorph hc).symm.surjective.pathConnectedSpace
      (S.levelSetHomeomorph hc).symm.continuous

/-- A level set of an anisotropic harmonic oscillator is connected when every prescribed axis
energy `c i` is positive. -/
lemma isConnected_liouvilleIntegrable_levelSet {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    IsConnected (S.liouvilleIntegrable.levelSet c) :=
  (S.isPathConnected_liouvilleIntegrable_levelSet hc).isConnected

end ClassicalMechanics.AnisotropicHarmonicOscillator
