/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.RepresentationTheory.Irreducible
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneEquiv
/-!

# Irreducibility of the spin-one representation

## i. Overview

A massive particle of spin one at rest has a complex polarization vector in `ℂ³`. The lifted
little group of the rest momentum acts on it by the rotation of its Lorentz transformation. This is
`Lorentz.Vector.spinOneRepresentation`. In this module we show that it is irreducible. So no
subspace of polarization vectors, other than zero and all of `ℂ³`, is kept by every rotation.

The proof uses the unitary change to the spherical basis `Lorentz.Vector.spinOneEquiv`. It is an
equivalence with the spin `1` representation on spin states. That representation is irreducible
(`Lorentz.Vector.isIrreducible_spinRepresentation`). Equivalent representations are irreducible
together (`Representation.Equiv.isIrreducible_iff`).

## ii. Key results

- `Lorentz.Vector.isIrreducible_spinOneRepresentation` : the spin-one representation on
  polarization vectors is irreducible.

## iii. Table of contents

- A. Irreducibility

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (irreducibility of the spin representations of the
  massive little group of rotations).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Irreducible representation, section Overview, subsection Reducible and irreducible
  representations, the definition of irreducibility.
  <https://en.wikipedia.org/wiki/Irreducible_representation#Reducible_and_irreducible_representations>.
  [ref: wikipedia_irreducible_representation]

-/

@[expose] public noncomputable section

namespace Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. Irreducibility

-/

/-- For a particle of nonzero mass, the spin-one representation on polarization vectors is
irreducible. -/
lemma isIrreducible_spinOneRepresentation (hm : m ≠ 0) :
    (spinOneRepresentation c hm).IsIrreducible :=
  (spinOneEquiv c hm).isIrreducible_iff.mpr (isIrreducible_spinRepresentation hm)

end Lorentz.Vector
