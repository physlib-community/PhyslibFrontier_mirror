/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.PolarizationEquiv
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneRep.Irreducible
/-!

# Irreducibility of the polarizations of a massive vector particle at rest

## i. Overview

A massive vector field, the Proca field, describes particles of spin one. The lifted little group
of a four-momentum acts on the complex polarizations of its plane waves by
`Lorentz.Vector.PolarizationSpace.complexLittleGroupRep`.

For a particle of nonzero mass at rest, these polarizations carry the spin-one representation
(`Lorentz.Vector.polarizationEquiv`). The spin-one representation is irreducible
(`Lorentz.Vector.isIrreducible_spinOneRepresentation`). So the polarizations at rest form an
irreducible representation too. The only subspaces of them kept by the whole lifted little group
are the zero space and the whole space.

## ii. Key results

- `Lorentz.Vector.isIrreducible_complexLittleGroupRep_restMomentum` : the complex polarizations of
  a massive vector field at rest form an irreducible representation.

## iii. Table of contents

- A. Irreducibility

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 5.2, for the transversality condition of massive fields.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S5.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open PolarizationSpace

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. Irreducibility

-/

/-- For a particle of nonzero mass at rest, the lifted little group acts irreducibly on the complex
polarizations of a massive vector field. -/
lemma isIrreducible_complexLittleGroupRep_restMomentum (hm : m ≠ 0) :
    (complexLittleGroupRep (restMomentum c m : Vector 3)).IsIrreducible :=
  (polarizationEquiv c hm).isIrreducible_iff.mpr (isIrreducible_spinOneRepresentation hm)

end Vector

end Lorentz
