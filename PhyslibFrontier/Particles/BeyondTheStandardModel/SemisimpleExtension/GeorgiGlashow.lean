/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.InclStandardModelIsCoatom
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.OneGenerationInStandardModelBasis
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMinimal
/-!

# The Georgi–Glashow extension of the Standard Model gauge algebra

## i. Overview

For one generation of Standard Model fermions with a right-handed neutrino, the Georgi–Glashow gauge
algebra `su(5)` is a semisimple extension of the Standard Model gauge algebra. It is one of the
three algebras Allanach, Gripaios and Tooby-Smith find for one generation, with the Pati–Salam
algebra `su(4) ⊕ su(2) ⊕ su(2)` and `so(10)`.

The Standard Model gauge algebra is embedded by `GeorgiGlashow.GaugeAlgebra.inclStandardModel`. The
`16` fermions are in the `5̄ ⊕ 10 ⊕ 1`, written in the Standard Model basis by
`GeorgiGlashow.oneGenerationInStandardModelBasis`.

The extension is anomaly free, so it can be gauged. It is also minimal. The Standard Model gauge
algebra is a maximal subalgebra of `su(5)`, so no smaller semisimple gauge algebra unifies the
Standard Model inside it.

## ii. Key results

- `SemisimpleExtension.georgiGlashow` : the Georgi–Glashow extension, for one generation.
- `SemisimpleExtension.isAnomalyFree_georgiGlashow` : the Georgi–Glashow extension is anomaly free.
- `SemisimpleExtension.isMinimal_georgiGlashow` : the Georgi–Glashow extension is minimal.

## iii. Table of contents

- A. The Georgi–Glashow extension
- B. Minimality

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(5)` is one of the algebras for one generation of fermions plus a singlet neutrino,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (how the Standard
  Model fermions fit in the representation of the `SU(5)` model),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Georgi–Glashow extension

-/

/-- The Georgi–Glashow gauge algebra `su(5)` as a semisimple extension of the Standard Model gauge
  algebra, for one generation of fermions with a right-handed neutrino. The Standard Model is
  embedded by `GeorgiGlashow.GaugeAlgebra.inclStandardModel`. The algebra `su(5)` acts on the
  fermions in the `5̄ ⊕ 10 ⊕ 1`, written in the Standard Model basis. -/
noncomputable def georgiGlashow :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 1) GeorgiGlashow.GaugeAlgebra where
  embedding := GeorgiGlashow.GaugeAlgebra.inclStandardModel
  embedding_injective := GeorgiGlashow.GaugeAlgebra.injective_inclStandardModel
  fermionRepresentation := GeorgiGlashow.oneGenerationInStandardModelBasis
  fermionRepresentation_injective :=
    GeorgiGlashow.injective_toLieHom_oneGenerationInStandardModelBasis
  comp_embedding := congrArg FermionRepresentation.toLieHom
    GeorgiGlashow.oneGenerationInStandardModelBasis_comp_inclStandardModel

/-- The Standard Model gauge algebra is embedded in the Georgi–Glashow extension by
  `GeorgiGlashow.GaugeAlgebra.inclStandardModel`. -/
@[simp]
lemma georgiGlashow_embedding :
    georgiGlashow.embedding = GeorgiGlashow.GaugeAlgebra.inclStandardModel := rfl

/-- The Georgi–Glashow extension acts on the fermions as
  `GeorgiGlashow.oneGenerationInStandardModelBasis` does. -/
@[simp]
lemma georgiGlashow_fermionRepresentation : georgiGlashow.fermionRepresentation =
    GeorgiGlashow.oneGenerationInStandardModelBasis := rfl

/-- The Georgi–Glashow extension is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_georgiGlashow : georgiGlashow.fermionRepresentation.IsAnomalyFree :=
  GeorgiGlashow.isAnomalyFree_oneGenerationInStandardModelBasis

/-!

## B. Minimality

-/

/-- The Georgi–Glashow extension is minimal. Every semisimple extension of the Standard Model gauge
  algebra contained in it is all of `su(5)`. -/
lemma isMinimal_georgiGlashow : georgiGlashow.IsMinimal :=
  isMinimal_of_isCoatom_range_embedding isAnomalyFree_georgiGlashow
    GeorgiGlashow.GaugeAlgebra.isCoatom_range_inclStandardModel

end SemisimpleExtension
