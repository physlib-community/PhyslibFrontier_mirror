/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.StandardModelFermionOrder
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Basic
/-!

# The Pati–Salam extension of the Standard Model gauge algebra

## i. Overview

For one generation of Standard Model fermions with a right-handed neutrino, the Pati–Salam gauge
algebra `su(4) ⊕ su(2) ⊕ su(2)` is a semisimple extension of the Standard Model gauge algebra. It
is one of the three algebras Allanach, Gripaios and Tooby-Smith find for one generation, with
`su(5)` and `so(10)`.

The Standard Model gauge algebra is embedded by `PatiSalam.GaugeAlgebra.inclStandardModel`, where
the hypercharge generator is `Y = T_3R + (B - L) / 2`. The fermions are in the
`(4, 2, 1) ⊕ (4̄, 1, 2)` of the Pati–Salam model, put in the Standard Model numbering by
`PatiSalam.standardModelFermionOrder`. Each Standard Model generator then acts on them by the same
matrix in the two models. This is the condition `β ∘ α = γ` of a semisimple extension. The
extension is anomaly free, so it can be gauged.

## ii. Key results

- `SemisimpleExtension.patiSalam` : the Pati–Salam extension, for one generation.
- `SemisimpleExtension.isAnomalyFree_patiSalam` : the Pati–Salam extension is anomaly free.

## iii. Table of contents

- A. The Pati–Salam extension

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `ps = su(4) ⊕ su(2) ⊕ su(2)` is one of the algebras for one generation of fermions plus a singlet
  neutrino, https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (how the
  Standard Model fermions fit in the representation of the Pati–Salam model),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

/-!

## A. The Pati–Salam extension

-/

/-- The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` as a semisimple extension of the Standard
  Model gauge algebra, for one generation of fermions with a right-handed neutrino. The Standard
  Model is embedded by `PatiSalam.GaugeAlgebra.inclStandardModel`. The Pati–Salam gauge algebra
  acts on the fermions in the `(4, 2, 1) ⊕ (4̄, 1, 2)`, put in the Standard Model numbering. -/
noncomputable def patiSalam :
    SemisimpleExtension (generationsWithRightHandedNeutrinos 1) PatiSalam.GaugeAlgebra where
  embedding := PatiSalam.GaugeAlgebra.inclStandardModel
  embedding_injective := PatiSalam.GaugeAlgebra.injective_inclStandardModel
  fermionRepresentation := PatiSalam.oneGeneration.reindex PatiSalam.standardModelFermionOrder
  fermionRepresentation_injective :=
    injective_toLieHom_reindex _ PatiSalam.injective_toLieHom_oneGeneration
  comp_embedding := congrArg FermionRepresentation.toLieHom
    PatiSalam.reindex_oneGeneration_comp_inclStandardModel

/-- The Standard Model gauge algebra is embedded in the Pati–Salam extension by
  `PatiSalam.GaugeAlgebra.inclStandardModel`. -/
@[simp]
lemma patiSalam_embedding :
    patiSalam.embedding = PatiSalam.GaugeAlgebra.inclStandardModel := rfl

/-- The Pati–Salam extension acts on the fermions as `PatiSalam.oneGeneration` does, in the
  Standard Model numbering. -/
@[simp]
lemma patiSalam_fermionRepresentation : patiSalam.fermionRepresentation =
    PatiSalam.oneGeneration.reindex PatiSalam.standardModelFermionOrder := rfl

/-- The Pati–Salam extension is anomaly free, so it can be gauged. -/
lemma isAnomalyFree_patiSalam : patiSalam.fermionRepresentation.IsAnomalyFree :=
  (isAnomalyFree_reindex_iff _ _).mpr PatiSalam.isAnomalyFree_oneGeneration

end SemisimpleExtension
