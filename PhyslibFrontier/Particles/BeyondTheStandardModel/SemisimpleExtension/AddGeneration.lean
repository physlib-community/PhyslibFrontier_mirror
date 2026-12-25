/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Prod
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.GenerationsWithRightHandedNeutrinos
/-!

# Adding a generation with its own gauge algebra

## i. Overview

A unified gauge algebra need not act on all generations of fermions. Let `G` be a semisimple
extension of the Standard Model gauge algebra for `N` generations, each with a right-handed
neutrino. Let `G'` be one for a single generation. Then `G ⊕ G'` is a semisimple extension for
`N + 1` generations. In it `G` acts on the first `N` generations only, and `G'` on the last
generation only.

Allanach, Gripaios and Tooby-Smith give `so(10) ⊕ su(5)` for two generations as an example, with
each summand acting non-trivially on a single generation. The last row of their Table II is of
this kind. It is made of three Pati–Salam algebras, one for each generation, and corresponds to
`SemisimpleExtension.threePatiSalam` in Lean.

## ii. Key results

- `SemisimpleExtension.addGeneration` : the extension `G ⊕ G'` of `N + 1` generations.
- `SemisimpleExtension.isAnomalyFree_addGeneration_iff` : it is anomaly free exactly when the
  two extensions it is built from are.

## iii. Table of contents

- A. Adding a generation

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section I, where `so(10) ⊕ su(5)` acts on two generations with each summand acting on one,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

variable {N : ℕ} {G G' : Type*}
  [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G] [FiniteDimensional ℝ G]
  [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G'] [FiniteDimensional ℝ G']

/-!

## A. Adding a generation

-/

/-- The direct sum `G × G'` of a semisimple extension `G` for `N` generations of fermions and a
  semisimple extension `G'` for one generation, as a semisimple extension for `N + 1` generations.
  Each generation has a right-handed neutrino. The algebra `G` acts on the first `N` generations
  only, and `G'` on the last generation only. -/
noncomputable def addGeneration
    (E : SemisimpleExtension (generationsWithRightHandedNeutrinos N) G)
    (E' : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G') :
    SemisimpleExtension (generationsWithRightHandedNeutrinos (N + 1)) (G × G') where
  embedding := (E.prod E').embedding
  embedding_injective := (E.prod E').embedding_injective
  fermionRepresentation := (E.prod E').fermionRepresentation
  fermionRepresentation_injective := (E.prod E').fermionRepresentation_injective
  comp_embedding := (E.prod E').comp_embedding.trans (congrArg FermionRepresentation.toLieHom
    (generationsWithRightHandedNeutrinos_succ_eq_directSum_one N).symm)

/-- With a generation added, a Standard Model generator is sent to its image in the extension of
  the first `N` generations together with its image in that of the last generation. -/
@[simp]
lemma addGeneration_embedding
    (E : SemisimpleExtension (generationsWithRightHandedNeutrinos N) G)
    (E' : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G') :
    (E.addGeneration E').embedding = E.embedding.prod E'.embedding := rfl

/-- With a generation added, each extension acts on its own generations only. -/
@[simp]
lemma addGeneration_fermionRepresentation
    (E : SemisimpleExtension (generationsWithRightHandedNeutrinos N) G)
    (E' : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G') :
    (E.addGeneration E').fermionRepresentation =
      E.fermionRepresentation.prod E'.fermionRepresentation := rfl

/-- The extension of `N + 1` generations is anomaly free exactly when the extension of the first
  `N` generations and that of the last generation are. -/
lemma isAnomalyFree_addGeneration_iff
    (E : SemisimpleExtension (generationsWithRightHandedNeutrinos N) G)
    (E' : SemisimpleExtension (generationsWithRightHandedNeutrinos 1) G') :
    (E.addGeneration E').fermionRepresentation.IsAnomalyFree ↔
      E.fermionRepresentation.IsAnomalyFree ∧ E'.fermionRepresentation.IsAnomalyFree := by
  rw [addGeneration_fermionRepresentation, FermionRepresentation.isAnomalyFree_prod_iff]

end SemisimpleExtension
