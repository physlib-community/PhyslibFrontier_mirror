/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Lie.Killing
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.Prod
/-!

# The direct sum of two semisimple extensions

## i. Overview

Suppose the fermions come in two sets, and the Standard Model gauge algebra `sm` acts on each.
Let `G` be a semisimple extension of `sm` for the first set, and `G'` one for the second set.
Then the direct sum `G ⊕ G'` is a semisimple extension for the two sets together. In it, `G` acts
on the first set only, and `G'` on the second set only. The Standard Model gauge algebra is
embedded diagonally: a generator is sent to its image in `G` together with its image in `G'`.

Allanach, Gripaios and Tooby-Smith give `so(10) ⊕ su(5)` for two generations as an example, with
each summand acting on a single generation. Many of the algebras in their tables for three
generations are of this kind.

The direct sum is anomaly free exactly when both extensions are, since no triangle diagram mixes
the two sets of fermions.

In Lean the direct sum of Lie algebras `G ⊕ G'` is the product `G × G'`. Here `G` and `G'` are
taken to be finite-dimensional, as every semisimple extension is
(`SemisimpleExtension.finiteDimensional`). By Cartan's criterion the Killing form of each is then
non-degenerate. So is that of `G × G'`, which is therefore semisimple.

## ii. Key results

- `SemisimpleExtension.prod` : the direct sum of two semisimple extensions.
- `SemisimpleExtension.isAnomalyFree_prod_iff` : the direct sum is anomaly free exactly when the
  two extensions are.

## iii. Table of contents

- A. The direct sum of two extensions
- B. Anomaly freedom

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section I, where `so(10) ⊕ su(5)` acts on two generations with each summand acting on one,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* Wikipedia contributors, Cartan's criterion, section Cartan's criterion for semisimplicity (in
  characteristic zero, a finite-dimensional Lie algebra is semisimple exactly when its Killing
  form is non-degenerate).
  <https://en.wikipedia.org/wiki/Cartan%27s_criterion#Cartan%27s_criterion_for_semisimplicity>.
  [ref: wikipedia_cartans_criterion]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

variable {n m : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {γ' : FermionRepresentation GaugeAlgebra m} {G G' : Type*}
  [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G] [FiniteDimensional ℝ G]
  [LieRing G'] [LieAlgebra ℝ G'] [LieAlgebra.IsSemisimple ℝ G'] [FiniteDimensional ℝ G']

/-!

## A. The direct sum of two extensions

-/

/-- The direct sum `G × G'` of two semisimple extensions of the Standard Model gauge algebra, `G`
  for a first set of fermions and `G'` for a second set, as a semisimple extension for the two
  sets together. The Standard Model gauge algebra is embedded diagonally. The algebra `G` acts on
  the first set of fermions only, and `G'` on the second set only. -/
noncomputable def prod (E : SemisimpleExtension γ G) (E' : SemisimpleExtension γ' G') :
    SemisimpleExtension (γ.directSum γ') (G × G') where
  embedding := E.embedding.prod E'.embedding
  embedding_injective := fun _ _ h => E.embedding_injective (congrArg Prod.fst h)
  fermionRepresentation := E.fermionRepresentation.prod E'.fermionRepresentation
  fermionRepresentation_injective :=
    injective_toLieHom_prod E.fermionRepresentation_injective E'.fermionRepresentation_injective
  comp_embedding := by
    refine congrArg FermionRepresentation.toLieHom (FermionRepresentation.ext fun a => ?_ :
      (E.fermionRepresentation.prod E'.fermionRepresentation).comp
        (E.embedding.prod E'.embedding) = γ.directSum γ')
    rw [prod_comp_prod, representationMatrix_directSum, representationMatrix_directSum,
      representationMatrix_comp, representationMatrix_comp, representationMatrix_embedding,
      representationMatrix_embedding]

/-- In the direct sum of two extensions, a Standard Model generator is sent to its image in the
  first extension together with its image in the second. -/
@[simp]
lemma prod_embedding (E : SemisimpleExtension γ G) (E' : SemisimpleExtension γ' G') :
    (E.prod E').embedding = E.embedding.prod E'.embedding := rfl

/-- In the direct sum of two extensions, each extension acts on its own set of fermions only. -/
@[simp]
lemma prod_fermionRepresentation (E : SemisimpleExtension γ G)
    (E' : SemisimpleExtension γ' G') : (E.prod E').fermionRepresentation =
      E.fermionRepresentation.prod E'.fermionRepresentation := rfl

/-!

## B. Anomaly freedom

-/

/-- The direct sum of two semisimple extensions is anomaly free exactly when both extensions
  are. -/
lemma isAnomalyFree_prod_iff (E : SemisimpleExtension γ G) (E' : SemisimpleExtension γ' G') :
    (E.prod E').fermionRepresentation.IsAnomalyFree ↔
      E.fermionRepresentation.IsAnomalyFree ∧ E'.fermionRepresentation.IsAnomalyFree := by
  rw [prod_fermionRepresentation, FermionRepresentation.isAnomalyFree_prod_iff]

end SemisimpleExtension
