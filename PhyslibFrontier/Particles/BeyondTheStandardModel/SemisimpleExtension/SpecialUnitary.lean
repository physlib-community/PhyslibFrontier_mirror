/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.IsMaximal
/-!

# The semisimple extension `su(n)` of the Standard Model gauge algebra

## i. Overview

The kinetic terms of `n` left-handed Weyl fermions are preserved by the unitary transformations
of the fermions. The traceless generators of these transformations form `su(n)`, acting in its
defining way. This is the largest semisimple symmetry algebra of the kinetic terms.

So whenever the Standard Model gauge algebra acts faithfully on the fermions, `su(n)` is itself a
semisimple extension of it, in the sense of Allanach, Gripaios and Tooby-Smith. For three
generations of Standard Model fermions plus three right-handed neutrinos this is `su(48)`.

Every semisimple extension is contained in this one, through its own action on the fermions.
So every morphism out of `su(n)` is an equivalence, and no extension is strictly larger.

For `n ≥ 3` this extension has a cubic anomaly, so it cannot be gauged. This is why the paper
looks for the maximal extensions among the anomaly-free ones only. Without that condition,
`su(48)` would be maximal and would contain every other extension. With it, `su(n)` is not
maximal.

## ii. Key results

- `SemisimpleExtension.specialUnitary` : `su(n)` as a semisimple extension of the Standard Model
  gauge algebra.
- `SemisimpleExtension.Hom.toSpecialUnitary` : every semisimple extension is contained in `su(n)`.
- `SemisimpleExtension.Hom.isEquivalence_of_specialUnitary` : every morphism out of `su(n)` is an
  equivalence.
- `SemisimpleExtension.not_isAnomalyFree_specialUnitary` : for `n ≥ 3`, the extension `su(n)` is
  anomalous.
- `SemisimpleExtension.not_isMaximal_specialUnitary` : for `n ≥ 3`, the extension `su(n)` is not
  maximal among the anomaly-free extensions.

## iii. Table of contents

- A. The extension `su(n)`
- B. Every extension is contained in `su(n)`
- C. The extension `su(n)` is anomalous

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  every extension is contained in `su(48)`, https://arxiv.org/pdf/2104.14555v3#page=1
  [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(48)` is noted not to be anomaly free, so that maximal extensions are well defined,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel

namespace SemisimpleExtension

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n}
  {G : Type*} [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]

/-!

## A. The extension `su(n)`

-/

/-- The algebra `su(n)` of all traceless hermitian transformations of the `n` fermions, as a
  semisimple extension of the Standard Model gauge algebra. The Standard Model is embedded in it
  by its own action `γ` on the fermions. This action must be faithful. The algebra `su(n)` acts on
  the fermions in its defining way. -/
noncomputable def specialUnitary (γ : FermionRepresentation GaugeAlgebra n)
    (hγ : Function.Injective γ.toLieHom) : SemisimpleExtension γ (SULieAlgebra n ℂ) where
  embedding := γ.toLieHom
  embedding_injective := hγ
  fermionRepresentation := FermionRepresentation.defining n
  fermionRepresentation_injective := Function.injective_id
  comp_embedding := LieHom.id_comp _

/-- The Standard Model gauge algebra is embedded in the extension `su(n)` by its action on the
  fermions. -/
@[simp]
lemma specialUnitary_embedding (hγ : Function.Injective γ.toLieHom) :
    (specialUnitary γ hγ).embedding = γ.toLieHom := rfl

/-- The extension `su(n)` acts on the fermions in its defining way. -/
@[simp]
lemma specialUnitary_fermionRepresentation (hγ : Function.Injective γ.toLieHom) :
    (specialUnitary γ hγ).fermionRepresentation = FermionRepresentation.defining n := rfl

/-!

## B. Every extension is contained in `su(n)`

-/

/-- The morphism from any semisimple extension to the extension `su(n)`. Its embedding
  `toLieHom` is the action of the extension on the fermions. Its unitary matrix `unitary` is the
  identity, so no change of fermion basis is needed. -/
noncomputable def Hom.toSpecialUnitary (E : SemisimpleExtension γ G) :
    Hom E (specialUnitary γ E.injective_toLieHom_of_comp_embedding) where
  toLieHom := E.fermionRepresentation.toLieHom
  injective := E.fermionRepresentation_injective
  comp_embedding := E.comp_embedding
  unitary := 1
  fermionRepresentation_apply x := by
    rw [map_one]
    rfl

/-- The embedding of an extension in `su(n)` is its action on the fermions. -/
@[simp]
lemma Hom.toSpecialUnitary_toLieHom (E : SemisimpleExtension γ G) :
    (Hom.toSpecialUnitary E).toLieHom = E.fermionRepresentation.toLieHom := rfl

/-- The embedding of an extension in `su(n)` needs no change of fermion basis. -/
@[simp]
lemma Hom.toSpecialUnitary_unitary (E : SemisimpleExtension γ G) :
    (Hom.toSpecialUnitary E).unitary = 1 := rfl

/-- Every morphism out of the extension `su(n)` is an equivalence, so no semisimple extension is
  strictly larger than `su(n)`. -/
lemma Hom.isEquivalence_of_specialUnitary {hγ : Function.Injective γ.toLieHom}
    {E : SemisimpleExtension γ G} (f : Hom (specialUnitary γ hγ) E) : f.IsEquivalence :=
  Hom.isEquivalence_of_hom f (Hom.toSpecialUnitary E)

/-!

## C. The extension `su(n)` is anomalous

-/

/-- With `n ≥ 3` fermions, the extension `su(n)` is anomalous, so it cannot be gauged. -/
lemma not_isAnomalyFree_specialUnitary (hγ : Function.Injective γ.toLieHom) (hn : 3 ≤ n) :
    ¬ (specialUnitary γ hγ).fermionRepresentation.IsAnomalyFree :=
  FermionRepresentation.not_isAnomalyFree_defining hn

/-- With `n ≥ 3` fermions, the extension `su(n)` is not maximal among the anomaly-free
  extensions, since it is anomalous. -/
lemma not_isMaximal_specialUnitary (hγ : Function.Injective γ.toLieHom) (hn : 3 ≤ n) :
    ¬ (specialUnitary γ hγ).IsMaximal := fun h =>
  not_isAnomalyFree_specialUnitary hγ hn h.isAnomalyFree

end SemisimpleExtension
