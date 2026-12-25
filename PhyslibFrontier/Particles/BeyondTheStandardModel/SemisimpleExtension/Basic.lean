/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Center
public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Semisimple extensions of the Standard Model gauge algebra

## i. Overview

Grand unified theories, such as those based on `su(5)`, `so(10)` or the Pati–Salam algebra
`su(4) ⊕ su(2) ⊕ su(2)`, replace the Standard Model gauge algebra `sm = su(3) ⊕ su(2) ⊕ u(1)` by a
larger semisimple gauge algebra `G` acting on the same fermions. Allanach, Gripaios and
Tooby-Smith describe such a theory by a commuting triangle of embeddings of Lie algebras:

- `α : sm → G`, the embedding of the Standard Model gauge algebra in `G`;
- `β : G → su(n)`, the action of `G` on the `n` left-handed Weyl fermions;
- `γ : sm → su(n)`, the given action of the Standard Model on the fermions, with `β ∘ α = γ`.

The paper takes three generations of Standard Model fermions plus three right-handed neutrinos,
so `n = 48`. Here the action `γ` is a parameter, so any choice of fermions can be used.

Since `sm` is not semisimple, `G` is larger than `sm`. If `G` is gauged, `β` must be anomaly free.
Then, for `n ≥ 3`, `G` is smaller than `su(n)`, and the Standard Model fermions are anomaly free.

## ii. Key results

- `SemisimpleExtension` : a semisimple gauge algebra containing the Standard Model gauge algebra
  and acting faithfully on its fermions.
- `SemisimpleExtension.finiteDimensional` : the gauge algebra of an extension is
  finite-dimensional.
- `SemisimpleExtension.embedding_not_surjective` : the extension is never the Standard Model
  gauge algebra itself.
- `SemisimpleExtension.fermionRepresentation_not_surjective` : an anomaly-free extension is never
  all of `su(n)`, for `n ≥ 3`.
- `SemisimpleExtension.isAnomalyFree_of_fermionRepresentation_isAnomalyFree` : an anomaly-free
  extension needs anomaly-free Standard Model fermions.

## iii. Table of contents

- A. Semisimple extensions
- B. Extensions are larger than the Standard Model gauge algebra
- C. Anomaly-free extensions

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, Eq. (1), where an extension is given by the embeddings `α`, `β` and `γ`,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel

/-!

## A. Semisimple extensions

-/

/-- A semisimple extension of the Standard Model gauge algebra `sm = su(3) ⊕ su(2) ⊕ u(1)`, for
  a given action `γ` of `sm` on `n` left-handed Weyl fermions. It is a semisimple gauge algebra `G`
  with an embedding `α` of `sm` and a faithful action `β` on the same fermions, which restricts to
  the Standard Model action: `β ∘ α = γ`. -/
structure SemisimpleExtension {n : ℕ} (γ : FermionRepresentation GaugeAlgebra n) (G : Type*)
    [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G] where
  /-- The embedding `α` of the Standard Model gauge algebra in the extension. -/
  embedding : GaugeAlgebra →ₗ⁅ℝ⁆ G
  embedding_injective : Function.Injective embedding
  /-- The action `β` of the extension on the fermions. -/
  fermionRepresentation : FermionRepresentation G n
  fermionRepresentation_injective : Function.Injective fermionRepresentation.toLieHom
  /-- The extension acts on the fermions as the Standard Model does: `β ∘ α = γ`. -/
  comp_embedding : fermionRepresentation.toLieHom.comp embedding = γ.toLieHom

namespace SemisimpleExtension

variable {n : ℕ} {γ : FermionRepresentation GaugeAlgebra n} {G : Type*} [LieRing G]
  [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G]

/-- A Standard Model generator acts on the fermions by the same matrix, whether it is seen in the
  Standard Model or in the extension. -/
@[simp]
lemma representationMatrix_embedding (E : SemisimpleExtension γ G) (a : GaugeAlgebra) :
    E.fermionRepresentation.representationMatrix (E.embedding a) = γ.representationMatrix a := by
  rw [FermionRepresentation.representationMatrix, FermionRepresentation.representationMatrix,
    ← E.comp_embedding, LieHom.comp_apply]

/-- A Standard Model action that extends to a semisimple extension is faithful: different
  Standard Model generators act differently on the fermions. -/
lemma injective_toLieHom_of_comp_embedding (E : SemisimpleExtension γ G) :
    Function.Injective γ.toLieHom := by
  rw [← E.comp_embedding, LieHom.coe_comp]
  exact E.fermionRepresentation_injective.comp E.embedding_injective

/-- The gauge algebra of a semisimple extension is finite-dimensional, since it acts faithfully on
  the finitely many fermions and so embeds in `su(n)`. -/
lemma finiteDimensional (E : SemisimpleExtension γ G) : FiniteDimensional ℝ G :=
  Module.Finite.of_injective (E.fermionRepresentation.toLieHom : G →ₗ[ℝ] SULieAlgebra n ℂ)
    E.fermionRepresentation_injective

/-- The gauge algebra of a semisimple extension has a non-zero generator, the image of the
  hypercharge generator of the Standard Model. -/
lemma nontrivial (E : SemisimpleExtension γ G) : Nontrivial G :=
  ⟨⟨E.embedding (GaugeAlgebra.stdBasis (Sum.inr (Sum.inr 0))), 0, fun h =>
    GaugeAlgebra.stdBasis.ne_zero _ (E.embedding_injective (h.trans (map_zero _).symm))⟩⟩

/-!

## B. Extensions are larger than the Standard Model gauge algebra

If the embedding `α` were onto, the image of the hypercharge generator would commute with all of
`G`. But in a semisimple gauge algebra only zero does.

-/

/-- The embedding of the Standard Model gauge algebra in a semisimple extension is never onto,
  since `sm` is not semisimple. -/
lemma embedding_not_surjective (E : SemisimpleExtension γ G) :
    ¬ Function.Surjective E.embedding := by
  intro hα
  set Y := GaugeAlgebra.stdBasis (Sum.inr (Sum.inr 0))
  have hY := GaugeAlgebra.stdBasis_inr_inr_mem_center 0
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hY
  have hcenter : E.embedding Y ∈ LieAlgebra.center ℝ G := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x
    obtain ⟨a, rfl⟩ := hα x
    rw [← LieHom.map_lie, hY a, map_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, ← map_zero E.embedding] at hcenter
  exact GaugeAlgebra.stdBasis.ne_zero _ (E.embedding_injective hcenter)

/-!

## C. Anomaly-free extensions

The cubic anomaly of Standard Model gauge bosons is the same in the extension. An extension that
is all of `su(n)` has the cubic anomaly of `su(n)` acting in its defining way, non-zero for `n ≥ 3`.

-/

/-- The cubic anomaly of three Standard Model gauge bosons is the same in the extension. -/
@[simp]
lemma cubicAnomaly_embedding (E : SemisimpleExtension γ G) (a b c : GaugeAlgebra) :
    E.fermionRepresentation.cubicAnomaly (E.embedding a) (E.embedding b) (E.embedding c) =
      γ.cubicAnomaly a b c :=
  E.fermionRepresentation.cubicAnomaly_eq_of_representationMatrix_eq γ
    (E.representationMatrix_embedding a) (E.representationMatrix_embedding b)
    (E.representationMatrix_embedding c)

/-- If a semisimple extension is anomaly free, then so are the Standard Model fermions. -/
lemma isAnomalyFree_of_fermionRepresentation_isAnomalyFree (E : SemisimpleExtension γ G)
    (h : E.fermionRepresentation.IsAnomalyFree) : γ.IsAnomalyFree := fun a b c => by
  rw [← cubicAnomaly_embedding E, h]

/-- An anomaly-free semisimple extension, acting on `n ≥ 3` fermions, is never all of `su(n)`. -/
lemma fermionRepresentation_not_surjective (E : SemisimpleExtension γ G) (hn : 3 ≤ n)
    (h : E.fermionRepresentation.IsAnomalyFree) :
    ¬ Function.Surjective E.fermionRepresentation.toLieHom := by
  intro hβ
  refine FermionRepresentation.not_isAnomalyFree_defining hn fun X Y Z => ?_
  obtain ⟨a, rfl⟩ := hβ X
  obtain ⟨b, rfl⟩ := hβ Y
  obtain ⟨c, rfl⟩ := hβ Z
  exact h a b c

end SemisimpleExtension
