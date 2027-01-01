/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.SemisimpleExtension.Prod
public import PhyslibFrontier.QFT.FermionRepresentation.AddOfCommute
public import PhyslibFrontier.QFT.FermionRepresentation.Extend
/-!

# Adding a gauge algebra that acts on singlet fermions

## i. Overview

Let `E` be a semisimple extension of the Standard Model gauge algebra, with gauge algebra `G`, and
suppose `G` does not act on some of the `n` fermions, so that they are gauge singlets. Another
semisimple gauge algebra `K` can act on them. Its action commutes with that of `G`, since the two
act on different fermions. The direct sum `G ⊕ K` is then again a semisimple extension of the
Standard Model gauge algebra, with the Standard Model embedded in `G` only. It is anomaly free when
`E` and the action of `K` are.

An example is an `su(2)` that rotates two right-handed neutrinos into each other, in a doublet,
added to the Georgi–Glashow algebra `su(5)`. Allanach, Gripaios and Tooby-Smith point out that
`su(2)` has no anomalous representations, so such an `su(2)` never spoils anomaly cancellation.

## ii. Key results

- `SemisimpleExtension.addSingletGaugeAlgebra` : the extension `G ⊕ K`, where `K` acts on singlets
  of `E`.
- `SemisimpleExtension.isAnomalyFree_addSingletGaugeAlgebra` : it is anomaly free when `E` and the
  action of `K` are.

## iii. Table of contents

- A. The extension `G ⊕ K`
- B. Anomaly freedom

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (i), where ideals made up of `su(2)` are added to an algebra,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open StandardModel FermionRepresentation

namespace SemisimpleExtension

variable {n m : ℕ} {γ : FermionRepresentation GaugeAlgebra n} {G K : Type*}
  [LieRing G] [LieAlgebra ℝ G] [LieAlgebra.IsSemisimple ℝ G] [FiniteDimensional ℝ G]
  [LieRing K] [LieAlgebra ℝ K] [LieAlgebra.IsSemisimple ℝ K] [FiniteDimensional ℝ K]

/-!

## A. The extension `G ⊕ K`

An injective map `e` from `Fin m` to `Fin n` chooses `m` of the `n` fermions. The algebra `K` acts
on the chosen fermions `e a` through its action `S` on `m` fermions, and leaves the other fermions
alone. A generator `(g, k)` of `G ⊕ K` acts by the sum of the matrices by which `g` and `k` act.

-/

/-- The semisimple extension obtained from a semisimple extension of the Standard Model gauge
  algebra by adding a second semisimple gauge algebra, which acts faithfully on chosen fermions
  that the extension does not act on. Its gauge algebra is the direct sum of the two, and the
  Standard Model gauge algebra is embedded in the first summand only. -/
noncomputable def addSingletGaugeAlgebra (E : SemisimpleExtension γ G)
    (S : FermionRepresentation K m) (hS : Function.Injective S.toLieHom) (e : Fin m ↪ Fin n)
    (hE : E.fermionRepresentation.ActsTriviallyOn (Set.range e)) :
    SemisimpleExtension γ (G × K) where
  embedding := E.embedding.prod 0
  embedding_injective := fun _ _ h => E.embedding_injective (congrArg Prod.fst h)
  fermionRepresentation :=
    (E.fermionRepresentation.comp (LieHom.fst ℝ G K)).addOfCommute
      ((S.extend e).comp (LieHom.snd ℝ G K)) fun x y =>
        commute_representationMatrix_representationMatrix_extend E.fermionRepresentation S e hE
          x.1 y.2
  fermionRepresentation_injective := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, k⟩ h
    have hM : E.fermionRepresentation.representationMatrix g +
        (S.extend e).representationMatrix k = 0 := congrArg Subtype.val h
    have hk : S.toLieHom k = 0 := Subtype.ext <| Matrix.ext fun i j => by
      have := congrFun (congrFun hM (e i)) (e j)
      rw [Matrix.add_apply, hE.representationMatrix_eq_zero_of_mem_right g _ ⟨j, rfl⟩ (j := e j),
        zero_add, representationMatrix_extend_apply_apply] at this
      exact this
    have hk0 : k = 0 := hS (hk.trans (map_zero _).symm)
    have hg : E.fermionRepresentation.toLieHom g = 0 := Subtype.ext <| by
      rw [hk0, representationMatrix_zero, add_zero] at hM
      exact hM
    exact Prod.ext (E.fermionRepresentation_injective (hg.trans (map_zero _).symm)) hk0
  comp_embedding := LieHom.ext fun a => Subtype.ext <|
    (congrArg₂ (· + ·) (E.representationMatrix_embedding a)
      (representationMatrix_zero (S.extend e))).trans (add_zero _)

variable (E : SemisimpleExtension γ G) (S : FermionRepresentation K m)
  (hS : Function.Injective S.toLieHom) (e : Fin m ↪ Fin n)
  (hE : E.fermionRepresentation.ActsTriviallyOn (Set.range e))

/-- In a semisimple extension with a second gauge algebra added on singlet fermions, a generator
  acts by the sum of the matrices of its component in the original gauge algebra and its component
  in the added one. -/
lemma representationMatrix_addSingletGaugeAlgebra (x : G × K) :
    (E.addSingletGaugeAlgebra S hS e hE).fermionRepresentation.representationMatrix x =
      E.fermionRepresentation.representationMatrix x.1 +
        (S.extend e).representationMatrix x.2 := rfl

/-- In a semisimple extension with a second gauge algebra added on singlet fermions, a generator
  acts between two of those fermions as its component in the added gauge algebra does. -/
@[simp]
lemma representationMatrix_addSingletGaugeAlgebra_apply_apply (x : G × K) (i j : Fin m) :
    (E.addSingletGaugeAlgebra S hS e hE).fermionRepresentation.representationMatrix x (e i) (e j) =
      S.representationMatrix x.2 i j := by
  rw [representationMatrix_addSingletGaugeAlgebra, Matrix.add_apply,
    hE.representationMatrix_eq_zero_of_mem_right x.1 _ ⟨j, rfl⟩, zero_add,
    representationMatrix_extend_apply_apply]

/-!

## B. Anomaly freedom

-/

/-- The extension with a gauge algebra added on singlet fermions is anomaly free when the original
  extension and the action of the added algebra are. -/
lemma isAnomalyFree_addSingletGaugeAlgebra (hEa : E.fermionRepresentation.IsAnomalyFree)
    (hSa : S.IsAnomalyFree) :
    (E.addSingletGaugeAlgebra S hS e hE).fermionRepresentation.IsAnomalyFree :=
  fun x y z => by
    refine (cubicAnomaly_addOfCommute (E.fermionRepresentation.comp (LieHom.fst ℝ G K))
      ((S.extend e).comp (LieHom.snd ℝ G K))
      (fun a b => commute_representationMatrix_representationMatrix_extend
        E.fermionRepresentation S e hE a.1 b.2)
      (fun a b => representationMatrix_mul_representationMatrix_extend_eq_zero
        E.fermionRepresentation S e hE a.1 b.2)
      (fun a b => representationMatrix_extend_mul_representationMatrix_eq_zero
        E.fermionRepresentation S e hE b.1 a.2)
      x y z).trans ?_
    simp [hEa _ _ _, hSa _ _ _]

end SemisimpleExtension
