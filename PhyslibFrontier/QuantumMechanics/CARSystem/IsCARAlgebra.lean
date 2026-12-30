/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.FreeAlgebra.Lift
public import PhyslibFrontier.QuantumMechanics.CARSystem.Faithful
public import PhyslibFrontier.QuantumMechanics.CARSystem.GeneratedAlgebra
/-!

# Uniqueness of the CAR algebra

## i. Overview

A system of Majorana fields generates a C*-algebra of observables. For infinitely many Majorana
modes or an even number of them, the canonical anticommutation relations determine this algebra
up to a unique isomorphism matching the fields. This includes systems on incomplete label spaces.

Each polynomial involves only finitely many labels. Their span can be enlarged to an even number
of dimensions, so the finite-dimensional norm comparison applies. Norm continuity then gives
faithfulness on the entire generated algebra. The hypothesis `Even (Module.finrank ℝ E)` includes
infinite dimension because `Module.finrank` returns zero in that case.

## ii. Key results

- `CARSystem.IsCARAlgebra` : the Majorana fields generate the whole C*-algebra.
- `CARSystem.IsCARAlgebra.isometry` : every nonzero representation preserves norms for even
  or infinite dimension.
- `CARSystem.IsCARAlgebra.existsUnique_starAlgEquiv` : uniqueness of the nonzero CAR algebra
  in these dimensions.

## iii. Table of contents

- A. When the fields generate the ambient algebra
- B. Norm comparison on finite sets of labels
- C. Faithfulness and uniqueness

## iv. References

* C. Bär and N. Ginoux, Classical and Quantum Fields on Lorentzian Manifolds, Appendix A.1,
  Corollary A.4, https://arxiv.org/pdf/1104.1158#page=28. [ref: baer_ginoux_2011]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

variable {E A D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CStarAlgebra A] [CStarAlgebra D] (B : CARSystem (innerₗ E) A)

/-!

## A. When the fields generate the ambient algebra

-/

/-- A C*-algebra is a CAR algebra for a system of Majorana fields if the fields generate it. -/
def IsCARAlgebra : Prop := B.generatedAlgebra = ⊤

lemma isCARAlgebra_toGeneratedAlgebra : B.toGeneratedAlgebra.IsCARAlgebra := by
  refine eq_top_iff.2 fun a _ => closure_subtype.2 ?_
  have himage : ((↑) '' (StarAlgebra.adjoin ℂ (Set.range B.toGeneratedAlgebra) :
      Set B.generatedAlgebra) : Set A) = StarAlgebra.adjoin ℂ (Set.range B) := by
    have := StarAlgHom.map_adjoin B.generatedAlgebra.subtype (Set.range B.toGeneratedAlgebra)
    rw [← Set.range_comp] at this
    exact congrArg SetLike.coe this
  rw [himage]
  exact a.2

variable {B} in
lemma IsCARAlgebra.denseRange_lift (h : B.IsCARAlgebra) :
    DenseRange (FreeAlgebra.lift ℂ fun x => B x) := by
  have he : (StarAlgebra.adjoin ℂ (Set.range B)).toSubalgebra =
      (FreeAlgebra.lift ℂ fun x => B x).range :=
    (B.toSubalgebra_starAlgebraAdjoin id).trans
      (Algebra.adjoin_range_eq_range_freeAlgebra_lift ℂ E _)
  intro a
  have ha : a ∈ B.generatedAlgebra := h ▸ StarSubalgebra.mem_top
  exact closure_mono (fun x hx => show x ∈ (FreeAlgebra.lift ℂ fun y => B y).range from
    he ▸ (show x ∈ (StarAlgebra.adjoin ℂ (Set.range B)).toSubalgebra from hx)) ha

/-!

## B. Norm comparison on finite sets of labels

-/

open Submodule Module
open scoped CStarAlgebra

/-- A nonzero representation preserves the norm of every field polynomial when the number of
Majorana modes is even or infinite. -/
lemma norm_map_lift [Nontrivial D] (hE : Even (finrank ℝ E)) (π : A →⋆ₐ[ℂ] D)
    (p : FreeAlgebra ℂ E) :
    ‖π (FreeAlgebra.lift ℂ (fun x => B x) p)‖ = ‖FreeAlgebra.lift ℂ (fun x => B x) p‖ := by
  have := π.toRingHom.domain_nontrivial
  obtain ⟨W, hW, he, q, hq⟩ := FreeAlgebra.exists_submodule_lift_of_finrank ℝ
    (fun x => B x) Even hE (fun n hn => by simp [Nat.even_add, hn]) p
  let C : CARSystem (innerₗ W) A := B.comp W.subtype (fun _ _ => rfl)
  rw [← hq]
  exact (congrArg norm (C.map_lift π q)).trans ((C.map π).norm_lift_eq_norm_lift he C q)

/-!

## C. Faithfulness and uniqueness

-/

/-- All nonzero realizations assign the same norm to a field polynomial for an even or infinite
number of Majorana modes. -/
lemma norm_lift_eq_norm_lift_of_even_finrank [Nontrivial A] [Nontrivial D]
    (hE : Even (finrank ℝ E)) (B' : CARSystem (innerₗ E) D) (p : FreeAlgebra ℂ E) :
    ‖FreeAlgebra.lift ℂ (fun x => B x) p‖ = ‖FreeAlgebra.lift ℂ (fun x => B' x) p‖ := by
  have hf := (B.prod B').norm_map_lift hE (StarAlgHom.fst ℂ A D) p
  have hs := (B.prod B').norm_map_lift hE (StarAlgHom.snd ℂ A D) p
  rw [map_lift] at hf hs
  exact hf.trans hs.symm

namespace IsCARAlgebra

variable {B}

/-- A representation of a generated CAR algebra is determined by its action on the fields. -/
lemma hom_ext (h : B.IsCARAlgebra) {π ρ : A →⋆ₐ[ℂ] D} (hπ : ∀ x, π (B x) = ρ (B x)) :
    π = ρ := by
  refine DFunLike.coe_injective
    (h.denseRange_lift.equalizer (map_continuous π) (map_continuous ρ) ?_)
  funext p
  have he : (fun x => B.map π x) = fun x => B.map ρ x := funext hπ
  rw [Function.comp_apply, Function.comp_apply, map_lift, map_lift, he]

/-- Every nonzero representation of a CAR algebra preserves norms when the number of Majorana
modes is even or infinite. -/
lemma isometry [Nontrivial D] (h : B.IsCARAlgebra) (hE : Even (finrank ℝ E))
    (π : A →⋆ₐ[ℂ] D) : Isometry π := by
  refine AddMonoidHomClass.isometry_of_norm π fun a => congrFun
    (h.denseRange_lift.equalizer (map_continuous π).norm continuous_norm ?_) a
  exact funext (B.norm_map_lift hE π)

/-- A representation matching the generating fields of two nonzero CAR algebras is bijective
for an even or infinite number of Majorana modes. -/
lemma bijective [Nontrivial D] (h : B.IsCARAlgebra) (hE : Even (finrank ℝ E))
    {B' : CARSystem (innerₗ E) D} (h' : B'.IsCARAlgebra) {π : A →⋆ₐ[ℂ] D}
    (hπ : ∀ x, π (B x) = B' x) : Function.Bijective π := by
  have hiso := h.isometry hE π
  refine ⟨hiso.injective, fun b => ?_⟩
  have hle : B'.generatedAlgebra ≤ π.range :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (Set.range_subset_iff.2 fun x => ⟨B x, hπ x⟩))
      hiso.isClosedEmbedding.isClosed_range
  exact hle (h' ▸ StarSubalgebra.mem_top)

/-- For an even or infinite number of Majorana modes each CAR system defines a unique
representation of any nonzero CAR algebra on the same labels. -/
lemma existsUnique_starAlgHom [Nontrivial A] (h : B.IsCARAlgebra) (hE : Even (finrank ℝ E))
    (B' : CARSystem (innerₗ E) D) : ∃! π : A →⋆ₐ[ℂ] D, ∀ x, π (B x) = B' x := by
  let G := (B.prod B').generatedAlgebra
  let p : G →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A D).comp G.subtype
  have hp : ∀ x, p ((B.prod B').toGeneratedAlgebra x) = B x := fun _ => rfl
  let e := StarAlgEquiv.ofBijective p
    ((B.prod B').isCARAlgebra_toGeneratedAlgebra.bijective hE h hp)
  let π : A →⋆ₐ[ℂ] D := ((StarAlgHom.snd ℂ A D).comp G.subtype).comp (StarAlgHom.ofClass e.symm)
  have hπ (x : E) : π (B x) = B' x := by
    have he : e.symm (B x) = (B.prod B').toGeneratedAlgebra x := e.symm_apply_eq.2 (hp x).symm
    exact congrArg (fun g : G => (g : A × D).2) he
  exact ⟨π, hπ, fun ρ hρ => h.hom_ext fun x => (hρ x).trans (hπ x).symm⟩

/-- For an even or infinite number of Majorana modes there is a unique *-isomorphism matching
the generating fields of two nonzero CAR algebras. -/
lemma existsUnique_starAlgEquiv [Nontrivial A] [Nontrivial D] (h : B.IsCARAlgebra)
    (hE : Even (finrank ℝ E)) {B' : CARSystem (innerₗ E) D} (h' : B'.IsCARAlgebra) :
    ∃! e : A ≃⋆ₐ[ℂ] D, ∀ x, e (B x) = B' x := by
  obtain ⟨π, hπ, hu⟩ := h.existsUnique_starAlgHom hE B'
  refine ⟨StarAlgEquiv.ofBijective π (h.bijective hE h' hπ), hπ, fun e he => ?_⟩
  have heq := hu (StarAlgHom.ofClass e) he
  exact DFunLike.ext _ _ fun a => DFunLike.congr_fun heq a

end IsCARAlgebra

end QuantumMechanics.CARSystem
