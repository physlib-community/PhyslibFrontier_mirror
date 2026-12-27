/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import PhyslibFrontier.QuantumMechanics.CARSystem.FiniteDimensional
public import PhyslibFrontier.QuantumMechanics.CARSystem.ModeTwirl
/-!

# Faithful representations of an even number of Majorana modes

## i. Overview

A nonzero representation of the canonical anticommutation relations (CAR) sends no nonzero
observable of an even number of Majorana modes to zero, and it preserves norms. Here a Majorana mode
is one orthonormal label of a field, and `2n` Majorana modes make up `n` fermionic modes. So a
polynomial in the fields of an even number of Majorana modes has the same norm in every realization
of the CAR. There is essentially one algebra of observables.

The number of Majorana modes has to be even. For one Majorana mode, `B(x) = x` and `B(x) = -x` are
both CAR systems in `ℂ` on the labels `ℝ`, and they give `1 - B(1)` different norms.

## ii. Key results

- `CARSystem.eq_zero_of_map_eq_zero` : a nonzero representation of the algebra of an even number of
  Majorana modes is faithful.
- `CARSystem.norm_map_of_mem_adjoin` : such a representation preserves norms.
- `CARSystem.norm_lift_eq_norm_lift` : all realizations of the CAR of an even number of Majorana
  modes give a polynomial in the fields the same norm.

## iii. Table of contents

- A. Representations are faithful
- B. All realizations give the same norms

## iv. References

* C. Bär and N. Ginoux, Classical and Quantum Fields on Lorentzian Manifolds, Appendix A.1,
  Corollary A.4 (the C*-algebra of a representation of the CAR is unique up to *-isomorphism),
  https://arxiv.org/pdf/1104.1158#page=28, and Proposition A.5 (this algebra is simple),
  https://arxiv.org/pdf/1104.1158#page=29. They are stated there for `n` fermionic modes, which here
  are `2n` Majorana modes. [ref: baer_ginoux_2011]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.2, Theorem 4.3 and Corollary 2 (irreducible representations of the CAR over
  an even-dimensional space are unitarily equivalent),
  https://arxiv.org/pdf/math-ph/0511030#page=16. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

variable {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CStarAlgebra A]
  (B : CARSystem (innerₗ E) A) {e : ι → E}

/-!

## A. Representations are faithful

-/

/-- A representation of the CAR in a nonzero C*-algebra sends no nonzero polynomial in the fields of
an even number of Majorana modes to zero. -/
lemma eq_zero_of_map_eq_zero [Finite ι] (hι : Even (Nat.card ι)) (he : Orthonormal ℝ e)
    {C : Type*} [CStarAlgebra C] [Nontrivial C] (π : A →⋆ₐ[ℂ] C) {x : A}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range fun i => B (e i))) (hπ : π x = 0) : x = 0 := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hι
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hstar : star x * x ∈ Algebra.adjoin ℂ (Set.range fun i => B (e i)) := by
    rw [← toSubalgebra_starAlgebraAdjoin, StarSubalgebra.mem_toSubalgebra] at hx ⊢
    exact mul_mem (star_mem hx) hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (B.modeTwirl_mem_span_one he hι (l := Finset.univ.toList) (by simp) hstar)
  have hc0 : c = 0 := by
    have h := B.map_modeTwirl_eq_zero e π Finset.univ.toList (x := star x * x)
      (by rw [map_mul, hπ, mul_zero])
    rw [← hc, map_smul, map_one] at h
    exact (smul_eq_zero.1 h).resolve_right one_ne_zero
  have hle := B.le_modeTwirl e Finset.univ.toList (star_mul_self_nonneg x)
  rw [← hc, hc0, zero_smul] at hle
  exact star_mul_self_eq_zero.1 (le_antisymm hle (star_mul_self_nonneg x))

/-- A representation of the CAR in a nonzero C*-algebra preserves the norm of every polynomial in
the fields of an even number of Majorana modes. -/
lemma norm_map_of_mem_adjoin [Finite ι] (hι : Even (Nat.card ι)) (he : Orthonormal ℝ e)
    {C : Type*} [CStarAlgebra C] [Nontrivial C] (π : A →⋆ₐ[ℂ] C) {x : A}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range fun i => B (e i))) : ‖π x‖ = ‖x‖ := by
  let D := StarAlgebra.adjoin ℂ (Set.range fun i => B (e i))
  have hD : D.toSubalgebra = Algebra.adjoin ℂ (Set.range fun i => B (e i)) :=
    B.toSubalgebra_starAlgebraAdjoin e
  have : FiniteDimensional ℂ D.toSubalgebra := hD ▸ B.finiteDimensional_adjoin he
  have : IsClosed (D : Set A) :=
    Submodule.isClosed_of_finiteDimensional D.toSubalgebra.toSubmodule
  have hinj : Function.Injective (π.comp D.subtype) :=
    (injective_iff_map_eq_zero _).2 fun y hy =>
      Subtype.ext (B.eq_zero_of_map_eq_zero hι he π (hD ▸ y.2) hy)
  exact (AddMonoidHomClass.isometry_iff_norm _).1 (NonUnitalStarAlgHom.isometry _ hinj)
    ⟨x, show x ∈ D.toSubalgebra from hD ▸ hx⟩

/-!

## B. All realizations give the same norms

-/

/-- A polynomial in the fields of an even number of Majorana modes has the same norm in every
realization of the CAR in a nonzero C*-algebra. Here `FreeAlgebra.lift` substitutes the fields for
formal generators labelled by the vectors of the finite-dimensional space of labels. -/
lemma norm_lift_eq_norm_lift {A' : Type*} [CStarAlgebra A'] [Nontrivial A] [Nontrivial A']
    [FiniteDimensional ℝ E] (hE : Even (Module.finrank ℝ E)) (B' : CARSystem (innerₗ E) A')
    (p : FreeAlgebra ℂ E) :
    ‖FreeAlgebra.lift ℂ (fun x => B x) p‖ = ‖FreeAlgebra.lift ℂ (fun x => B' x) p‖ := by
  let b := stdOrthonormalBasis ℝ E
  let C := B.prod B'
  have hmem := C.lift_mem_adjoin_basis b p
  have hι : Even (Nat.card (Fin (Module.finrank ℝ E))) := by simpa using hE
  have hfst : (StarAlgHom.fst ℂ A A').toAlgHom.comp (FreeAlgebra.lift ℂ fun x => C x) =
      FreeAlgebra.lift ℂ fun x => B x :=
    FreeAlgebra.hom_ext (funext fun x => by simp [C])
  have hsnd : (StarAlgHom.snd ℂ A A').toAlgHom.comp (FreeAlgebra.lift ℂ fun x => C x) =
      FreeAlgebra.lift ℂ fun x => B' x :=
    FreeAlgebra.hom_ext (funext fun x => by simp [C])
  rw [← DFunLike.congr_fun hfst p, ← DFunLike.congr_fun hsnd p]
  exact (C.norm_map_of_mem_adjoin hι b.orthonormal (StarAlgHom.fst ℂ A A') hmem).trans
    (C.norm_map_of_mem_adjoin hι b.orthonormal (StarAlgHom.snd ℂ A A') hmem).symm

end QuantumMechanics.CARSystem
