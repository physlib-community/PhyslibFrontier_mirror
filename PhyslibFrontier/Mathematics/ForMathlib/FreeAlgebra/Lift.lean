/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!

# Restricting free algebra generators to a subspace

## i. Overview

When generators are indexed by vectors, each polynomial uses only a finite-dimensional
subspace of indices. The assignment of values to generators need not be linear.

## ii. Key results

- `FreeAlgebra.exists_submodule_lift` : evaluation depends only on a finite-dimensional subspace.
- `FreeAlgebra.exists_submodule_lift_of_finrank` : the dimension can meet a rank constraint.

## iii. Table of contents

- A. Evaluation on subspaces

## iv. References

- None.

-/

@[expose] public section

namespace FreeAlgebra

open Submodule Module

/-!

## A. Evaluation on subspaces

-/

variable (K : Type*) [Field K] {E : Type*} [AddCommGroup E] [Module K E]
  {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] (f : E → A)

/-- Every polynomial can be evaluated on any subspace containing a fixed finite-dimensional
subspace of the index space. -/
lemma exists_submodule_lift (p : FreeAlgebra R E) :
    ∃ U : Submodule K E, FiniteDimensional K U ∧ ∀ W : Submodule K E, U ≤ W →
      ∃ q : FreeAlgebra R W, FreeAlgebra.lift R (fun x : W => f x) q =
        FreeAlgebra.lift R (fun x => f x) p := by
  induction p using FreeAlgebra.induction with
  | grade0 c => exact ⟨⊥, inferInstance, fun W _ => ⟨algebraMap R _ c, by simp⟩⟩
  | grade1 x =>
    refine ⟨span K {x}, inferInstance, fun W h => ?_⟩
    exact ⟨FreeAlgebra.ι R (⟨x, h (subset_span (Set.mem_singleton x))⟩ : W), by simp⟩
  | mul p q hp hq | add p q hp hq =>
    obtain ⟨U, hU, hp⟩ := hp
    obtain ⟨V, hV, hq⟩ := hq
    refine ⟨U ⊔ V, inferInstance, fun W h => ?_⟩
    obtain ⟨r, hr⟩ := hp W (le_sup_left.trans h)
    obtain ⟨s, hs⟩ := hq W (le_sup_right.trans h)
    first | exact ⟨r * s, by rw [map_mul, hr, hs, map_mul]⟩
          | exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩

lemma exists_submodule_lift_of_finrank (P : ℕ → Prop) (hE : P (finrank K E))
    (hsucc : ∀ n, ¬ P n → P (n + 1)) (p : FreeAlgebra R E) :
    ∃ W : Submodule K E, FiniteDimensional K W ∧ P (finrank K W) ∧
      ∃ q : FreeAlgebra R W, FreeAlgebra.lift R (fun x : W => f x) q =
        FreeAlgebra.lift R (fun x => f x) p := by
  obtain ⟨U, hU, hp⟩ := exists_submodule_lift K f p
  by_cases he : P (finrank K U)
  · exact ⟨U, hU, he, hp U le_rfl⟩
  have hne : U ≠ ⊤ := by
    rintro rfl
    exact he (by simpa using hE)
  obtain ⟨x, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hne)
  have hx' : x ≠ 0 := fun h => hx.2 (h.symm ▸ U.zero_mem)
  refine ⟨U ⊔ span K {x}, inferInstance, ?_, hp _ le_sup_left⟩
  have hd := U.finrank_sup_add_finrank_inf_eq (span K {x})
  rw [(disjoint_span_singleton_of_notMem hx.2).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hx'] at hd
  rw [hd]
  exact hsucc _ he

end FreeAlgebra
