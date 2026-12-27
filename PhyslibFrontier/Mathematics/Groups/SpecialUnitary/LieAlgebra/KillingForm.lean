/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# The Killing form of `su(n)` is negative definite

## i. Overview

The Killing form of a Lie algebra is `K(x, y) = tr(ad x ∘ ad y)`, where `ad x` is the map
`y ↦ ⁅x, y⁆`. In the hermitian presentation `SULieAlgebra n ℂ` of `su(n)`, where the bracket is
`⁅x, y⁆ = i (x y - y x)`, it is `K(x, y) = -2n tr(x y)`. Since `tr(x x) > 0` for every non-zero
hermitian matrix `x`, the Killing form is negative definite. Negative definiteness is the
property of the Lie algebra of a compact semisimple group, such as `SU(n)`.

A negative definite form is non-degenerate. By Cartan's criterion, `su(n)` is then semisimple.
That is, it is a direct sum of simple Lie algebras, and has no non-zero abelian ideal.

The same negativity shows that a subalgebra of `su(n)` is semisimple when only zero commutes
with all of it. This applies to algebras such as `so(10)`.

For `n ≤ 1` the Lie algebra `su(n)` is zero, and all of the statements here hold trivially.

## ii. Key results

- `SULieAlgebra.killingForm_apply` : the Killing form of `su(n)` is `K(x, y) = -2n tr(x y)`.
- `SULieAlgebra.killingForm_self_neg` : the Killing form of `su(n)` is negative definite.
- `SULieAlgebra.isKilling` : the Killing form of `su(n)` is non-degenerate.
- `SULieAlgebra.isSemisimple` : `su(n)` is semisimple.
- `SULieAlgebra.isSemisimple_of_center_eq_bot` : a subalgebra of `su(n)` with trivial center is
  semisimple.

## iii. Table of contents

- A. The Killing form
- B. Semisimplicity

## iv. References

* Wikipedia contributors, Killing form, section Matrix elements (the Killing form of `su(n)` is
  `2n tr(X Y)` for skew-hermitian `X` and `Y`), section Properties (Cartan's criterion), and
  section Connection with real forms (the Killing form of a compact semisimple Lie algebra is
  negative definite).
  <https://en.wikipedia.org/wiki/Killing_form#Matrix_elements>. [ref: wikipedia_killing_form]
* Wikipedia contributors, Cartan's criterion, section Cartan's criterion for semisimplicity (in
  characteristic zero, a finite-dimensional Lie algebra is semisimple exactly when its Killing
  form is non-degenerate).
  <https://en.wikipedia.org/wiki/Cartan%27s_criterion#Cartan%27s_criterion_for_semisimplicity>.
  [ref: wikipedia_cartans_criterion]
* J. Dieudonné, On semi-simple Lie algebras, Proc. Amer. Math. Soc. 4 (1953), pages 931–932 (the
  proof that a non-degenerate Killing form makes a Lie algebra a direct sum of simple ones, which
  Mathlib follows).
  <https://www.ams.org/proc/1953-004-06/S0002-9939-1953-0059262-6/>. [ref: dieudonne1953]

-/

@[expose] public section

open TensorProduct LieAlgebra

namespace SULieAlgebra

variable {n : ℕ}

/-!

## A. The Killing form

-/

/-- The Killing form of `su(n)` is `K(x, y) = -2n tr(x y)`, for traceless hermitian matrices `x`
  and `y`. The trace `tr(x y)` is real, and is written here as its real part. -/
lemma killingForm_apply (x y : SULieAlgebra n ℂ) :
    killingForm ℝ (SULieAlgebra n ℂ) x y = -(2 * n) * (x.1 * y.1).trace.re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim x 0]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← adjointContr_tmul, adjointContr_eq_killingForm]
    field_simp

/-- The Killing form of `su(n)` is negative definite. -/
lemma killingForm_self_neg {x : SULieAlgebra n ℂ} (hx : x ≠ 0) :
    killingForm ℝ (SULieAlgebra n ℂ) x x < 0 := by
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hx (Subsingleton.elim x 0)).elim
    · exact_mod_cast hn
  rw [killingForm_apply, ← adjointContr_tmul]
  exact mul_neg_of_neg_of_pos (by linarith) (adjointContr_self_pos hx)

/-!

## B. Semisimplicity

-/

/-- The Killing form of `su(n)` is non-degenerate. -/
instance isKilling : IsKilling ℝ (SULieAlgebra n ℂ) where
  killingCompl_top_eq_bot := by
    refine (LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_
    by_contra hx0
    exact (killingForm_self_neg hx0).ne
      ((LieIdeal.mem_killingCompl ℝ _ _).mp hx x (LieSubmodule.mem_top x))

/-- The Lie algebra `su(n)` is semisimple, by Cartan's criterion (Dieudonné, On semi-simple Lie
  algebras, pages 931–932). -/
lemma isSemisimple (n : ℕ) : IsSemisimple ℝ (SULieAlgebra n ℂ) := inferInstance

/-- A subalgebra of `su(n)` in which only zero commutes with everything is semisimple. -/
lemma isSemisimple_of_center_eq_bot (K : LieSubalgebra ℝ (SULieAlgebra n ℂ))
    (hK : center ℝ K = ⊥) : IsSemisimple ℝ K := by
  let Φ : LinearMap.BilinForm ℝ K :=
    -((killingForm ℝ (SULieAlgebra n ℂ)).restrict K.toSubmodule)
  have hΦ (x y : K) : Φ x y = -killingForm ℝ (SULieAlgebra n ℂ) x.1 y.1 := rfl
  have hpos (x : K) (h : Φ x x = 0) : x = 0 := by
    by_contra hx
    exact (killingForm_self_neg (x := x.1) (by simpa using hx)).ne (neg_eq_zero.mp h)
  have hinv : Φ.lieInvariant K := fun x y z => by
    have h : killingForm ℝ (SULieAlgebra n ℂ) ⁅y.1, x.1⁆ z.1 =
        killingForm ℝ (SULieAlgebra n ℂ) y.1 ⁅x.1, z.1⁆ :=
      LieModule.traceForm_apply_lie_apply ℝ (SULieAlgebra n ℂ) (SULieAlgebra n ℂ) y.1 x.1 z.1
    rw [hΦ, hΦ, neg_neg, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, ← h,
      ← lie_skew x.1 y.1, map_neg, LinearMap.neg_apply, neg_neg]
  refine InvariantForm.isSemisimple_of_nondegenerate Φ
    ⟨fun x hx => hpos x (hx x), fun x hx => hpos x (hx x)⟩ hinv
    (fun x y h => by rwa [hΦ, LieModule.traceForm_comm] at h) fun I hI hab => hI.1 ?_
  refine (LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_
  rw [← LieSubmodule.mem_bot (R := ℝ) (L := K), ← hK]
  intro y
  have hz : ⁅x, y⁆ ∈ I := lie_mem_left ℝ K I x y hx
  have hxz : ⁅x, ⁅x, y⁆⁆ = 0 := congrArg Subtype.val (hab.trivial ⟨x, hx⟩ ⟨_, hz⟩)
  have h0 : ⁅x, y⁆ = 0 := hpos _ (by rw [hinv, hxz, map_zero, neg_zero])
  rw [← lie_skew, h0, neg_zero]

end SULieAlgebra
