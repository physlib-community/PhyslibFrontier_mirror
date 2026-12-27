/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialOrthogonal.LieAlgebra.PlaneGenerator
/-!

# Semisimplicity of `so(n)`

## i. Overview

A generator of `so(n)` that commutes with the rotations in every coordinate plane vanishes once
there are three axes. So for `n ≥ 3` the center of `so(n)` is trivial, and `so(n)` is semisimple.

## ii. Key results

- `SOLieAlgebra.center_eq_bot` : the center of `so(n)` is trivial for `n ≥ 3`.
- `SOLieAlgebra.isSemisimple` : `so(n)` is semisimple for `n ≥ 3`.

## iii. Table of contents

- A. Semisimplicity

## iv. References

* Wikipedia contributors, Orthogonal group, section Lie algebra (over the real numbers, the
  algebras `so(n)` are compact real forms of the semisimple families `B_k`, for `n = 2k + 1`, and
  `D_r`, for `n = 2r`).
  <https://en.wikipedia.org/wiki/Orthogonal_group#Lie_algebra>. [ref: wikipedia_orthogonal_group]
* Wikipedia contributors, Semisimple Lie algebra, section Examples (`so(2)` is commutative, so
  the family `D_r` is semisimple only for `r > 1`).
  <https://en.wikipedia.org/wiki/Semisimple_Lie_algebra#Examples>.
  [ref: wikipedia_semisimple_lie_algebra]
* H. Georgi, Lie Algebras in Particle Physics, 2nd ed., chapter 19, "The Classical Groups",
  pp. 237–243 (the orthogonal algebras among the classical Lie algebras).
  <https://doi.org/10.1201/9780429499210-20>. [ref: georgi_lie_algebras]

-/

@[expose] public section

open Matrix Complex

namespace SOLieAlgebra

variable {n : ℕ}

/-!

## A. Semisimplicity

-/

/-- For `n ≥ 3` only the zero generator of `so(n)` commutes with all of `so(n)`. -/
lemma center_eq_bot (hn : 3 ≤ n) : LieAlgebra.center ℝ (SOLieAlgebra n) = ⊥ := by
  refine (LieSubmodule.eq_bot_iff _).mpr fun X hX => Subtype.ext (Subtype.ext ?_)
  ext a c
  suffices X.1.1 a c = 0 by simpa
  rcases eq_or_ne c a with rfl | hca
  · exact val_apply_self X c
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, c})
    (t := Finset.univ) (Finset.card_le_two.trans_lt (by simp; omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have h := congrArg (fun Y : SOLieAlgebra n => Y.1.1) (hX (planeGenerator a b))
  simp only [LieSubalgebra.coe_bracket, SULieAlgebra.val_bracket, ZeroMemClass.coe_zero,
    smul_eq_zero, I_ne_zero, false_or, sub_eq_zero] at h
  simpa [sub_mul, mul_sub, hb.1, Ne.symm hb.2, hca,
    I_ne_zero] using congrFun (congrFun h b) c

/-- The Lie algebra `so(n)` is semisimple for `n ≥ 3`. -/
lemma isSemisimple (hn : 3 ≤ n) : LieAlgebra.IsSemisimple ℝ (SOLieAlgebra n) :=
  SULieAlgebra.isSemisimple_of_center_eq_bot _ (center_eq_bot hn)

/-- The Lie algebras `so(3)`, `so(4)` and so on are semisimple. -/
instance : LieAlgebra.IsSemisimple ℝ (SOLieAlgebra (n + 3)) := isSemisimple (by omega)

end SOLieAlgebra
