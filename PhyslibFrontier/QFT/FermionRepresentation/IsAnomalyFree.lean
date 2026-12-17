/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.CubicAnomaly
public import PhyslibFrontier.QFT.FermionRepresentation.Defining
/-!

# Anomaly-free representations on Weyl fermions

## i. Overview

A gauge algebra acting on `n` left-handed Weyl fermions is anomaly free when its cubic anomaly
`tr (T_a {T_b, T_c})` vanishes for all gauge bosons `a`, `b` and `c`. This is the condition for
the gauge theory to be free of local gauge anomalies.

Gauging all of `su(n)`, acting on the `n` fermions in its defining way, is never anomaly free for
`n ≥ 3`. The diagonal generator `X` giving charges `2, -1, -1` to three of the fermions and
charge `0` to the rest has `tr (X {X, X}) = 2 (2³ - 1 - 1) = 12`. For `n = 48` this is the remark of
Allanach, Gripaios and Tooby-Smith that `su(48)` is not anomaly free. So the anomaly-free gauge
algebras in their catalogue are proper subalgebras of `su(48)`.

## ii. Key results

- `FermionRepresentation.IsAnomalyFree` : the cubic anomaly vanishes for all gauge bosons.
- `FermionRepresentation.not_isAnomalyFree_defining` : gauging all of `su(n)`, for `n ≥ 3`, is
  not anomaly free.

## iii. Table of contents

- A. Anomaly freedom
- B. Gauging all of `su(n)` is anomalous

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(48)` is noted not to be anomaly free,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. Anomaly freedom

-/

/-- A gauge algebra acting on Weyl fermions is anomaly free when its cubic anomaly vanishes for
  all gauge bosons. -/
def IsAnomalyFree (R : FermionRepresentation L n) : Prop :=
  ∀ a b c : L, R.cubicAnomaly a b c = 0

/-- A gauge algebra acting on Weyl fermions is not anomaly free if the representation matrix
  `T_a` of some generator `a` has `tr (T_a³) ≠ 0`. -/
lemma not_isAnomalyFree_of_trace_pow_three_ne_zero (R : FermionRepresentation L n) (a : L)
    (h : (R.representationMatrix a ^ 3).trace ≠ 0) : ¬ R.IsAnomalyFree := fun hR => by
  have h2 := hR a a a
  rw [cubicAnomaly_self] at h2
  exact h ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-!

## B. Gauging all of `su(n)` is anomalous

-/

/-- The charges `2, -1, -1, 0, …, 0` of the fermions under a diagonal generator of `su(n + 3)`.
  They sum to zero, but their cubes sum to `6`. -/
private def anomalousCharges (n : ℕ) : Fin (n + 3) → ℝ :=
  Fin.cons 2 (Fin.cons (-1) (Fin.cons (-1) 0))

/-- The diagonal generator of `su(n + 3)` giving the fermions the charges `2, -1, -1, 0, …, 0`. -/
private noncomputable def anomalousGenerator (n : ℕ) : SULieAlgebra (n + 3) ℂ :=
  SULieAlgebra.ofMatrix (Matrix.diagonal fun i => (anomalousCharges n i : ℂ))
    (by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      exact Complex.conj_ofReal _)
    (by simp [Matrix.trace_diagonal, Fin.sum_univ_succ, anomalousCharges]; norm_num)

/-- Gauging all of `su(n)`, acting on `n ≥ 3` Weyl fermions in its defining way, is not anomaly
  free: the generator `X` giving charges `2, -1, -1, 0, …, 0` has `tr (X³) = 6`. -/
lemma not_isAnomalyFree_defining (hn : 3 ≤ n) : ¬ (defining n).IsAnomalyFree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine not_isAnomalyFree_of_trace_pow_three_ne_zero _ (anomalousGenerator m) ?_
  simp [anomalousGenerator, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_succ,
    anomalousCharges]
  norm_num

end FermionRepresentation
