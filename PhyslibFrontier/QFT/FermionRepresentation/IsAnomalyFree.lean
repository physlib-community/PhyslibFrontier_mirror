/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Defining
public import PhyslibFrontier.QFT.FermionRepresentation.Restrict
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

Any subalgebra of an anomaly-free gauge algebra is again anomaly free. For a semisimple gauge
algebra the converse holds for its simple ideals: it is anomaly free exactly when each simple
ideal is, since the mixed anomalies between different simple ideals vanish.

## ii. Key results

- `FermionRepresentation.IsAnomalyFree` : the cubic anomaly vanishes for all gauge bosons.
- `FermionRepresentation.not_isAnomalyFree_defining` : gauging all of `su(n)`, for `n ≥ 3`, is
  not anomaly free.
- `FermionRepresentation.isAnomalyFree_iff_forall_isSimple` : a semisimple gauge algebra is
  anomaly free exactly when its restriction to each simple ideal is.

## iii. Table of contents

- A. Anomaly freedom
- B. Gauging all of `su(n)` is anomalous
- C. Restricting an anomaly-free gauge algebra
- D. Semisimple gauge algebras

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(48)` is noted not to be anomaly free,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3,
  Section III step (ii), where a representation of a semisimple algebra is noted to be anomaly
  free exactly when its restriction to each simple ideal is,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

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

/-!

## C. Restricting an anomaly-free gauge algebra

-/

/-- If a gauge algebra acting on Weyl fermions is anomaly free, so is each of its subalgebras
  acting on the same fermions. -/
lemma IsAnomalyFree.restrict {R : FermionRepresentation L n} (hR : R.IsAnomalyFree)
    (K : LieSubalgebra ℝ L) : (R.restrict K).IsAnomalyFree :=
  fun a b c => hR a b c

/-!

## D. Semisimple gauge algebras

A semisimple gauge algebra is a direct sum of simple ideals, such as the `su(4)`, `su(2)` and
`su(2)` of the Pati–Salam algebra. In Mathlib these simple ideals are the minimal non-zero
ideals, the atoms of the lattice of ideals.

By `cubicAnomaly_eq_zero_of_ne`, the mixed anomalies between different simple ideals vanish. The
cubic anomaly is symmetric and linear in each gauge boson, and the simple ideals together span the
gauge algebra. Hence the only anomalies left are those within a single simple ideal. A semisimple
gauge algebra is therefore anomaly free exactly when each simple ideal is. Allanach, Gripaios and
Tooby-Smith use this to build the anomaly-free representations of semisimple algebras from those
of simple ones.

-/

section Semisimple

variable [LieAlgebra.IsSemisimple ℝ L]

/-- In a semisimple gauge algebra that is anomaly free within each simple ideal, gauge bosons
  `a`, `b` and `c` of any simple ideals `I`, `J` and `K` have no cubic anomaly. -/
lemma cubicAnomaly_eq_zero_of_forall_isAtom (R : FermionRepresentation L n)
    (h : ∀ I : LieIdeal ℝ L, IsAtom I → (R.restrict I).IsAnomalyFree) {I J K : LieIdeal ℝ L}
    (hI : IsAtom I) (hJ : IsAtom J) (hK : IsAtom K) {a b c : L} (ha : a ∈ I) (hb : b ∈ J)
    (hc : c ∈ K) : R.cubicAnomaly a b c = 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    by_cases hIK : I = K
    · subst hIK
      exact h I hI ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    · rw [cubicAnomaly_comm, cubicAnomaly_swap]
      exact R.cubicAnomaly_eq_zero_of_ne hK hI hI (Ne.symm hIK) (Ne.symm hIK) hc ha hb
  · by_cases hIK : I = K
    · subst hIK
      rw [cubicAnomaly_swap]
      exact R.cubicAnomaly_eq_zero_of_ne hJ hI hI (Ne.symm hIJ) (Ne.symm hIJ) hb ha hc
    · exact R.cubicAnomaly_eq_zero_of_ne hI hJ hK hIJ hIK ha hb hc

/-- A semisimple gauge algebra acting on Weyl fermions is anomaly free exactly when its
  restriction to each minimal non-zero ideal, each atom of the lattice of ideals, is anomaly
  free. These ideals are the simple ideals, as in `isAnomalyFree_iff_forall_isSimple`. -/
lemma isAnomalyFree_iff_forall_isAtom (R : FermionRepresentation L n) :
    R.IsAnomalyFree ↔ ∀ I : LieIdeal ℝ L, IsAtom I → (R.restrict I).IsAnomalyFree := by
  refine ⟨fun hR I _ => hR.restrict I, fun h a b c => ?_⟩
  have hspan (x : L) : x ∈ Submodule.span ℝ {y | ∃ I : LieIdeal ℝ L, IsAtom I ∧ y ∈ I} := by
    have hle : (⊤ : Submodule ℝ L) ≤
        Submodule.span ℝ {y | ∃ I : LieIdeal ℝ L, IsAtom I ∧ y ∈ I} := by
      rw [← LieSubmodule.top_toSubmodule (R := ℝ) (L := L) (M := L),
        ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top, LieSubmodule.sSup_toSubmodule]
      refine sSup_le ?_
      rintro _ ⟨I, hI, rfl⟩ y hy
      exact Submodule.subset_span ⟨I, hI, hy⟩
    exact hle Submodule.mem_top
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan a) ?_
  rintro x ⟨I, hI, hx⟩
  rw [cubicAnomaly_swap]
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan b) ?_
  rintro y ⟨J, hJ, hy⟩
  rw [cubicAnomaly_comm, cubicAnomaly_swap]
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan c) ?_
  rintro z ⟨K, hK, hz⟩
  exact R.cubicAnomaly_eq_zero_of_forall_isAtom h hK hJ hI hz hy hx

/-- A semisimple gauge algebra acting on Weyl fermions is anomaly free exactly when its
  restriction to each simple ideal is anomaly free. Here the simple ideals are the ideals that are
  simple Lie algebras in their own right. -/
lemma isAnomalyFree_iff_forall_isSimple (R : FermionRepresentation L n) :
    R.IsAnomalyFree ↔
      ∀ I : LieIdeal ℝ L, LieAlgebra.IsSimple ℝ I → (R.restrict I).IsAnomalyFree :=
  ⟨fun hR I _ => hR.restrict I, fun h => R.isAnomalyFree_iff_forall_isAtom.mpr fun I hI =>
    h I (LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI)⟩

end Semisimple

end FermionRepresentation
