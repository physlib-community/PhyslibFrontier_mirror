/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.PauliBasis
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

The Lie algebra `su(2)` is anomaly free however it acts on the fermions. So, in a semisimple
gauge algebra, the simple ideals that are copies of `su(2)` never spoil anomaly cancellation. This
is a fact Allanach, Gripaios and Tooby-Smith use in their catalogue.

## ii. Key results

- `FermionRepresentation.IsAnomalyFree` : the cubic anomaly vanishes for all gauge bosons.
- `FermionRepresentation.isAnomalyFree_of_span_eq_top` : it is enough to check this on a set of
  generators spanning the gauge algebra.
- `FermionRepresentation.not_isAnomalyFree_defining` : gauging all of `su(n)`, for `n ≥ 3`, is
  not anomaly free.
- `FermionRepresentation.isAnomalyFree_iff_forall_isSimple` : a semisimple gauge algebra is
  anomaly free exactly when its restriction to each simple ideal is.
- `FermionRepresentation.isAnomalyFree_su_two` : every action of `su(2)` on the fermions is
  anomaly free.

## iii. Table of contents

- A. Anomaly freedom
- B. Gauging all of `su(n)` is anomalous
- C. Restricting an anomaly-free gauge algebra
- D. Semisimple gauge algebras
- E. `su(2)` has no anomalies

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
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  `su(2)` is noted to have no anomalous representations,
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

/-- A gauge algebra acting on Weyl fermions is anomaly free if its cubic anomaly vanishes on all
  triples of generators from a set `s` that spans the gauge algebra, such as a basis. -/
lemma isAnomalyFree_of_span_eq_top (R : FermionRepresentation L n) {s : Set L}
    (hs : Submodule.span ℝ s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R.cubicAnomaly a b c = 0) : R.IsAnomalyFree := by
  have hspan (x : L) : x ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
  intro a b c
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan a) fun x hx => ?_
  rw [cubicAnomaly_swap]
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan b) fun y hy => ?_
  rw [cubicAnomaly_comm, cubicAnomaly_swap]
  refine R.cubicAnomaly_eq_zero_of_mem_span (hspan c) fun z hz => ?_
  exact h z hz y hy x hx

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

/-!

## E. `su(2)` has no anomalies

Write `d(x, y, z)` for the cubic anomaly `R.cubicAnomaly x y z` of three gauge bosons. Write
`b 0, b 1, b 2` for the generators `SULieAlgebra.pauliBasis` of `su(2)`, whose matrices are the
Pauli matrices `σ1, σ2, σ3`. In the hermitian presentation their brackets are
`⁅b 0, b 1⁆ = -2 • b 2` and its cyclic permutations.

The cubic anomaly is fixed by its values on these generators. Gauge invariance of the cubic
anomaly, `cubicAnomaly_gauge_invariant`, then forces all of these values to vanish:

- `d(b 2, b 1, b 1) = 0`. Here `b 2` is a non-zero multiple of the commutator `⁅b 0, b 1⁆`,
  so `cubicAnomaly_eq_zero_of_lie_eq_smul` applies. The same holds for each pair of distinct
  generators.
- `d(b 2, b 2, b 2) = 0`. Here `⁅b 0, b 1⁆` is a non-zero multiple of `b 2`, and `⁅b 0, b 2⁆`
  is a multiple of `b 1`. So `cubicAnomaly_self_eq_zero_of_lie_eq_smul` applies, using gauge
  invariance under `b 0`. The same holds for `b 0` and `b 1`.
- `d(b 0, b 1, b 2) = 0`. This follows from gauge invariance under `b 0`, applied to the gauge
  bosons `b 0`, `b 1` and `b 1`.

In group-theory language, `su(2)` has no non-zero totally symmetric invariant tensor `d_abc` with
three indices.

-/

open SULieAlgebra in
/-- Every action of `su(2)` on Weyl fermions is anomaly free: the cubic anomaly vanishes for any
  three gauge bosons, whatever the representation. -/
lemma isAnomalyFree_su_two (R : FermionRepresentation (SULieAlgebra 2 ℂ) n) :
    R.IsAnomalyFree := by
  set b := pauliBasis
  have hskew {x y z : SULieAlgebra 2 ℂ} (h : ⁅x, y⁆ = (-2 : ℝ) • z) : ⁅y, x⁆ = (2 : ℝ) • z := by
    rw [← lie_skew, h]; module
  have h01 := lie_pauliBasis_zero_one
  have h12 := lie_pauliBasis_one_two
  have h20 := lie_pauliBasis_two_zero
  have h211 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) h01
  have h200 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) (hskew h01)
  have h022 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) h12
  have h011 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) (hskew h12)
  have h100 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) h20
  have h122 := R.cubicAnomaly_eq_zero_of_lie_eq_smul (by norm_num) (hskew h20)
  have h222 := R.cubicAnomaly_self_eq_zero_of_lie_eq_smul (by norm_num) h01 (hskew h20)
  have h000 := R.cubicAnomaly_self_eq_zero_of_lie_eq_smul (by norm_num) h12 (hskew h01)
  have h111 := R.cubicAnomaly_self_eq_zero_of_lie_eq_smul (by norm_num) h20 (hskew h12)
  have h012 : R.cubicAnomaly (b 0) (b 1) (b 2) = 0 := by
    have hinv := R.cubicAnomaly_gauge_invariant (b 0) (b 0) (b 1) (b 1)
    rw [lie_self, h01, cubicAnomaly_zero_left, cubicAnomaly_smul_middle, cubicAnomaly_smul_right,
      R.cubicAnomaly_comm (b 0) (b 2), zero_add, ← add_smul, smul_eq_zero] at hinv
    exact hinv.resolve_left (by norm_num)
  refine R.isAnomalyFree_of_span_eq_top b.span_eq ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | with_reducible assumption
    | (rw [cubicAnomaly_swap]; with_reducible assumption)
    | (rw [cubicAnomaly_comm]; with_reducible assumption)
    | (rw [cubicAnomaly_swap, cubicAnomaly_comm]; with_reducible assumption)
    | (rw [cubicAnomaly_comm, cubicAnomaly_swap]; with_reducible assumption)
    | (rw [cubicAnomaly_swap, cubicAnomaly_comm, cubicAnomaly_swap]; with_reducible assumption)

end FermionRepresentation
