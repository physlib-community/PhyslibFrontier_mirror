/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# The cubic anomaly of a gauge algebra acting on Weyl fermions

## i. Overview

A gauge algebra acting on `n` left-handed Weyl fermions sends each generator `a` to its
representation matrix `T_a`. The cubic anomaly `tr (T_a {T_b, T_c})` is the group-theory factor
of the triangle diagram with three external gauge bosons `a`, `b` and `c`.

Physlib's `ACCSystem` treats anomalies only for `u(1)` charges. A `u(1)` acting by diagonal charges
`Qᵢ` that sum to zero is a representation on the fermions. Its cubic anomaly at the generator is
`2 Σ Qᵢ³`, so it vanishes exactly when the cubic anomaly cancellation condition `Σ Qᵢ³ = 0` holds.
The cubic anomaly here also covers non-abelian gauge algebras, such as `su(5)` or `so(10)`.

## ii. Key results

- `FermionRepresentation.cubicAnomaly` : the cubic anomaly `tr (T_a {T_b, T_c})`.
- `FermionRepresentation.cubicAnomaly_self` : with all three generators equal, it is
  `2 tr (T_a³)`.
- `FermionRepresentation.cubicAnomaly_swap` : it is symmetric in its first two gauge bosons;
  together with `FermionRepresentation.cubicAnomaly_comm`, it is symmetric in all three.
- `FermionRepresentation.cubicAnomaly_lie_eq_zero` : a commutator `⁅x, y⁆` has no cubic anomaly
  with gauge bosons that commute with `y`.
- `FermionRepresentation.cubicAnomaly_eq_zero_of_ne` : in a semisimple gauge algebra, a gauge
  boson of one simple ideal has no cubic anomaly with gauge bosons of other simple ideals.

## iii. Table of contents

- A. The cubic anomaly
- B. Symmetry and linearity
- C. The anomaly of a commutator
- D. Mixed anomalies between simple ideals

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  anomaly freedom of the map `β` into `su(48)` is required,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The cubic anomaly

-/

/-- The cubic anomaly `tr (T_a {T_b, T_c})` of the gauge algebra acting on the fermions, where
  `T_a` is the representation matrix of the generator `a`. It is the group-theory factor of the
  triangle diagram with external gauge bosons `a`, `b` and `c`. -/
noncomputable def cubicAnomaly (R : FermionRepresentation L n) (a b c : L) : ℂ :=
  (R.representationMatrix a * (R.representationMatrix b * R.representationMatrix c +
    R.representationMatrix c * R.representationMatrix b)).trace

/-- The cubic anomaly is symmetric in its last two gauge bosons. -/
lemma cubicAnomaly_comm (R : FermionRepresentation L n) (a b c : L) :
    R.cubicAnomaly a b c = R.cubicAnomaly a c b := by
  rw [cubicAnomaly, cubicAnomaly, add_comm]

/-- With all three gauge bosons equal to `a`, the cubic anomaly is `2 tr (T_a³)`, where `T_a` is
  the representation matrix of `a`. -/
lemma cubicAnomaly_self (R : FermionRepresentation L n) (a : L) :
    R.cubicAnomaly a a a = 2 * (R.representationMatrix a ^ 3).trace := by
  rw [cubicAnomaly, mul_add, Matrix.trace_add, pow_three, two_mul]

/-!

## B. Symmetry and linearity

By the cyclicity of the trace, the cubic anomaly is symmetric in all three gauge bosons. It is
also linear in each of them, so it is fixed by its values on a set of generators that spans the
gauge algebra.

-/

/-- The cubic anomaly is symmetric in its first two gauge bosons. Together with
  `cubicAnomaly_comm`, this makes it symmetric in all three. -/
lemma cubicAnomaly_swap (R : FermionRepresentation L n) (a b c : L) :
    R.cubicAnomaly a b c = R.cubicAnomaly b a c := by
  simp only [cubicAnomaly, mul_add, Matrix.trace_add, ← mul_assoc]
  rw [Matrix.trace_mul_cycle, add_comm, Matrix.trace_mul_cycle (R.representationMatrix a),
    Matrix.trace_mul_cycle (R.representationMatrix c)]

/-- The cubic anomaly vanishes when the first gauge boson is zero. -/
@[simp]
lemma cubicAnomaly_zero_left (R : FermionRepresentation L n) (b c : L) :
    R.cubicAnomaly 0 b c = 0 := by
  simp [cubicAnomaly]

/-- The cubic anomaly is additive in its first gauge boson. -/
lemma cubicAnomaly_add_left (R : FermionRepresentation L n) (a a' b c : L) :
    R.cubicAnomaly (a + a') b c = R.cubicAnomaly a b c + R.cubicAnomaly a' b c := by
  simp [cubicAnomaly, add_mul, Matrix.trace_add]

/-- The cubic anomaly is real-linear in its first gauge boson. -/
lemma cubicAnomaly_smul_left (R : FermionRepresentation L n) (r : ℝ) (a b c : L) :
    R.cubicAnomaly (r • a) b c = r • R.cubicAnomaly a b c := by
  simp [cubicAnomaly, Matrix.trace_smul]

/-- If the cubic anomaly of a gauge boson with `b` and `c` vanishes for every gauge boson in a
  set `s`, then it vanishes for every combination of them, every element of the span of `s`. -/
lemma cubicAnomaly_eq_zero_of_mem_span (R : FermionRepresentation L n) {s : Set L} {a : L}
    (ha : a ∈ Submodule.span ℝ s) {b c : L} (h : ∀ x ∈ s, R.cubicAnomaly x b c = 0) :
    R.cubicAnomaly a b c = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact R.cubicAnomaly_zero_left b c
  | add x y _ _ hx hy => rw [cubicAnomaly_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [cubicAnomaly_smul_left, hx, smul_zero]

/-!

## C. The anomaly of a commutator

A gauge boson that is a commutator `⁅x, y⁆`, where `y` commutes with the gauge bosons `b` and
`c`, has no cubic anomaly with `b` and `c`. Its representation matrix is
`i (T_x T_y - T_y T_x)`, and the cyclicity of the trace turns `tr (T_y T_x {T_b, T_c})` into
`tr (T_x {T_b, T_c} T_y)`, which equals `tr (T_x T_y {T_b, T_c})` because `T_y` commutes with
`T_b` and `T_c`.

This is why mixed anomalies vanish between distinct simple factors of a semisimple gauge
algebra, such as the `su(3)`-`su(2)`-`su(2)` anomaly in the Standard Model.

-/

/-- The gauge boson `⁅x, y⁆` has no cubic anomaly with gauge bosons `b` and `c` that commute
  with `y`. -/
lemma cubicAnomaly_lie_eq_zero (R : FermionRepresentation L n) (x : L) {y b c : L}
    (hb : ⁅y, b⁆ = 0) (hc : ⁅y, c⁆ = 0) : R.cubicAnomaly ⁅x, y⁆ b c = 0 := by
  have hM : Commute (R.representationMatrix y)
      (R.representationMatrix b * R.representationMatrix c +
        R.representationMatrix c * R.representationMatrix b) :=
    ((R.commute_representationMatrix_of_lie_eq_zero hb).mul_right
      (R.commute_representationMatrix_of_lie_eq_zero hc)).add_right
      ((R.commute_representationMatrix_of_lie_eq_zero hc).mul_right
        (R.commute_representationMatrix_of_lie_eq_zero hb))
  rw [cubicAnomaly, representationMatrix_lie, Matrix.smul_mul, Matrix.trace_smul, sub_mul,
    Matrix.trace_sub, mul_assoc (R.representationMatrix y), Matrix.trace_mul_comm
      (R.representationMatrix y), mul_assoc, mul_assoc, hM.eq, sub_self, smul_zero]

/-!

## D. Mixed anomalies between simple ideals

A semisimple gauge algebra is a direct sum of simple ideals, such as the `su(4)`, `su(2)` and
`su(2)` of the Pati–Salam algebra. In Mathlib these simple ideals are the minimal non-zero
ideals, the atoms of the lattice of ideals; each is a simple Lie algebra by
`LieAlgebra.IsSemisimple.isSimple_of_isAtom`.

Distinct simple ideals commute, and each simple ideal is spanned by commutators of its own
elements. So, by `cubicAnomaly_lie_eq_zero`, a gauge boson of one simple ideal has no cubic
anomaly with two gauge bosons from other simple ideals.

-/

section Semisimple

variable [LieAlgebra.IsSemisimple ℝ L]

/-- In a semisimple gauge algebra, a gauge boson `a` of one simple ideal `I` has no cubic anomaly
  with gauge bosons `b` and `c` of simple ideals `J` and `K` that are both different from `I`. -/
lemma cubicAnomaly_eq_zero_of_ne (R : FermionRepresentation L n) {I J K : LieIdeal ℝ L}
    (hI : IsAtom I) (hJ : IsAtom J) (hK : IsAtom K) (hIJ : I ≠ J) (hIK : I ≠ K)
    {a b c : L} (ha : a ∈ I) (hb : b ∈ J) (hc : c ∈ K) : R.cubicAnomaly a b c = 0 := by
  have hcomm : ∀ {J' : LieIdeal ℝ L}, IsAtom J' → I ≠ J' → ∀ {y z : L}, y ∈ I → z ∈ J' →
      ⁅y, z⁆ = 0 := by
    intro J' hJ' hIJ' y z hy hz
    rw [← LieSubmodule.mem_bot (R := ℝ) (L := L),
      ← (LieAlgebra.IsSemisimple.sSupIndep_isAtom.pairwiseDisjoint hI hJ' hIJ').eq_bot]
    exact LieSubmodule.lie_le_inf I J' (LieSubmodule.lie_mem_lie hy hz)
  have ha' : a ∈ Submodule.span ℝ {m | ∃ x ∈ I, ∃ y ∈ I, ⁅x, y⁆ = m} := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span', lie_eq_self_of_isAtom_of_nonabelian I hI
      (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)]
    exact ha
  refine R.cubicAnomaly_eq_zero_of_mem_span ha' ?_
  rintro _ ⟨x, -, y, hy, rfl⟩
  exact R.cubicAnomaly_lie_eq_zero x (hcomm hJ hIJ hy hb) (hcomm hK hIK hy hc)

end Semisimple

end FermionRepresentation
