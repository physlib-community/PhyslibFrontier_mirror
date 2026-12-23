/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.SL2C.CayleyKlein
/-!

# Left-handed Weyl spinors under rotations

## i. Overview

Physlib's `Fermion.LeftHandedWeyl` is the two-dimensional space of left-handed Weyl spinors. The
group `SL(2, ℂ)` acts on it by `Fermion.LeftHandedWeyl.rep`, and Physlib proves this action
irreducible. Here we prove the stronger statement that the rotations alone act irreducibly. The
rotations lift to the matrices of `SL(2, ℂ)` that are unitary, which form `SU(2)`. Restricted to
them, the left-handed Weyl spinors are the two spin states of a particle of spin one-half: no
subspace other than zero and the whole space is mapped to itself by every rotation.

Two rotations by the angle `π` suffice. Both are Physlib's Cayley–Klein elements
`Lorentz.SL2C.cayleyKlein`. The one about the z axis, `cayleyKlein I 0`, is `!![I, 0; 0, -I]`. It
multiplies the spin-up and spin-down states by different phases, so an invariant subspace
containing a nonzero spinor contains one of these states. The one about the y axis,
`cayleyKlein 0 (-1)`, is `!![0, 1; -1, 0]`, which is Physlib's spinor metric `Fermion.metricRaw`.
It exchanges spin up and spin down, so the subspace contains both.

This is used for the spin of a massive particle: the little group of its rest momentum in
`SL(2, ℂ)` is `SU(2)`.

## ii. Key results

- `Fermion.LeftHandedWeyl.rep_cayleyKlein_I_zero_apply_basis_zero` and `_one` : the rotation by
  `π` about the z axis multiplies spin up by `I` and spin down by `-I`.
- `Fermion.LeftHandedWeyl.rep_cayleyKlein_zero_neg_one_apply_basis_zero` and `_one` : the rotation
  by `π` about the y axis exchanges spin up and spin down, up to sign.
- `Fermion.LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem` : a
  subspace of left-handed Weyl spinors mapped to itself by every rotation is zero or everything.

## iii. Table of contents

- A. Rotations by `π`
- B. Irreducibility under rotations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Fermion

namespace LeftHandedWeyl

open MatrixGroups Complex Lorentz.SL2C

/-!

## A. Rotations by `π`

-/

/-- The lift `cayleyKlein I 0` of the rotation by `π` about the z axis multiplies the spin-up
basis spinor by the phase `I`. -/
lemma rep_cayleyKlein_I_zero_apply_basis_zero :
    rep (cayleyKlein I 0 (by simp)) (basis 0) = I • basis 0 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein I 0` of the rotation by `π` about the z axis multiplies the spin-down
basis spinor by the phase `-I`. -/
lemma rep_cayleyKlein_I_zero_apply_basis_one :
    rep (cayleyKlein I 0 (by simp)) (basis 1) = (-I) • basis 1 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein 0 (-1)` of the rotation by `π` about the y axis turns the spin-up basis
spinor into minus the spin-down one. -/
lemma rep_cayleyKlein_zero_neg_one_apply_basis_zero :
    rep (cayleyKlein 0 (-1) (by simp)) (basis 0) = -basis 1 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-- The lift `cayleyKlein 0 (-1)` of the rotation by `π` about the y axis turns the spin-down
basis spinor into the spin-up one. -/
lemma rep_cayleyKlein_zero_neg_one_apply_basis_one :
    rep (cayleyKlein 0 (-1) (by simp)) (basis 1) = basis 0 := by
  simp [rep_apply_basis, coe_cayleyKlein, Fin.sum_univ_two]

/-!

## B. Irreducibility under rotations

-/

/-- A subspace of left-handed Weyl spinors that every rotation maps to itself is zero or the
whole space. Here the rotations act through the `SL(2, ℂ)` matrices lying in `SU(2)`, so the
spinors are the two spin states of a particle of spin one-half. -/
lemma eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem
    (P : Submodule ℂ LeftHandedWeyl)
    (h : ∀ M : SL(2,ℂ), M.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → ∀ ψ ∈ P, rep M ψ ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  refine (eq_or_ne P ⊥).imp_right fun hP => ?_
  obtain ⟨ψ, hψP, hψ⟩ := (Submodule.ne_bot_iff P).mp hP
  have hR (a b : ℂ) (hab : normSq a + normSq b = 1) : ∀ φ ∈ P, rep (cayleyKlein a b hab) φ ∈ P :=
    h _ (cayleyKlein_mem_specialUnitaryGroup a b hab)
  have hsum : ψ = ψ.1 0 • basis 0 + ψ.1 1 • basis 1 := by
    simpa [Fin.sum_univ_two] using eq_sum_basis ψ
  have hz : ψ - I • rep (cayleyKlein I 0 (by simp)) ψ = (2 * ψ.1 0) • basis 0 ∧
      ψ + I • rep (cayleyKlein I 0 (by simp)) ψ = (2 * ψ.1 1) • basis 1 := by
    constructor <;>
    · conv_lhs => rw [hsum]
      simp only [map_add, map_smul, rep_cayleyKlein_I_zero_apply_basis_zero,
        rep_cayleyKlein_I_zero_apply_basis_one]
      match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring
  obtain ⟨i, hi⟩ : ∃ i, ψ.1 i ≠ 0 := by
    by_contra! h0
    exact hψ (by rw [hsum, h0, h0, zero_smul, zero_smul, add_zero])
  have hb : basis 0 ∈ P ∧ basis 1 ∈ P := by
    fin_cases i
    · have h0 : basis 0 ∈ P := (P.smul_mem_iff (by simpa using hi)).mp
        (hz.1 ▸ P.sub_mem hψP (P.smul_mem I (hR _ _ _ ψ hψP)))
      exact ⟨h0, by
        simpa [rep_cayleyKlein_zero_neg_one_apply_basis_zero] using hR 0 (-1) (by simp) _ h0⟩
    · have h1 : basis 1 ∈ P := (P.smul_mem_iff (by simpa using hi)).mp
        (hz.2 ▸ P.add_mem hψP (P.smul_mem I (hR _ _ _ ψ hψP)))
      exact ⟨by
        simpa [rep_cayleyKlein_zero_neg_one_apply_basis_one] using hR 0 (-1) (by simp) _ h1, h1⟩
  refine Submodule.eq_top_iff'.mpr fun φ => ?_
  rw [eq_sum_basis φ, Fin.sum_univ_two]
  exact P.add_mem (P.smul_mem _ hb.1) (P.smul_mem _ hb.2)

end LeftHandedWeyl

end Fermion
