/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochPhase
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.IsReciprocalBasis
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Algebra.Group.Quotient

/-!

# Bloch phases modulo the reciprocal lattice

## i. Overview

Crystal momentum in wave vector units is a point of the quotient of wave vector space by
the reciprocal lattice. This identifies wave vectors on opposite faces of the first
Brillouin zone that differ by a reciprocal lattice vector. A Bloch phase for each primitive
translation suffices to distinguish points of the quotient.

## ii. Key results

- `Crystal.Embedding.blochPhaseQuotient` : Bloch phases as functions of crystal momentum.
- `Crystal.Embedding.injective_blochPhaseQuotient` : distinct crystal momenta have different
  Bloch phases.
- `Crystal.Embedding.continuous_blochPhaseQuotient_apply` : continuity for each translation.

## iii. Table of contents

- A. Crystal momentum and translations
- B. Addition of crystal momenta
- C. Primitive translations

## iv. References

* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 8 (Bloch's theorem).
  [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-! ## A. Crystal momentum and translations -/

/-- The translation phases of a Bloch wave specified by its crystal momentum in wave vector
units. The quotient identifies wave vectors differing by a reciprocal lattice vector. -/
noncomputable def blochPhaseQuotient (p : E ⧸ R.reciprocalLattice) : AddChar G Circle :=
  Quotient.liftOn' p R.blochPhase fun _ _ h =>
    R.blochPhase_eq_blochPhase_iff.mpr (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound' h))

/-- Every representative of a crystal momentum gives the same Bloch phases. -/
@[simp] lemma blochPhaseQuotient_mk (k : E) : R.blochPhaseQuotient k = R.blochPhase k := rfl

/-- Distinct crystal momenta have different Bloch phases. -/
lemma injective_blochPhaseQuotient : Function.Injective R.blochPhaseQuotient := by
  intro p q
  induction p using QuotientAddGroup.induction_on with | _ k =>
  induction q using QuotientAddGroup.induction_on with | _ l =>
  rw [blochPhaseQuotient_mk, blochPhaseQuotient_mk, blochPhase_eq_blochPhase_iff,
    QuotientAddGroup.eq_iff_sub_mem]
  exact id

/-- The Bloch phase for each translation is continuous in crystal momentum. -/
lemma continuous_blochPhaseQuotient_apply (a : G) :
    Continuous fun p => R.blochPhaseQuotient p a :=
  (QuotientAddGroup.isQuotientMap_mk R.reciprocalLattice).continuous_iff.mpr
    (R.continuous_blochPhase_apply a)

/-! ## B. Addition of crystal momenta -/

/-- The Bloch phases at zero crystal momentum are all unity. -/
@[simp] lemma blochPhaseQuotient_zero : R.blochPhaseQuotient 0 = 1 := R.blochPhase_zero

/-- Adding crystal momenta multiplies their Bloch phases. -/
lemma blochPhaseQuotient_add (p q : E ⧸ R.reciprocalLattice) :
    R.blochPhaseQuotient (p + q) = R.blochPhaseQuotient p * R.blochPhaseQuotient q := by
  induction p using QuotientAddGroup.induction_on with | _ k =>
  induction q using QuotientAddGroup.induction_on with | _ l =>
  exact R.blochPhase_add k l

/-- Reversing crystal momentum inverts the Bloch phases. -/
lemma blochPhaseQuotient_neg (p : E ⧸ R.reciprocalLattice) :
    R.blochPhaseQuotient (-p) = (R.blochPhaseQuotient p)⁻¹ := by
  induction p using QuotientAddGroup.induction_on with | _ k => exact R.blochPhase_neg k

/-! ## C. Primitive translations -/

/-- The phases of the primitive translations determine the crystal momentum uniquely. -/
lemma injective_blochPhaseQuotient_basis {ι : Type*} (B : Module.Basis ι ℤ G) :
    Function.Injective fun p i => R.blochPhaseQuotient p (B i) := by
  intro p q
  induction p using QuotientAddGroup.induction_on with | _ k =>
  induction q using QuotientAddGroup.induction_on with | _ l =>
  intro h
  exact R.injective_blochPhaseQuotient ((R.blochPhase_eq_blochPhase_iff_of_basis B).mpr
    (congrFun h))

open scoped Real RealInnerProductSpace

variable {R} {ι : Type*} [Fintype ι] {B : Module.Basis ι ℤ G} {b : ι → E}

/-- The coefficients of a wave vector in reciprocal primitive vectors give the primitive
translation phases in turns. -/
lemma IsReciprocalBasis.blochPhaseQuotient_sum_smul (hb : R.IsReciprocalBasis B b)
    (x : ι → ℝ) (j : ι) :
    R.blochPhaseQuotient (∑ i, x i • b i : E) (B j) = Circle.exp (x j * (2 * π)) := by
  classical
  rw [blochPhaseQuotient_mk]
  simp [blochPhase_apply, sum_inner, real_inner_smul_left, isReciprocalBasis_iff.1 hb]

/-- Any choice of phases for the primitive translations occurs at some crystal momentum. -/
lemma IsReciprocalBasis.surjective_blochPhaseQuotient_basis (hb : R.IsReciprocalBasis B b) :
    Function.Surjective fun p i => R.blochPhaseQuotient p (B i) := by
  intro z
  refine ⟨↑(∑ i, ((z i : ℂ).arg / (2 * π)) • b i : E), ?_⟩
  funext j
  exact (hb.blochPhaseQuotient_sum_smul (fun i => (z i : ℂ).arg / (2 * π)) j).trans
    (by rw [div_mul_cancel₀ _ (by positivity), Circle.exp_arg])

end Physlib.CondensedMatter.Crystal.Embedding
