/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
/-!

# The four-momentum operator is self-adjoint

## i. Overview

An observable of quantum mechanics is a self-adjoint operator, not only a symmetric one. Here we
show that the four-momentum operator along any four-vector `a` is self-adjoint on the one-particle
Hilbert space. This is what makes the four-momentum an observable with a spectral decomposition.
It also matches Stone's theorem. The translations along `a` form a strongly continuous
one-parameter unitary group. Their generator must be self-adjoint.

The four-momentum operator is symmetric, so its adjoint extends it. The point is the converse.
Take a state `g` in the domain of the adjoint. Consider the difference between the adjoint
applied to `g` and the wave function of `g` multiplied by `⟪k, a⟫ₘ`. Cut it off to the
four-momenta `k` with `|⟪k, a⟫ₘ| ≤ r`, for a real bound `r`. This cut-off is in the domain of the
four-momentum operator. Its inner product with itself is zero, by the defining property of the
adjoint. So the adjoint applied to `g` is the wave function of `g` multiplied by `⟪k, a⟫ₘ` where
`|⟪k, a⟫ₘ| ≤ r`. Letting `r` grow, this holds everywhere. So `g` is already in the domain of the
four-momentum operator.

## ii. Key results

- `Lorentz.ISL2C.coeFn_adjoint_fourMomentumOperator_of_abs_le` : the adjoint multiplies the wave
  function by `⟪k, a⟫ₘ` where `|⟪k, a⟫ₘ|` is bounded.
- `Lorentz.ISL2C.coeFn_adjoint_fourMomentumOperator` : so the adjoint of the four-momentum operator
  also multiplies the wave function by `⟪k, a⟫ₘ`.
- `Lorentz.ISL2C.isSelfAdjoint_fourMomentumOperator` : the four-momentum operator is
  self-adjoint.

## iii. Table of contents

- A. The adjoint of the four-momentum operator
- B. Self-adjointness

## iv. References

* Wikipedia, Stone's theorem on one-parameter unitary groups, section Formal statement, the
  self-adjoint generator of a strongly continuous one-parameter unitary group.
  <https://en.wikipedia.org/wiki/Stone%27s_theorem_on_one-parameter_unitary_groups#Formal_statement>
  [ref: wikipedia_stone_theorem]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem). [ref: Reed1972]
* B. C. Hall, Quantum Theory for Mathematicians, Theorem 10.15 (Stone's theorem).
  [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 173 (announcement of Stone's theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/173>.
  [ref: stone_1930]
* Wikipedia, Self-adjoint operator, section Spectral theorem, subsection Multiplication operator
  form of the spectral theorem, multiplication by a real measurable function is self-adjoint on
  the functions it keeps square integrable.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open LorentzGroup MeasureTheory Filter
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The adjoint of the four-momentum operator

-/

/-- The adjoint of the four-momentum operator along the four-vector `a` multiplies the wave
function of a state `g` of its domain by `⟪k, a⟫ₘ`, at almost every four-momentum `k` with
`|⟪k, a⟫ₘ| ≤ r`. Here `r` is a real bound on the component `⟪k, a⟫ₘ`. -/
lemma coeFn_adjoint_fourMomentumOperator_of_abs_le (a : SpaceTime 3) (r : ℝ)
    (g : (fourMomentumOperator (E := E) μ a).adjoint.domain) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, |⟪(k : Vector 3), a⟫ₘ| ≤ r →
      ((fourMomentumOperator (E := E) μ a).adjoint g : Lp E 2 μ) k =
        (⟪(k : Vector 3), a⟫ₘ : ℂ) • (g : Lp E 2 μ) k := by
  set w := ((fourMomentumOperator (E := E) μ a).adjoint g : Lp E 2 μ)
  set S : Set (MulAction.orbit (restricted 3) q) := {k | |⟪(k : Vector 3), a⟫ₘ| ≤ r}
  have hS : MeasurableSet S := Vector.measurableSet_abs_minkowskiProduct_le a r
  have hm : MemLp (S.indicator fun k => w k - (⟪(k : Vector 3), a⟫ₘ : ℂ) • (g : Lp E 2 μ) k)
      2 μ := by
    rw [Set.indicator_sub]
    exact ((Lp.memLp w).indicator hS.nullMeasurableSet).sub
      (L2.memLp_indicator_abs_le_smul (Continuous.aestronglyMeasurable (by fun_prop)) hS
        (g : Lp E 2 μ))
  set x := hm.toLp _
  have hxk : (x : MulAction.orbit (restricted 3) q → E) =ᵐ[μ]
      S.indicator fun k => w k - (⟪(k : Vector 3), a⟫ₘ : ℂ) • (g : Lp E 2 μ) k :=
    hm.coeFn_toLp
  have hx : x ∈ (fourMomentumOperator (E := E) μ a).domain :=
    toLp_indicator_mem_domain_fourMomentumOperator μ a r hm
  have hxx := inner_self_eq_inner_sub_inner_fourMomentumOperator μ a S w g x hx hxk
  have hadj : inner ℂ w x = inner ℂ (g : Lp E 2 μ) (fourMomentumOperator μ a ⟨x, hx⟩) :=
    LinearPMap.adjoint_isFormalAdjoint (dense_domain_fourMomentumOperator (E := E) μ a) g ⟨x, hx⟩
  rw [hadj, sub_self, inner_self_eq_zero] at hxx
  have hx0 : (x : MulAction.orbit (restricted 3) q → E) =ᵐ[μ] 0 := by
    rw [hxx]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hxk, hx0] with k h1 h2 hk
  rw [← sub_eq_zero, ← Set.indicator_of_mem (s := S) hk
    (fun k => w k - (⟪(k : Vector 3), a⟫ₘ : ℂ) • (g : Lp E 2 μ) k), ← h1, h2, Pi.zero_apply]

/-- The adjoint of the four-momentum operator along the four-vector `a` multiplies the wave
function of a state `g` of its domain by `⟪k, a⟫ₘ`, at almost every four-momentum `k`. -/
lemma coeFn_adjoint_fourMomentumOperator (a : SpaceTime 3)
    (g : (fourMomentumOperator (E := E) μ a).adjoint.domain) :
    ((fourMomentumOperator (E := E) μ a).adjoint g : Lp E 2 μ) =ᵐ[μ]
      fun k : MulAction.orbit (restricted 3) q =>
        (⟪(k : Vector 3), a⟫ₘ : ℂ) • (g : Lp E 2 μ) k := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => coeFn_adjoint_fourMomentumOperator_of_abs_le μ a n g]
    with k hk
  exact hk ⌈|⟪(k : Vector 3), a⟫ₘ|⌉₊ (Nat.le_ceil _)

/-!

## B. Self-adjointness

-/

/-- The four-momentum operator along the four-vector `a` is self-adjoint. So the component of the
four-momentum along `a` is an observable of the one-particle system. -/
lemma isSelfAdjoint_fourMomentumOperator (a : SpaceTime 3) :
    IsSelfAdjoint (fourMomentumOperator (E := E) μ a) := by
  have h : (fourMomentumOperator (E := E) μ a).adjoint ≤ fourMomentumOperator μ a :=
    ⟨fun g hg => ?_, fun g f hgf => ?_⟩
  · exact LinearPMap.isSelfAdjoint_def.2 (le_antisymm h
      ((isFormalAdjoint_fourMomentumOperator μ a).le_adjoint
        (dense_domain_fourMomentumOperator μ a)))
  · exact (Lp.memLp _).ae_eq (coeFn_adjoint_fourMomentumOperator μ a ⟨g, hg⟩)
  · refine Lp.ext ((coeFn_adjoint_fourMomentumOperator μ a g).trans ?_)
    rw [hgf]
    exact (coeFn_fourMomentumOperator μ a f).symm

end Lorentz.ISL2C
