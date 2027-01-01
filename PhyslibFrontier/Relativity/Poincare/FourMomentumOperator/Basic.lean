/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
/-!

# The four-momentum operator on the one-particle Hilbert space

## i. Overview

A one-particle state is a square-integrable wave function on a momentum orbit. On such a state
the four-momentum acts by multiplication. Its component along a fixed four-vector `a` multiplies
the wave function at the four-momentum `k` by `⟪k, a⟫ₘ`. The result need not be square integrable,
since the four-momenta on an orbit are unbounded. So the four-momentum operator is only defined on
the states for which the product stays square integrable. This is its domain. It is an unbounded
operator, a Mathlib `LinearPMap`. Its domain is dense. To see this, cut off a state to the
four-momenta `k` with `|⟪k, a⟫ₘ| ≤ n`, for a natural number `n`. This cut-off is in the domain. As
`n` grows, the cut-offs tend to the state. Every state whose wave function vanishes beyond some
Euclidean norm of the four-momentum is in the domain of every component, and stays within that
bound.

The four-momentum operator is linear in the four-vector `a` on the states where the operators are
defined. So the four operators along the basis vectors determine all the others. In particular
the operator along `-a` is minus the operator along `a`. The operator along the zero four-vector
is zero on every state. The components of the four-momentum commute with each other, since each
multiplies the wave function by a number.

The four-momentum operator is symmetric. Its expectation values are real. It is even
self-adjoint, as shown in `SelfAdjoint.lean`, so it is an observable. Section C also gives an
inner-product identity used in that proof. Take a state for which the four-momentum operator can
be applied twice. On it, the square of the four-momentum is the
constant `⟪q, q⟫ₘ` of the orbit of the reference momentum `q`. This is the mass-shell condition as
an operator identity. On a massive orbit this constant is the square of the product of the mass and
the speed of light. The square of the four-momentum is the first Casimir operator of the Poincaré
group. On states of bounded four-momentum it holds with no conditions on domains.

The four-momentum operator is the generator of the translations. Translate a state by `t • a`. The
derivative in `t` is `I / ℏ` times the four-momentum operator along `a` applied to the translated
state. Here `t` is a real
parameter, `I` the imaginary unit and `ℏ` the reduced Planck constant. A Poincaré transformation
moves the domain of the operator along `a` to that of the operator along the Lorentz-transformed
four-vector. The four-momentum is a four-vector operator. Applied to a transformed state, the
four-momentum operator along the Lorentz-transformed four-vector gives the transform of the operator
along `a` applied to the original state. In particular, translations commute with the
four-momentum.

## ii. Key results

- `Lorentz.ISL2C.fourMomentumOperator` : the four-momentum operator along a four-vector.
- `Lorentz.ISL2C.mem_domain_fourMomentumOperator_iff` : its domain.
- `Lorentz.ISL2C.coeFn_fourMomentumOperator` : it multiplies the wave function by `⟪k, a⟫ₘ`.
- `Lorentz.ISL2C.mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs` : states vanishing
  where `⟪k, a⟫ₘ` is large are in the domain.
- `Lorentz.ISL2C.toLp_indicator_mem_domain_fourMomentumOperator` : so are the cut-offs of wave
  functions to the four-momenta `k` with `|⟪k, a⟫ₘ| ≤ r`, for a real bound `r`.
- `Lorentz.ISL2C.dense_domain_fourMomentumOperator` : the domain is dense.
- `Lorentz.ISL2C.mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm` : every state of
  bounded four-momentum is in the domain.
- `Lorentz.ISL2C.fourMomentumOperator_ae_eq_zero_of_lt_norm` : the operator keeps such a state
  bounded.
- `Lorentz.ISL2C.fourMomentumOperator_add` : it is additive in the four-vector.
- `Lorentz.ISL2C.fourMomentumOperator_smul` : it is homogeneous in the four-vector.
- `Lorentz.ISL2C.fourMomentumOperator_neg` : reversing the four-vector reverses the operator.
- `Lorentz.ISL2C.fourMomentumOperator_zero` : along the zero four-vector it is zero.
- `Lorentz.ISL2C.fourMomentumOperator_fourMomentumOperator_comm` : the components of the
  four-momentum commute.
- `Lorentz.ISL2C.isFormalAdjoint_fourMomentumOperator` : it is symmetric.
- `Lorentz.ISL2C.inner_self_eq_inner_sub_inner_fourMomentumOperator` : a state `x` with wave
  function `w k - ⟪k, a⟫ₘ • g k` on a set `S` and zero outside it has `inner ℂ x x` equal to
  `inner ℂ w x` minus the inner product of `g` with the operator applied to `x`.
- `Lorentz.ISL2C.sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator` : the square
  of the four-momentum is the constant `⟪q, q⟫ₘ` of the orbit.
- `sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator_of_ae_eq_zero_of_lt_norm`
  (in `Lorentz.ISL2C`) : the square of the four-momentum on states of bounded four-momentum.
- `Lorentz.ISL2C.hasDerivAt_inducedUnitaryRepresentation_ofTranslation_fourMomentumOperator` :
  the four-momentum generates the translations.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_mem_domain_fourMomentumOperator` : Poincaré
  transformations move the domains along the Lorentz transformation.
- `Lorentz.ISL2C.fourMomentumOperator_inducedUnitaryRepresentation` : the four-momentum is a
  four-vector operator.
- `Lorentz.ISL2C.fourMomentumOperator_inducedUnitaryRepresentation_ofTranslation` : translations
  commute with the four-momentum.

## iii. Table of contents

- A. The four-momentum operator
- B. Linearity in the four-vector and commuting components
- C. Symmetry and the mass shell
- D. The generator of translations
- E. Poincaré covariance

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, the translation generators on momentum eigenstates, finite translations
  `exp(-i P^μ a_μ)`, and a Lorentz transformation turning an eigenvector of momentum `p` into one
  of momentum `Λ p`. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>.
  [ref: bekaert2006_poincare]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, equation (5), the quadratic Casimir operator `P^μ P_μ`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Stone's theorem on one-parameter unitary groups, section Formal statement, strongly
  continuous one-parameter unitary groups and their generators.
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

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory Filter Topology
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The four-momentum operator

-/

/-- The four-momentum operator along the four-vector `a` on the one-particle Hilbert space. The
states are the square-integrable wave functions on the orbit of the reference momentum `q`, for
the measure `μ`. The operator multiplies the wave function at each four-momentum `k` by
`⟪k, a⟫ₘ`. Its domain is the states for which this product is still square integrable. -/
def fourMomentumOperator (a : SpaceTime 3) : Lp E 2 μ →ₗ.[ℂ] Lp E 2 μ where
  domain :=
    { carrier := {f | MemLp (fun k : MulAction.orbit (restricted 3) q =>
        (⟪(k : Vector 3), a⟫ₘ : ℂ) • f k) 2 μ}
      add_mem' {f g} hf hg := by
        refine (hf.add hg).ae_eq ?_
        filter_upwards [Lp.coeFn_add f g] with k hk
        rw [Pi.add_apply, hk, Pi.add_apply, smul_add]
      zero_mem' := by
        refine (MemLp.zero (ε := E)).ae_eq ?_
        filter_upwards [Lp.coeFn_zero E 2 μ] with k hk
        exact (smul_eq_zero_of_right _ hk).symm
      smul_mem' c f hf := by
        refine (hf.const_smul c).ae_eq ?_
        filter_upwards [Lp.coeFn_smul c f] with k hk
        rw [Pi.smul_apply, hk, Pi.smul_apply, smul_comm] }
  toFun :=
    { toFun f := MemLp.toLp _ (f.2 : MemLp (fun k : MulAction.orbit (restricted 3) q =>
        (⟪(k : Vector 3), a⟫ₘ : ℂ) • (f : Lp E 2 μ) k) 2 μ)
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (f : Lp E 2 μ) g] with k hk
        rw [Submodule.coe_add, hk, Pi.add_apply, Pi.add_apply, smul_add]
      map_smul' c f := by
        rw [RingHom.id_apply]
        refine (MemLp.toLp_congr _ (MemLp.const_smul (f.2 : MemLp
          (fun k : MulAction.orbit (restricted 3) q =>
            (⟪(k : Vector 3), a⟫ₘ : ℂ) • (f : Lp E 2 μ) k) 2 μ) c) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [Lp.coeFn_smul c (f : Lp E 2 μ)] with k hk
        rw [Submodule.coe_smul, hk, Pi.smul_apply, Pi.smul_apply, smul_comm] }

/-- A state `f` is in the domain of the four-momentum operator along the four-vector `a` exactly
when its wave function, multiplied by `⟪k, a⟫ₘ` at each four-momentum `k`, is square
integrable. -/
lemma mem_domain_fourMomentumOperator_iff (a : SpaceTime 3) (f : Lp E 2 μ) :
    f ∈ (fourMomentumOperator μ a).domain ↔
      MemLp (fun k : MulAction.orbit (restricted 3) q =>
        (⟪(k : Vector 3), a⟫ₘ : ℂ) • f k) 2 μ := Iff.rfl

/-- The four-momentum operator along the four-vector `a` sends a state `f` of its domain to the
state whose wave function at each four-momentum `k` is that of `f` multiplied by `⟪k, a⟫ₘ`. -/
lemma fourMomentumOperator_apply (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumOperator μ a f =
      ((mem_domain_fourMomentumOperator_iff μ a f).1 f.2).toLp _ := rfl

/-- At almost every four-momentum `k`, the four-momentum operator along the four-vector `a`
multiplies the wave function of a state `f` of its domain by `⟪k, a⟫ₘ`. -/
lemma coeFn_fourMomentumOperator (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumOperator μ a f =ᵐ[μ]
      fun k => (⟪(k : Vector 3), a⟫ₘ : ℂ) • (f : Lp E 2 μ) k :=
  MemLp.coeFn_toLp ((mem_domain_fourMomentumOperator_iff μ a (f : Lp E 2 μ)).1 f.2)

/-- A state `f` whose wave function vanishes at almost every four-momentum `k` with
`r < |⟪k, a⟫ₘ|` is in the domain of the four-momentum operator along the four-vector `a`. Here `r`
is a real bound on the component `⟪k, a⟫ₘ`. -/
lemma mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs (a : SpaceTime 3) (r : ℝ)
    (f : Lp E 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < |⟪(k : Vector 3), a⟫ₘ| → f k = 0) :
    f ∈ (fourMomentumOperator μ a).domain := by
  refine (L2.memLp_indicator_abs_le_smul (𝕜 := ℂ) (Continuous.aestronglyMeasurable
    (by fun_prop)) (Vector.measurableSet_abs_minkowskiProduct_le a r) f).ae_eq ?_
  filter_upwards [hf] with k hk
  by_cases h : |⟪(k : Vector 3), a⟫ₘ| ≤ r
  · rw [Set.indicator_of_mem h, RCLike.ofReal_eq_complex_ofReal]
  · rw [Set.indicator_of_notMem h, hk (not_le.1 h), smul_zero]

/-- The cut-off of a wave function `F` to the four-momenta `k` with `|⟪k, a⟫ₘ| ≤ r`, when square
integrable, is in the domain of the four-momentum operator along the four-vector `a`. Here `r` is
a real bound on the component `⟪k, a⟫ₘ`. -/
lemma toLp_indicator_mem_domain_fourMomentumOperator (a : SpaceTime 3) (r : ℝ)
    {F : MulAction.orbit (restricted 3) q → E}
    (hF : MemLp ({k : MulAction.orbit (restricted 3) q | |⟪(k : Vector 3), a⟫ₘ| ≤ r}.indicator F)
      2 μ) :
    hF.toLp _ ∈ (fourMomentumOperator μ a).domain :=
  mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs μ a r _ (by
    filter_upwards [hF.coeFn_toLp] with k hk hlt
    rw [hk, Set.indicator_of_notMem (not_le.2 hlt)])

/-- The domain of the four-momentum operator along the four-vector `a` is dense in the
one-particle Hilbert space. -/
lemma dense_domain_fourMomentumOperator (a : SpaceTime 3) :
    Dense ((fourMomentumOperator (E := E) μ a).domain : Set (Lp E 2 μ)) := fun f =>
  mem_closure_of_tendsto (L2.tendsto_toLp_indicator
    (fun n : ℕ => Vector.measurableSet_abs_minkowskiProduct_le a n)
    (ae_of_all _ fun k => (eventually_ge_atTop ⌈|⟪(k : Vector 3), a⟫ₘ|⌉₊).mono
      fun _ hn => (Nat.le_ceil _).trans (Nat.cast_le.2 hn)) f)
    (Eventually.of_forall fun n => toLp_indicator_mem_domain_fourMomentumOperator μ a n _)

/-- Every state of bounded four-momentum is in the domain of the four-momentum operator along any
four-vector. -/
lemma mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm (a : SpaceTime 3) (r : ℝ)
    (f : Lp E 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < ‖(k : Vector 3)‖ → f k = 0) :
    f ∈ (fourMomentumOperator μ a).domain := by
  refine mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs μ a (r * ‖a‖) f ?_
  filter_upwards [hf] with k hk hlt
  refine hk (lt_of_mul_lt_mul_right ?_ (norm_nonneg a))
  exact hlt.trans_le (Vector.abs_minkowskiProduct_le_norm_mul_norm _ _)

/-- The four-momentum operator keeps a state of bounded four-momentum within the same bound. -/
lemma fourMomentumOperator_ae_eq_zero_of_lt_norm (a : SpaceTime 3) (r : ℝ) (f : Lp E 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < ‖(k : Vector 3)‖ → f k = 0) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < ‖(k : Vector 3)‖ →
      fourMomentumOperator μ a
        ⟨f, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ a r f hf⟩ k = 0 := by
  filter_upwards [hf, coeFn_fourMomentumOperator μ a
    ⟨f, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ a r f hf⟩] with k hk hP hlt
  rw [hP, hk hlt, smul_zero]

/-!

## B. Linearity in the four-vector and commuting components

-/

/-- A state `f` in the domains of the four-momentum operators along the four-vectors `a` and `b`
is in the domain of the operator along `a + b`. -/
lemma mem_domain_fourMomentumOperator_add {a b : SpaceTime 3} {f : Lp E 2 μ}
    (ha : f ∈ (fourMomentumOperator μ a).domain) (hb : f ∈ (fourMomentumOperator μ b).domain) :
    f ∈ (fourMomentumOperator μ (a + b)).domain :=
  (((mem_domain_fourMomentumOperator_iff μ a f).1 ha).add
    ((mem_domain_fourMomentumOperator_iff μ b f).1 hb)).ae_eq (ae_of_all _ fun k => by
      beta_reduce
      rw [Pi.add_apply, map_add, Complex.ofReal_add, add_smul])

/-- The four-momentum operator is additive in the four-vector. On a state `f` in the domains of
the operators along the four-vectors `a` and `b`, the operator along `a + b` is the sum of the
operators along `a` and along `b`. -/
lemma fourMomentumOperator_add {a b : SpaceTime 3} (f : Lp E 2 μ)
    (ha : f ∈ (fourMomentumOperator μ a).domain) (hb : f ∈ (fourMomentumOperator μ b).domain) :
    fourMomentumOperator μ (a + b) ⟨f, mem_domain_fourMomentumOperator_add μ ha hb⟩ =
      fourMomentumOperator μ a ⟨f, ha⟩ + fourMomentumOperator μ b ⟨f, hb⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ (a + b)
      ⟨f, mem_domain_fourMomentumOperator_add μ ha hb⟩,
    Lp.coeFn_add (fourMomentumOperator μ a ⟨f, ha⟩) (fourMomentumOperator μ b ⟨f, hb⟩),
    coeFn_fourMomentumOperator μ a ⟨f, ha⟩, coeFn_fourMomentumOperator μ b ⟨f, hb⟩]
    with k h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, map_add, Complex.ofReal_add, add_smul]

/-- A state `f` in the domain of the four-momentum operator along the four-vector `a` is in the
domain of the operator along `r • a`, for every real number `r`. -/
lemma mem_domain_fourMomentumOperator_smul {a : SpaceTime 3} (r : ℝ) {f : Lp E 2 μ}
    (ha : f ∈ (fourMomentumOperator μ a).domain) :
    f ∈ (fourMomentumOperator μ (r • a)).domain :=
  (((mem_domain_fourMomentumOperator_iff μ a f).1 ha).const_smul (r : ℂ)).ae_eq
    (ae_of_all _ fun k => by
      beta_reduce
      rw [Pi.smul_apply, smul_smul, map_smul, smul_eq_mul, Complex.ofReal_mul])

/-- The four-momentum operator is homogeneous in the four-vector. On a state `f` in the domain of
the operator along the four-vector `a`, the operator along `r • a` is `r` times the operator along
`a`, for every real number `r`. -/
lemma fourMomentumOperator_smul {a : SpaceTime 3} (r : ℝ) (f : Lp E 2 μ)
    (ha : f ∈ (fourMomentumOperator μ a).domain) :
    fourMomentumOperator μ (r • a) ⟨f, mem_domain_fourMomentumOperator_smul μ r ha⟩ =
      (r : ℂ) • fourMomentumOperator μ a ⟨f, ha⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ (r • a)
      ⟨f, mem_domain_fourMomentumOperator_smul μ r ha⟩,
    Lp.coeFn_smul (r : ℂ) (fourMomentumOperator μ a ⟨f, ha⟩),
    coeFn_fourMomentumOperator μ a ⟨f, ha⟩] with k h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_smul, map_smul, smul_eq_mul, Complex.ofReal_mul]

/-- A state `f` is in the domain of the four-momentum operator along the reversed four-vector `-a`
exactly when it is in the domain of the operator along `a`. -/
lemma mem_domain_fourMomentumOperator_neg_iff {a : SpaceTime 3} {f : Lp E 2 μ} :
    f ∈ (fourMomentumOperator μ (-a)).domain ↔ f ∈ (fourMomentumOperator μ a).domain := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := mem_domain_fourMomentumOperator_smul μ (-1) h
    rwa [neg_one_smul, neg_neg] at h'
  · have h' := mem_domain_fourMomentumOperator_smul μ (-1) h
    rwa [neg_one_smul] at h'

/-- Reversing the four-vector reverses the four-momentum operator. On a state `f` in the domain of
the operator along the four-vector `a`, the operator along `-a` is minus the operator along `a`. -/
lemma fourMomentumOperator_neg {a : SpaceTime 3} (f : Lp E 2 μ)
    (ha : f ∈ (fourMomentumOperator μ a).domain) :
    fourMomentumOperator μ (-a) ⟨f, (mem_domain_fourMomentumOperator_neg_iff μ).2 ha⟩ =
      -fourMomentumOperator μ a ⟨f, ha⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ (-a)
      ⟨f, (mem_domain_fourMomentumOperator_neg_iff μ).2 ha⟩,
    Lp.coeFn_neg (fourMomentumOperator μ a ⟨f, ha⟩),
    coeFn_fourMomentumOperator μ a ⟨f, ha⟩] with k h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, map_neg, Complex.ofReal_neg, neg_smul]

/-- Every state is in the domain of the four-momentum operator along the zero four-vector. -/
lemma mem_domain_fourMomentumOperator_zero (f : Lp E 2 μ) :
    f ∈ (fourMomentumOperator μ 0).domain :=
  (MemLp.zero (ε := E)).ae_eq (ae_of_all _ fun k => by
    beta_reduce
    rw [map_zero, Complex.ofReal_zero, zero_smul, Pi.zero_apply])

/-- The four-momentum operator along the zero four-vector sends every state to zero. -/
lemma fourMomentumOperator_zero (f : (fourMomentumOperator (E := E) μ 0).domain) :
    fourMomentumOperator μ 0 f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ 0 f, Lp.coeFn_zero E 2 μ] with k h1 h2
  rw [h1, h2, map_zero, Complex.ofReal_zero, zero_smul, Pi.zero_apply]

/-- The components of the four-momentum commute. Take a state `f` in the domains of the
four-momentum operators along the four-vectors `a` and `b`. Suppose each operator applied to `f`
is in the domain of the other. Then the operator along `b` applied after the one along `a` gives
the same state as the operator along `a` applied after the one along `b`. -/
lemma fourMomentumOperator_fourMomentumOperator_comm {a b : SpaceTime 3} (f : Lp E 2 μ)
    (ha : f ∈ (fourMomentumOperator μ a).domain) (hb : f ∈ (fourMomentumOperator μ b).domain)
    (hab : fourMomentumOperator μ a ⟨f, ha⟩ ∈ (fourMomentumOperator μ b).domain)
    (hba : fourMomentumOperator μ b ⟨f, hb⟩ ∈ (fourMomentumOperator μ a).domain) :
    fourMomentumOperator μ b ⟨_, hab⟩ = fourMomentumOperator μ a ⟨_, hba⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ b ⟨_, hab⟩,
    coeFn_fourMomentumOperator μ a ⟨_, hba⟩, coeFn_fourMomentumOperator μ a ⟨f, ha⟩,
    coeFn_fourMomentumOperator μ b ⟨f, hb⟩] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

/-!

## C. Symmetry and the mass shell

-/

/-- The four-momentum operator along the four-vector `a` is symmetric. For any two states `f`,
`f'` in its domain, the inner product of the operator applied to `f` with `f'` equals the inner
product of `f` with the operator applied to `f'`. So its expectation values are real. -/
lemma isFormalAdjoint_fourMomentumOperator (a : SpaceTime 3) :
    (fourMomentumOperator (E := E) μ a).IsFormalAdjoint (fourMomentumOperator μ a) := by
  intro f f'
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourMomentumOperator μ a f, coeFn_fourMomentumOperator μ a f']
    with k hk hk'
  rw [hk, hk', inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Take two states `w` and `g`. Let `x` be a state in the domain of the four-momentum operator
along the four-vector `a`. Its wave function is `w k - ⟪k, a⟫ₘ • g k` on the set `S` of
four-momenta `k` and zero outside it. Then `inner ℂ x x` is `inner ℂ w x` minus the inner product
of `g` with the operator applied to `x`. -/
lemma inner_self_eq_inner_sub_inner_fourMomentumOperator (a : SpaceTime 3)
    (S : Set (MulAction.orbit (restricted 3) q)) (w g x : Lp E 2 μ)
    (hx : x ∈ (fourMomentumOperator μ a).domain)
    (hxS : x =ᵐ[μ] S.indicator fun k => w k - (⟪(k : Vector 3), a⟫ₘ : ℂ) • g k) :
    inner ℂ x x = inner ℂ w x - inner ℂ g (fourMomentumOperator μ a ⟨x, hx⟩) := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hxS, coeFn_fourMomentumOperator μ a ⟨x, hx⟩] with k h1 h2
  rw [h2, h1]
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk, inner_sub_left, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hk, inner_zero_left, inner_zero_right, smul_zero,
      inner_zero_right, sub_zero]

/-- The square of the four-momentum is the constant `⟪q, q⟫ₘ` of the orbit of the reference
momentum `q`. Here the state `f` is in the domain of the four-momentum operator along each basis
vector `Vector.basis ν`. That operator applied to `f` is again in its domain, so it can be applied
twice. On a massive orbit, `⟪q, q⟫ₘ` is the square of the product of the mass and the speed of
light. -/
lemma sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator (f : Lp E 2 μ)
    (hf : ∀ ν, f ∈ (fourMomentumOperator μ (Vector.basis ν)).domain)
    (hf' : ∀ ν, fourMomentumOperator μ (Vector.basis ν) ⟨f, hf ν⟩ ∈
      (fourMomentumOperator μ (Vector.basis ν)).domain) :
    ∑ ν, (minkowskiMatrix ν ν : ℂ) • fourMomentumOperator μ (Vector.basis ν) ⟨_, hf' ν⟩ =
      (⟪q, q⟫ₘ : ℂ) • f := by
  refine Lp.ext ?_
  have h : ∀ ν, fourMomentumOperator μ (Vector.basis ν) ⟨_, hf' ν⟩ =ᵐ[μ]
      fun k => (((minkowskiMatrix ν ν * (k : Vector 3) ν) ^ 2 : ℝ) : ℂ) • f k := fun ν => by
    filter_upwards [coeFn_fourMomentumOperator μ _ ⟨_, hf' ν⟩,
      coeFn_fourMomentumOperator μ _ ⟨f, hf ν⟩] with k hk hk'
    rw [hk, hk', smul_smul, Vector.minkowskiProduct_basis_right, ← Complex.ofReal_mul, ← sq]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun ν =>
      (minkowskiMatrix ν ν : ℂ) • fourMomentumOperator μ (Vector.basis ν) ⟨_, hf' ν⟩,
    ae_all_iff.2 fun ν => Lp.coeFn_smul (minkowskiMatrix ν ν : ℂ)
      (fourMomentumOperator μ (Vector.basis ν) ⟨_, hf' ν⟩), ae_all_iff.2 h,
    Lp.coeFn_smul (⟪q, q⟫ₘ : ℂ) f] with k hk hs hP hq
  rw [hk, Finset.sum_apply, hq, Pi.smul_apply, ← Vector.minkowskiProduct_self_eq_of_mem_orbit k.2,
    Vector.minkowskiProduct_toCoord_minkowskiMatrix, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hs ν, Pi.smul_apply, hP ν, smul_smul, ← Complex.ofReal_mul]
  congr 2
  linear_combination (minkowskiMatrix ν ν * (k : Vector 3) ν ^ 2) *
    minkowskiMatrix.η_apply_mul_η_apply_diag ν

/-- On every state of bounded four-momentum, the square of the four-momentum is the constant
`⟪q, q⟫ₘ` of the orbit of the reference momentum `q`. -/
lemma sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator_of_ae_eq_zero_of_lt_norm
    (r : ℝ) (f : Lp E 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, r < ‖(k : Vector 3)‖ → f k = 0) :
    ∑ ν, (minkowskiMatrix ν ν : ℂ) • fourMomentumOperator μ (Vector.basis ν)
      ⟨_, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ _ r _
        (fourMomentumOperator_ae_eq_zero_of_lt_norm μ (Vector.basis ν) r f hf)⟩ =
      (⟪q, q⟫ₘ : ℂ) • f :=
  sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator μ f _ _

/-!

## D. The generator of translations

-/

variable (ℏ : ℝ) (L : StandardLorentzTransformation q)
  (hL : Measurable fun p => (L p).1)
  (D : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) E)
  (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
    toRestrictedLorentzGroup × E => D x.1 x.2)
  (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
  [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ]

/-- The four-momentum generates the translations. Take a state `f` in the domain of the
four-momentum operator along the four-vector `a`. Translate it by `t • a`, with `t` a real
parameter. The derivative at `t₀` of the translated state is `I / ℏ` times the translate by
`t₀ • a` of the four-momentum operator along `a` applied to `f`. Here `I` is the imaginary unit
and `ℏ` the reduced Planck constant. -/
lemma hasDerivAt_inducedUnitaryRepresentation_ofTranslation_fourMomentumOperator
    (a : SpaceTime 3) (f : (fourMomentumOperator (E := E) μ a).domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ =>
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation (t • a)) f)
      ((Complex.I / ℏ) • inducedUnitaryRepresentation ℏ L hL D hD hD' μ
        (ofTranslation (t₀ • a)) (fourMomentumOperator μ a f)) t₀ :=
  hasDerivAt_inducedUnitaryRepresentation_ofTranslation_smul ℏ L hL D hD hD' μ a f f.2 t₀

/-!

## E. Poincaré covariance

-/

/-- Apply the four-momentum operator along the four-vector `a` to a state `f`, then the Poincaré
transformation `g`. At almost every four-momentum `k`, the result is the wave function of the
state `f` transformed by `g`, multiplied by `⟪k, toLorentzGroup g.lorentz • a⟫ₘ`. -/
lemma coeFn_inducedUnitaryRepresentation_fourMomentumOperator (g : ISL2C) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ g (fourMomentumOperator μ a f) =ᵐ[μ]
      fun k => (⟪(k : Vector 3), toLorentzGroup g.lorentz • a⟫ₘ : ℂ) •
        inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f k := by
  filter_upwards [coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g
      (fourMomentumOperator μ a f),
    inducedRepresentation_ae_eq ℏ L D g (coeFn_fourMomentumOperator μ a f),
    coeFn_inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f] with k h1 h2 h3
  rw [h1, h2, h3, inducedRepresentation_minkowskiProduct_smul_apply]

/-- A Poincaré transformation `g` moves the domain of the four-momentum operator along the
four-vector `a` to the domain of the operator along `toLorentzGroup g.lorentz • a`. -/
lemma inducedUnitaryRepresentation_mem_domain_fourMomentumOperator (g : ISL2C) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ g f ∈
      (fourMomentumOperator μ (toLorentzGroup g.lorentz • a)).domain :=
  (Lp.memLp _).ae_eq
    (coeFn_inducedUnitaryRepresentation_fourMomentumOperator μ ℏ L hL D hD hD' g a f)

/-- The four-momentum is a four-vector operator. The four-momentum operator along the transformed
four-vector `toLorentzGroup g.lorentz • a`, applied to a state `f` transformed by the Poincaré
transformation `g`, is the transform of the operator along `a` applied to `f`. -/
lemma fourMomentumOperator_inducedUnitaryRepresentation (g : ISL2C) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumOperator μ (toLorentzGroup g.lorentz • a)
        ⟨_, inducedUnitaryRepresentation_mem_domain_fourMomentumOperator μ ℏ L hL D hD hD' g a f⟩ =
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ g (fourMomentumOperator μ a f) :=
  Lp.ext ((coeFn_fourMomentumOperator μ _ _).trans
    (coeFn_inducedUnitaryRepresentation_fourMomentumOperator μ ℏ L hL D hD hD' g a f).symm)

/-- A translation by the four-vector `b` keeps the domain of the four-momentum operator along the
four-vector `a`. -/
lemma inducedUnitaryRepresentation_ofTranslation_mem_domain_fourMomentumOperator
    (b a : SpaceTime 3) (f : (fourMomentumOperator (E := E) μ a).domain) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b) f ∈
      (fourMomentumOperator μ a).domain := by
  have h := inducedUnitaryRepresentation_mem_domain_fourMomentumOperator μ ℏ L hL D hD hD'
    (ofTranslation b) a f
  rwa [lorentz_ofTranslation, map_one, one_smul] at h

/-- Translations commute with the four-momentum. The four-momentum operator along the four-vector
`a`, applied to a state `f` translated by the four-vector `b`, is the translate by `b` of the
operator along `a` applied to `f`. -/
lemma fourMomentumOperator_inducedUnitaryRepresentation_ofTranslation (b a : SpaceTime 3)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumOperator μ a ⟨_,
        inducedUnitaryRepresentation_ofTranslation_mem_domain_fourMomentumOperator
          μ ℏ L hL D hD hD' b a f⟩ =
      inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation b)
        (fourMomentumOperator μ a f) := by
  have h := coeFn_inducedUnitaryRepresentation_fourMomentumOperator μ ℏ L hL D hD hD'
    (ofTranslation b) a f
  rw [lorentz_ofTranslation, map_one, one_smul] at h
  exact Lp.ext ((coeFn_fourMomentumOperator μ _ _).trans h.symm)

end Lorentz.ISL2C
