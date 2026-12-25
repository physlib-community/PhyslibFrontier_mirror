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
operator, a Mathlib `LinearPMap`.

The four-momentum operator is symmetric. Its expectation values are real. Take a state for which
the four-momentum operator can be applied twice. On it, the square of the four-momentum is the
constant `⟪q, q⟫ₘ` of the orbit of the reference momentum `q`. This is the mass-shell condition as
an operator identity. On a massive orbit this constant is the square of the product of the mass and
the speed of light. The square of the four-momentum is the first Casimir operator of the Poincaré
group.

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
- `Lorentz.ISL2C.isFormalAdjoint_fourMomentumOperator` : it is symmetric.
- `Lorentz.ISL2C.sum_minkowskiMatrix_smul_fourMomentumOperator_fourMomentumOperator` : the square
  of the four-momentum is the constant `⟪q, q⟫ₘ` of the orbit.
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
- B. Symmetry and the mass shell
- C. The generator of translations
- D. Poincaré covariance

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

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup MeasureTheory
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

/-!

## B. Symmetry and the mass shell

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

/-!

## C. The generator of translations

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

## D. Poincaré covariance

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
