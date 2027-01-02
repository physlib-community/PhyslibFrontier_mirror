/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.HelicityOperator
/-!

# The helicity projections of a massive particle

## i. Overview

A particle of spin `n / 2` with nonzero spatial momentum has one of the `n + 1` helicities
`n / 2 - l`, for `l = 0, 1, …, n`. Its helicity operator `Lorentz.ISL2C.helicityOperator μ n`
measures the helicity. It acts on the square-integrable wave functions on a momentum orbit, for a
measure `μ` on the orbit. To split a state into parts of definite helicity we need the projection
onto each helicity.

For a matrix with distinct eigenvalues, the projection onto one eigenvalue is its Frobenius
covariant. This is the Lagrange basis polynomial of that eigenvalue, among all the eigenvalues,
applied to the matrix. The projection `Lorentz.ISL2C.helicityProjection μ n l` onto the helicity
`n / 2 - l` is defined in the same way. It is the Lagrange basis polynomial of the value
`n / 2 - l`, among the values `n / 2 - k` for `k = 0, 1, …, n`, applied to the helicity operator.
At every four-momentum it applies this polynomial in the spin component along the direction of
motion.

The projection sends states with nonzero spatial momentum to states with nonzero spatial momentum
and helicity `n / 2 - l`. The projections onto the `n + 1` helicities add up to the identity. So
every state with nonzero spatial momentum is the sum of its projections, which are states of
definite helicity. Projections onto different helicities of such states are orthogonal. When the
measure does not vanish on the momenta with nonzero spatial part, no projection is zero. So each of
the `n + 1` helicities occurs.

## ii. Key results

- `Lorentz.ISL2C.helicityProjection` : the projection onto the helicity `n / 2 - l`, for
  `l = 0, 1, …, n`.
- `Lorentz.ISL2C.coeFn_helicityProjection` : at every four-momentum it applies the projection onto
  the spin component `n / 2 - l`, for `l = 0, 1, …, n`, along the direction of motion.
- `Lorentz.ISL2C.helicityOperator_helicityProjection_apply` : it sends states with nonzero spatial
  momentum to states of helicity `n / 2 - l`, for `l = 0, 1, …, n`.
- `Lorentz.ISL2C.sum_helicityProjection` : the projections add up to the identity.
- `Lorentz.ISL2C.sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul`:
  every state with nonzero spatial momentum is the sum of its projections onto the helicities,
  which are states of definite helicity.
- `Lorentz.ISL2C.inner_helicityProjection_helicityProjection_eq_zero` : projections onto different
  helicities are orthogonal.
- `Lorentz.ISL2C.exists_helicityProjection_ne_zero` : the projection onto each helicity
  `n / 2 - l`, for `l = 0, 1, …, n`, is nonzero on some state with nonzero spatial momentum.

## iii. Table of contents

- A. The helicity projections
- B. Splitting a state into definite helicities
- C. Every helicity occurs

## iv. References

* Wikipedia, Frobenius covariant, section Formal definition, the projections onto the eigenspaces
  of a matrix as Lagrange polynomials with the matrix as argument.
  <https://en.wikipedia.org/wiki/Frobenius_covariant#Formal_definition>.
  [ref: wikipedia_frobenius_covariant]
* Wikipedia, Lagrange polynomial, section Barycentric form, the Lagrange basis polynomials add up
  to one. <https://en.wikipedia.org/wiki/Lagrange_polynomial#Barycentric_form>.
  [ref: wikipedia_lagrange_polynomial]
* Wikipedia, Helicity (particle physics), section Overview, helicity as the projection of the spin
  onto the direction of the momentum.
  <https://en.wikipedia.org/wiki/Helicity_(particle_physics)#Overview>.
  [ref: wikipedia_helicity_particle_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory
open scoped Lorentz.Vector

variable {q : Vector 3} (μ : Measure (MulAction.orbit (restricted 3) q)) (n : ℕ)

/-!

## A. The helicity projections

-/

/-- The projection onto the helicity `n / 2 - l`, for `l = 0, 1, …, n`, of a particle of spin
`n / 2`. It is the Lagrange basis polynomial of the value `n / 2 - l`, among the helicities
`n / 2 - k` for `k = 0, 1, …, n`, applied to the helicity operator. -/
def helicityProjection (l : Fin (n + 1)) :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ :=
  Polynomial.aeval (helicityOperator μ n)
    (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l)

lemma helicityProjection_eq (l : Fin (n + 1)) :
    helicityProjection μ n l = Polynomial.aeval (helicityOperator μ n)
      (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l) := rfl

/-- At almost every four-momentum `k`, the projection onto the helicity `n / 2 - l`, for
`l = 0, 1, …, n`, applies the projection onto the spin component `n / 2 - l` along the direction of
motion of `k`. -/
lemma coeFn_helicityProjection (l : Fin (n + 1)) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    helicityProjection μ n l f =ᵐ[μ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (Polynomial.aeval (∑ i, (((k : Vector 3) (Sum.inr i) / ‖(k : Vector 3).spatialPart‖ :
          ℝ) : ℂ) • lorentzAlgebra.spinMatrix n i)
          (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l)) (f k) :=
  coeFn_aeval_helicityOperator μ n _ f

/-- The projection onto a helicity sends states with nonzero spatial momentum to states with nonzero
spatial momentum. -/
lemma helicityProjection_ae_eq_zero_of_spatialPart_eq_zero (l : Fin (n + 1))
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ,
      (k : Vector 3).spatialPart = 0 → helicityProjection μ n l f k = 0 := by
  filter_upwards [coeFn_helicityProjection μ n l f, hf] with k hk h0 hs
  rw [hk, h0 hs, map_zero]

/-- The projection onto the helicity `n / 2 - l` of a particle of spin `n / 2`, for
`l = 0, 1, …, n`, sends states with nonzero spatial momentum to states of this helicity. -/
lemma helicityOperator_helicityProjection_apply (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityOperator μ n (helicityProjection μ n l f) =
      ((n / 2 : ℂ) - l) • helicityProjection μ n l f := by
  have key : (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - l)) *
      Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l =
        Polynomial.C (Lagrange.nodalWeight Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l) *
          ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((n / 2 : ℂ) - k)) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ l), mul_left_comm,
      EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero _)
        (Lagrange.X_sub_C_dvd_nodal _ (Finset.mem_univ l)), Lagrange.nodal]
  have h := congrArg (fun p => Polynomial.aeval (helicityOperator μ n) p f) key
  rw [map_mul, map_mul, Polynomial.aeval_C, mul_apply_eq_comp, mul_apply_eq_comp,
    aeval_helicityOperator_prod_apply_eq_zero μ n f hf, map_zero, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self] at h
  exact sub_eq_zero.1 h

/-!

## B. Splitting a state into definite helicities

-/

/-- The projections onto the helicities `n / 2 - l` of a particle of spin `n / 2`, for
`l = 0, 1, …, n`, add up to the identity. -/
lemma sum_helicityProjection : ∑ l : Fin (n + 1), helicityProjection μ n l = 1 := by
  simp only [helicityProjection_eq]
  rw [← map_sum, Lagrange.sum_basis (lorentzAlgebra.diag_spinMatrix_two n ▸
    lorentzAlgebra.injective_diag_spinMatrix_two n).injOn Finset.univ_nonempty, map_one]

/-- Every state of a particle of spin `n / 2` with nonzero spatial momentum is the sum of its
projections onto the helicities `n / 2 - l`, for `l = 0, 1, …, n`, and these projections are
states of definite helicity. -/
lemma sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    ∑ l, helicityProjection μ n l f = f ∧ ∀ l, helicityOperator μ n (helicityProjection μ n l f) =
      ((n / 2 : ℂ) - l) • helicityProjection μ n l f := by
  refine ⟨?_, fun l => helicityOperator_helicityProjection_apply μ n l f hf⟩
  have h := congrArg (fun T => T f) (sum_helicityProjection μ n)
  simpa only [sum_apply, one_apply_eq_self] using h

/-- The projections onto two different helicities of two states of a particle of spin `n / 2` with
nonzero spatial momentum are orthogonal. -/
lemma inner_helicityProjection_helicityProjection_eq_zero {l l' : Fin (n + 1)} (hl : l ≠ l')
    {f g : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0)
    (hg : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → g k = 0) :
    inner ℂ (helicityProjection μ n l f) (helicityProjection μ n l' g) = 0 :=
  inner_eq_zero_of_helicityOperator_eq_smul μ n hl
    (helicityOperator_helicityProjection_apply μ n l f hf)
    (helicityOperator_helicityProjection_apply μ n l' g hg)

/-!

## C. Every helicity occurs

-/

/-- On a set of nonzero measure of four-momenta with nonzero spatial part, the projection onto each
helicity does not vanish on some basis spin state confined to that set. -/
lemma exists_helicityProjection_indicatorConstLp_ne_zero (l : Fin (n + 1))
    {t : Set (MulAction.orbit (restricted 3) q)} (ht : MeasurableSet t) (htt : μ t ≠ ⊤)
    (hts : t ⊆ {k | (k : Vector 3).spatialPart ≠ 0}) (ht0 : μ t ≠ 0) :
    ∃ i : Fin (n + 1), helicityProjection μ n l
      (indicatorConstLp 2 ht htt (EuclideanSpace.single i (1 : ℂ))) ≠ 0 := by
  by_contra h
  push Not at h
  refine ht0 (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [ae_all_iff.2 fun i : Fin (n + 1) => coeFn_helicityProjection μ n l
      (indicatorConstLp 2 ht htt (EuclideanSpace.single i (1 : ℂ))),
    ae_all_iff.2 fun i : Fin (n + 1) => indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := htt)
      (c := EuclideanSpace.single i (1 : ℂ)),
    ae_all_iff.2 fun i : Fin (n + 1) =>
      (h i).symm ▸ Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 μ] with k h1 h2 h3 hk
  refine lorentzAlgebra.aeval_sum_smul_spinMatrix_basis_ne_zero n
    (sum_apply_inr_div_norm_spatialPart_sq _ (hts hk)) l ?_
  refine (map_eq_zero_iff (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))
    (EquivLike.injective _)).1 (ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext fun j => ?_))
  have hj := (h1 j).symm.trans (h3 j)
  rw [h2 j, Set.indicator_of_mem hk, Pi.zero_apply] at hj
  simpa using hj

/-- The projection onto each helicity `n / 2 - l` of a particle of spin `n / 2`, for
`l = 0, 1, …, n`, is nonzero on some state with nonzero spatial momentum, when the measure does not
vanish on such momenta. -/
lemma exists_helicityProjection_ne_zero [SigmaFinite μ]
    (hμ : μ {k | (k : Vector 3).spatialPart ≠ 0} ≠ 0) (l : Fin (n + 1)) :
    ∃ f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ,
      (∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) ∧
      helicityProjection μ n l f ≠ 0 := by
  obtain ⟨t, ht, hts, ht0, htt⟩ :=
    Measure.exists_subset_measure_lt_top measurableSet_spatialPart_ne_zero (pos_iff_ne_zero.2 hμ)
  obtain ⟨i, hi⟩ := exists_helicityProjection_indicatorConstLp_ne_zero μ n l ht htt.ne hts ht0.ne'
  exact ⟨_, indicatorConstLp_ae_eq_zero_of_spatialPart_eq_zero ht htt.ne hts
    (EuclideanSpace.single i (1 : ℂ)), hi⟩

end Lorentz.ISL2C
