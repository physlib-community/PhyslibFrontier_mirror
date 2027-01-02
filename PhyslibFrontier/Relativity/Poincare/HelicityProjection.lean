/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.HelicityOperator
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Lagrange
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

On states with nonzero spatial momentum the projections behave as orthogonal projections. Each
projection keeps the states of its own helicity and sends those of the other helicities to zero.
Projecting twice onto one helicity is projecting once, and projecting onto two different helicities
gives zero. Each projection is self-adjoint, since the helicities are real. The squared norm of a
state is the sum of the squared norms of its projections. For a normalized state, the probability
of measuring the helicity `n / 2 - l` is the squared norm of its projection onto this helicity.
This is the Born rule. The helicity operator is the sum of the helicities times their
projections. This is its spectral decomposition. Any polynomial in the helicity operator is the
same sum with the values of the polynomial. Consider a map of states which sends states of each
helicity to states of a definite helicity, different helicities to different ones. It turns each
projection into the projection onto the image helicity. The helicity may also stay the same. Parity
and time reversal are such maps. Parity reverses each helicity, and time reversal keeps it.

The projections commute with the four-momentum and with translations. For a massive particle whose
states transform by `Lorentz.ISL2C.inducedUnitaryRepresentationSpin`, they also commute with the
rotations of the little group `SU(2)`. So measuring the helicity is compatible with measuring the
four-momentum, and the helicity parts of a state do not mix under translations and rotations.

For the Lorentz-invariant measure on a massive momentum orbit, the four-momentum with zero spatial
momentum is a single point, of measure zero. So every state has nonzero spatial momentum almost
everywhere, and the results above hold for every state. Each projection is then an orthogonal
projection, idempotent and self-adjoint, of operator norm one. Its range is the space of states of
its helicity. The helicity operator is the sum of the helicities times their projections, as an
identity of operators. These projections determine the spectrum of the helicity operator, in
`Lorentz.ISL2C.spectrum_helicityOperator_massiveOrbitMeasure`.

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
- `Lorentz.ISL2C.helicityOperator_apply_eq_sum_smul_helicityProjection` : on states with nonzero
  spatial momentum, the helicity operator is the sum of the helicities times their projections.
- `Lorentz.ISL2C.helicityProjection_helicityProjection_apply_self` : on states with nonzero spatial
  momentum, projecting twice onto one helicity is projecting once.
- `Lorentz.ISL2C.helicityProjection_helicityProjection_apply_of_ne` : on such states, projecting
  onto two different helicities gives zero.
- `Lorentz.ISL2C.helicityProjection_apply_eq_self_iff` : such a state is kept by a projection
  exactly when it has the helicity of that projection.
- `Lorentz.ISL2C.isSelfAdjoint_helicityProjection` : each projection is self-adjoint.
- `Lorentz.ISL2C.sum_norm_sq_helicityProjection_apply` : the squared norm of a state with nonzero
  spatial momentum is the sum of the squared norms of its projections.
- `Lorentz.ISL2C.exists_helicityProjection_ne_zero` : the projection onto each helicity
  `n / 2 - l`, for `l = 0, 1, …, n`, is nonzero on some state with nonzero spatial momentum.
- `Lorentz.ISL2C.helicityProjection_apply_eq_of_forall_helicityOperator_eq_smul` : a map of states
  sending each helicity to a definite helicity, different ones to different ones, turns each
  projection into the projection onto the image helicity.
- `Lorentz.ISL2C.fourMomentumOperator_helicityProjection` : each projection commutes with the
  four-momentum.
- `Lorentz.ISL2C.inducedUnitaryRepresentation_ofTranslation_helicityProjection` : each projection
  commutes with translations.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpin_ofSL2C_helicityProjection` : each projection
  commutes with rotations of a massive particle.
- `Lorentz.ISL2C.isStarProjection_helicityProjection_massiveOrbitMeasure` : on a massive orbit,
  each projection is an orthogonal projection.
- `Lorentz.ISL2C.mem_range_helicityProjection_massiveOrbitMeasure_iff` : on a massive orbit, the
  range of each projection is the space of states of its helicity.
- `Lorentz.ISL2C.helicityProjection_mul_helicityProjection_massiveOrbitMeasure_of_ne` : on a massive
  orbit, projections onto different helicities multiply to zero.
- `Lorentz.ISL2C.helicityOperator_massiveOrbitMeasure_eq_sum_smul_helicityProjection` : on a
  massive orbit, the helicity operator is the sum of the helicities times their projections.
- `Lorentz.ISL2C.norm_helicityProjection_massiveOrbitMeasure` : on a massive orbit, each
  projection has operator norm one.

## iii. Table of contents

- A. The helicity projections
- B. Splitting a state into definite helicities
- C. The helicity projections are orthogonal projections
- D. Every helicity occurs
- E. Helicity projections, four-momentum, translations and rotations
- F. The spectral decomposition of the helicity of a massive particle

## iv. References

* Wikipedia, Frobenius covariant, section Formal definition, the projections onto the eigenspaces
  of a matrix as Lagrange polynomials with the matrix as argument.
  <https://en.wikipedia.org/wiki/Frobenius_covariant#Formal_definition>.
  [ref: wikipedia_frobenius_covariant]
* Wikipedia, Lagrange polynomial, section Barycentric form, the Lagrange basis polynomials add up
  to one. <https://en.wikipedia.org/wiki/Lagrange_polynomial#Barycentric_form>.
  [ref: wikipedia_lagrange_polynomial]
* Wikipedia, Projection (linear algebra), section Orthogonal projections, a projection is
  orthogonal exactly when it is self-adjoint. <https://en.wikipedia.org/wiki/Projection_(linear_algebra)#Orthogonal_projections>.
  [ref: wikipedia_projection_linear_algebra]
* Wikipedia, Helicity (particle physics), section Overview, helicity as the projection of the spin
  onto the direction of the momentum.
  <https://en.wikipedia.org/wiki/Helicity_(particle_physics)#Overview>.
  [ref: wikipedia_helicity_particle_physics]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups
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

/-- The projection onto the helicity `n / 2 - l` of a particle of spin `n / 2`, for
`l = 0, 1, …, n`, keeps every state of this helicity. -/
lemma helicityProjection_apply_of_helicityOperator_eq_smul (l : Fin (n + 1))
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : helicityOperator μ n f = ((n / 2 : ℂ) - l) • f) :
    helicityProjection μ n l f = f := by
  rw [helicityProjection_eq, aeval_helicityOperator_apply_of_helicityOperator_eq_smul μ n _ hf,
    Lagrange.eval_basis_self (v := fun k : Fin (n + 1) => (n / 2 : ℂ) - k)
      (lorentzAlgebra.diag_spinMatrix_two n ▸
        lorentzAlgebra.injective_diag_spinMatrix_two n).injOn (Finset.mem_univ l), one_smul]

/-- The projection onto the helicity `n / 2 - l` of a particle of spin `n / 2`, for
`l = 0, 1, …, n`, sends every state of another helicity `n / 2 - l'` to zero. -/
lemma helicityProjection_apply_of_helicityOperator_eq_smul_of_ne {l l' : Fin (n + 1)}
    (hl : l ≠ l') {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : helicityOperator μ n f = ((n / 2 : ℂ) - l') • f) :
    helicityProjection μ n l f = 0 := by
  rw [helicityProjection_eq, aeval_helicityOperator_apply_of_helicityOperator_eq_smul μ n _ hf,
    Lagrange.eval_basis_of_ne (v := fun k : Fin (n + 1) => (n / 2 : ℂ) - k) hl
      (Finset.mem_univ l'), zero_smul]

/-- Projecting a state with nonzero spatial momentum twice onto the same helicity gives its
projection onto this helicity. -/
lemma helicityProjection_helicityProjection_apply_self (l : Fin (n + 1))
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityProjection μ n l (helicityProjection μ n l f) = helicityProjection μ n l f :=
  helicityProjection_apply_of_helicityOperator_eq_smul μ n l
    (helicityOperator_helicityProjection_apply μ n l f hf)

/-- Projecting a state with nonzero spatial momentum onto one helicity and then onto another gives
zero. -/
lemma helicityProjection_helicityProjection_apply_of_ne {l l' : Fin (n + 1)} (hl : l ≠ l')
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityProjection μ n l (helicityProjection μ n l' f) = 0 :=
  helicityProjection_apply_of_helicityOperator_eq_smul_of_ne μ n hl
    (helicityOperator_helicityProjection_apply μ n l' f hf)

/-- A state of a particle of spin `n / 2` with nonzero spatial momentum is kept by the projection
onto the helicity `n / 2 - l`, for `l = 0, 1, …, n`, exactly when it has this helicity. -/
lemma helicityProjection_apply_eq_self_iff (l : Fin (n + 1))
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ}
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityProjection μ n l f = f ↔ helicityOperator μ n f = ((n / 2 : ℂ) - l) • f := by
  refine ⟨fun h => ?_, helicityProjection_apply_of_helicityOperator_eq_smul μ n l⟩
  rw [← h]
  exact helicityOperator_helicityProjection_apply μ n l f hf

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

/-- A map of states of a particle of spin `n / 2` that sends states of each helicity to states of
a definite helicity, different helicities to different ones, turns the projection onto each
helicity into the projection onto its image, for states with nonzero spatial momentum. -/
lemma helicityProjection_apply_eq_of_forall_helicityOperator_eq_smul
    {ν : Measure (MulAction.orbit (restricted 3) q)}
    (T : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →+ Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ν)
    {σ : Fin (n + 1) → Fin (n + 1)} (hσ : Function.Injective σ)
    (hT : ∀ (l : Fin (n + 1)) g, helicityOperator μ n g = ((n / 2 : ℂ) - l) • g →
      helicityOperator ν n (T g) = ((n / 2 : ℂ) - σ l) • T g)
    (l : Fin (n + 1)) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityProjection ν n (σ l) (T f) = T (helicityProjection μ n l f) := by
  conv_lhs => rw [← (sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul μ n f hf).1]
  rw [map_sum, map_sum, Finset.sum_eq_single l]
  · exact helicityProjection_apply_of_helicityOperator_eq_smul ν n (σ l)
      (hT l _ (helicityOperator_helicityProjection_apply μ n l f hf))
  · exact fun l' _ hl' => helicityProjection_apply_of_helicityOperator_eq_smul_of_ne ν n
      (hσ.ne (Ne.symm hl')) (hT l' _ (helicityOperator_helicityProjection_apply μ n l' f hf))
  · exact fun h => absurd (Finset.mem_univ l) h

/-- On a state of a particle of spin `n / 2` with nonzero spatial momentum, a polynomial in the
helicity operator is the sum over the helicities `n / 2 - l`, for `l = 0, 1, …, n`, of the value of
the polynomial at the helicity times the projection onto it. -/
lemma aeval_helicityOperator_apply_eq_sum (p : Polynomial ℂ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    Polynomial.aeval (helicityOperator μ n) p f =
      ∑ l : Fin (n + 1), p.eval ((n / 2 : ℂ) - l) • helicityProjection μ n l f := by
  conv_lhs => rw [← (sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul μ n f hf).1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => aeval_helicityOperator_apply_of_helicityOperator_eq_smul
    μ n p (helicityOperator_helicityProjection_apply μ n l f hf)

/-- On a state of a particle of spin `n / 2` with nonzero spatial momentum, the helicity operator is
the sum of the helicities `n / 2 - l`, for `l = 0, 1, …, n`, times the projections onto them. -/
lemma helicityOperator_apply_eq_sum_smul_helicityProjection
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    helicityOperator μ n f = ∑ l : Fin (n + 1), ((n / 2 : ℂ) - l) • helicityProjection μ n l f := by
  simpa using aeval_helicityOperator_apply_eq_sum μ n Polynomial.X f hf

/-!

## C. The helicity projections are orthogonal projections

-/

/-- The projection onto each helicity of a particle of spin `n / 2` is self-adjoint. -/
lemma isSelfAdjoint_helicityProjection (l : Fin (n + 1)) :
    IsSelfAdjoint (helicityProjection μ n l) := by
  have h : Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℂ) - k) l =
      (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (n / 2 : ℝ) - k) l).map
        (algebraMap ℝ ℂ) := by
    rw [Lagrange.map_basis]
    exact congrArg (fun v => Lagrange.basis Finset.univ v l) (funext fun k => by simp)
  rw [helicityProjection_eq, h, Polynomial.aeval_eq_sum_range]
  refine isSelfAdjoint_sum (R := Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ →L[ℂ]
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) _ fun i _ => ?_
  rw [Polynomial.coeff_map]
  exact (isSelfAdjoint_iff.2 (Complex.conj_ofReal _)).smul
    ((isSelfAdjoint_helicityOperator μ n).pow i)

/-- The squared norm of a state of a particle of spin `n / 2` with nonzero spatial momentum is the
sum of the squared norms of its projections onto the helicities. -/
lemma sum_norm_sq_helicityProjection_apply (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    ∑ l, ‖helicityProjection μ n l f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h (l : Fin (n + 1)) : ‖helicityProjection μ n l f‖ ^ 2 =
      RCLike.re (inner ℂ f (helicityProjection μ n l f)) := by
    have hs : inner ℂ (helicityProjection μ n l f) (helicityProjection μ n l f) =
        inner ℂ f (helicityProjection μ n l (helicityProjection μ n l f)) :=
      (isSelfAdjoint_helicityProjection μ n l).isSymmetric f _
    rw [@norm_sq_eq_re_inner ℂ, hs, helicityProjection_helicityProjection_apply_self μ n l hf]
  simp only [h]
  rw [← map_sum, ← inner_sum,
    (sum_helicityProjection_apply_eq_self_and_helicityOperator_eq_smul μ n f hf).1,
    @norm_sq_eq_re_inner ℂ]

/-- Projecting a state of a particle of spin `n / 2` with nonzero spatial momentum onto a helicity
does not increase its norm. -/
lemma norm_helicityProjection_apply_le (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ, (k : Vector 3).spatialPart = 0 → f k = 0) :
    ‖helicityProjection μ n l f‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← sum_norm_sq_helicityProjection_apply μ n f hf]
  exact Finset.single_le_sum (f := fun l => ‖helicityProjection μ n l f‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)

/-!

## D. Every helicity occurs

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

/-!

## E. Helicity projections, four-momentum, translations and rotations

-/

/-- The projection onto each helicity keeps the domain of the four-momentum operator along the
four-vector `a`. -/
lemma helicityProjection_mem_domain_fourMomentumOperator (l : Fin (n + 1)) (a : SpaceTime 3)
    {f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ} (hf : f ∈ (fourMomentumOperator μ a).domain) :
    helicityProjection μ n l f ∈ (fourMomentumOperator μ a).domain := by
  refine (Lp.memLp (helicityProjection μ n l
    (((mem_domain_fourMomentumOperator_iff μ a f).1 hf).toLp _))).ae_eq ?_
  filter_upwards [coeFn_helicityProjection μ n l f, coeFn_helicityProjection μ n l
      (((mem_domain_fourMomentumOperator_iff μ a f).1 hf).toLp _),
    ((mem_domain_fourMomentumOperator_iff μ a f).1 hf).coeFn_toLp] with k h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- The projection onto each helicity commutes with the four-momentum. -/
lemma fourMomentumOperator_helicityProjection (l : Fin (n + 1)) (a : SpaceTime 3)
    (f : (fourMomentumOperator (E := EuclideanSpace ℂ (Fin (n + 1))) μ a).domain) :
    fourMomentumOperator μ a ⟨_, helicityProjection_mem_domain_fourMomentumOperator μ n l a f.2⟩ =
      helicityProjection μ n l (fourMomentumOperator μ a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator μ a
      ⟨_, helicityProjection_mem_domain_fourMomentumOperator μ n l a f.2⟩,
    coeFn_helicityProjection μ n l (fourMomentumOperator μ a f),
    coeFn_helicityProjection μ n l (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ),
    coeFn_fourMomentumOperator μ a f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- Translations commute with the projection onto each helicity, for any choice of standard Lorentz
transformations and any unitary spin representation of the little group. -/
lemma inducedUnitaryRepresentation_ofTranslation_helicityProjection (ℏ : ℝ)
    (L : StandardLorentzTransformation q) (hL : Measurable fun p => (L p).1)
    (D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup)
      (EuclideanSpace ℂ (Fin (n + 1))))
    (hD : Continuous fun x : (MulAction.stabilizer (restricted 3) q).comap
      toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin (n + 1)) => D x.1 x.2)
    (hD' : ∀ W v, ‖D W v‖ = ‖v‖)
    [SMulInvariantMeasure (restricted 3) (MulAction.orbit (restricted 3) q) μ] (l : Fin (n + 1))
    (a : SpaceTime 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μ) :
    inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) (helicityProjection μ n l f) =
      helicityProjection μ n l
        (inducedUnitaryRepresentation ℏ L hL D hD hD' μ (ofTranslation a) f) :=
  aeval_helicityOperator_apply_of_forall_helicityOperator_apply μ n _ _
    (inducedUnitaryRepresentation_ofTranslation_helicityOperator μ n ℏ L hL D hD hD' a) f

section MassiveOrbit

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-- Lifted rotations in the little group `SU(2)` of the rest momentum commute with the projection
onto each helicity of a massive particle of spin `n / 2`. -/
lemma inducedUnitaryRepresentationSpin_ofSL2C_helicityProjection {R : SL(2, ℂ)}
    (hR : R ∈ (MulAction.stabilizer (LorentzGroup.restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (l : Fin (n + 1)) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 μₘ) :
    inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) (helicityProjection μₘ n l f) =
      helicityProjection μₘ n l (inducedUnitaryRepresentationSpin ℏ c hm n (ofSL2C R) f) :=
  aeval_helicityOperator_apply_of_forall_helicityOperator_apply μₘ n _ _
    (inducedUnitaryRepresentationSpin_ofSL2C_helicityOperator n ℏ c hm hR) f

end MassiveOrbit

/-!

## F. The spectral decomposition of the helicity of a massive particle

-/

section MassiveOrbitMeasure

variable (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

/-- For the invariant measure on a massive orbit, the helicity operator of a particle of spin
`n / 2` times the projection onto the helicity `n / 2 - l`, for `l = 0, 1, …, n`, is this helicity
times the projection. -/
lemma helicityOperator_mul_helicityProjection_massiveOrbitMeasure (l : Fin (n + 1)) :
    helicityOperator (massiveOrbitMeasure hm ht) n * helicityProjection _ n l =
      ((n / 2 : ℂ) - l) • helicityProjection (massiveOrbitMeasure hm ht) n l :=
  ContinuousLinearMap.ext fun f => by
    rw [mul_apply_eq_comp, smul_apply]
    exact helicityOperator_helicityProjection_apply _ n l f
      (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f)

/-- For the invariant measure on a massive orbit, the projection onto each helicity of a particle
of spin `n / 2` is an orthogonal projection. -/
lemma isStarProjection_helicityProjection_massiveOrbitMeasure (l : Fin (n + 1)) :
    IsStarProjection (helicityProjection (massiveOrbitMeasure hm ht) n l) :=
  ⟨ContinuousLinearMap.ext fun f => by
    rw [mul_apply_eq_comp]
    exact helicityProjection_helicityProjection_apply_self _ n l
      (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f),
    isSelfAdjoint_helicityProjection _ n l⟩

/-- For the invariant measure on a massive orbit, the states of a particle of spin `n / 2` in the
range of the projection onto the helicity `n / 2 - l`, for `l = 0, 1, …, n`, are exactly the states
of this helicity. -/
lemma mem_range_helicityProjection_massiveOrbitMeasure_iff (l : Fin (n + 1))
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 (massiveOrbitMeasure hm ht)) :
    f ∈ (helicityProjection (massiveOrbitMeasure hm ht) n l).range ↔
      helicityOperator _ n f = ((n / 2 : ℂ) - l) • f := by
  rw [LinearMap.mem_range]
  refine ⟨fun ⟨g, hg⟩ => ?_, fun h => ⟨f, helicityProjection_apply_of_helicityOperator_eq_smul _ n
    l h⟩⟩
  rw [← hg]
  exact helicityOperator_helicityProjection_apply _ n l g
    (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht g)

/-- For the invariant measure on a massive orbit, the projections onto two different helicities of
a particle of spin `n / 2` multiply to zero. -/
lemma helicityProjection_mul_helicityProjection_massiveOrbitMeasure_of_ne {l l' : Fin (n + 1)}
    (hl : l ≠ l') :
    helicityProjection (massiveOrbitMeasure hm ht) n l * helicityProjection _ n l' = 0 :=
  ContinuousLinearMap.ext fun f => by
    rw [mul_apply_eq_comp]
    exact helicityProjection_helicityProjection_apply_of_ne _ n hl
      (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f)

/-- For the invariant measure on a massive orbit, the helicity operator of a particle of spin
`n / 2` is the sum of the helicities `n / 2 - l`, for `l = 0, 1, …, n`, times the projections onto
them. -/
lemma helicityOperator_massiveOrbitMeasure_eq_sum_smul_helicityProjection :
    helicityOperator (massiveOrbitMeasure hm ht) n =
      ∑ l : Fin (n + 1), ((n / 2 : ℂ) - l) • helicityProjection _ n l :=
  ContinuousLinearMap.ext fun f => by
    rw [helicityOperator_apply_eq_sum_smul_helicityProjection _ n f
      (ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero hm ht f), sum_apply]
    rfl

/-- For the invariant measure on a massive orbit, the projection onto each helicity of a particle of
spin `n / 2` is nonzero. -/
lemma helicityProjection_massiveOrbitMeasure_ne_zero (l : Fin (n + 1)) :
    helicityProjection (massiveOrbitMeasure hm ht) n l ≠ 0 := by
  have hμ : massiveOrbitMeasure hm ht {k | (k : Vector 3).spatialPart ≠ 0} ≠ 0 := by
    intro h
    have h1 : ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂massiveOrbitMeasure hm ht, False :=
      ((ae_massiveOrbitMeasure_spatialPart_ne_zero hm ht).and
        (measure_eq_zero_iff_ae_notMem.1 h)).mono fun _ hk => hk.2 hk.1
    exact NeZero.ne _ (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h1))
  obtain ⟨f, -, hf⟩ := exists_helicityProjection_ne_zero _ n hμ l
  exact fun h => hf (by rw [h]; rfl)

/-- For the invariant measure on a massive orbit, the projection onto each helicity of a particle of
spin `n / 2` has operator norm one. -/
lemma norm_helicityProjection_massiveOrbitMeasure (l : Fin (n + 1)) :
    ‖helicityProjection (massiveOrbitMeasure hm ht) n l‖ = 1 :=
  (isStarProjection_helicityProjection_massiveOrbitMeasure n hm ht l).norm_eq_one_iff.2
    (helicityProjection_massiveOrbitMeasure_ne_zero n hm ht l)

end MassiveOrbitMeasure

end Lorentz.ISL2C
