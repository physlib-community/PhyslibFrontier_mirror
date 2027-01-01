/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PauliLubanskiMatrix
public import PhyslibFrontier.Relativity.Poincare.SpinOperator
/-!

# The Pauli–Lubanski operator of a massive particle

## i. Overview

A massive particle of spin `j = n / 2` has a wave function on the orbit of the rest momentum
`restMomentum c m`. Its values are spin states in `ℂⁿ⁺¹`. Here `m` is the mass and `c` the speed of
light. The standard Lorentz transformations `L` carry the rest momentum to each four-momentum `k`
of the orbit. At each `k` the Pauli–Lubanski vector is the matrix
`Lorentz.ISL2C.pauliLubanskiMatrix L n k μ`, for each spacetime index `μ`. The Pauli–Lubanski
operator `Lorentz.ISL2C.pauliLubanskiOperator` applies this matrix to the spin state at every
four-momentum.

The entries of the Lorentz transformation `toLorentzGroup (L k)` grow with the four-momentum. So
the product need not be square integrable. The Pauli–Lubanski operator is only defined on the
states for which the product is square integrable. These states form its domain. So it is an
unbounded operator, like the four-momentum operator `Lorentz.ISL2C.fourMomentumOperator`.
The entries grow at most linearly with the four-momentum. So every state of bounded four-momentum
is in the domain of every component. These states are dense, so each domain is dense.

The Pauli–Lubanski operator is a combination of the three spin operators
`Lorentz.ISL2C.spinOperator`. The coefficients are `m * c.val` times the entries of
`toLorentzGroup (L k)` in the spatial columns. With the standard boosts
`Lorentz.ISL2C.standardBoost`, the spin operators measure the canonical spin. The Pauli–Lubanski
operator is then the canonical spin carried from the rest frame to the four-momentum `k`.

The Pauli–Lubanski operator is symmetric, so its expectation values are real. It commutes with the
four-momentum, since both act at each four-momentum separately. It is orthogonal to
the four-momentum. Its Minkowski square is the constant `-(m c)² j (j + 1)`. This is the second
Casimir operator of the Poincaré group. The first is the square of the four-momentum, `(m c)²`.
Together they label the particle by its mass and spin, as in Wigner's classification. Each
Pauli–Lubanski component and each component of the four-momentum keeps a state of bounded
four-momentum within the same bound. So on these states the identities hold with no conditions on
domains.

The Pauli–Lubanski operator is a four-vector operator for the unitary action of the Poincaré
group, induced from the spin representation `Lorentz.Vector.spinRepresentation`. Transforming a
state by `g` and then applying the component along `μ` gives the transform of a combination of
the components. The coefficients are the row `μ` of the Lorentz part of `g`. In particular the
Pauli–Lubanski operator commutes with translations, like the four-momentum. Poincaré
transformations keep the states of bounded four-momentum, so the four-vector law holds on them
with no conditions on domains.

## ii. Key results

- `Lorentz.ISL2C.pauliLubanskiOperator` : the Pauli–Lubanski operator along a spacetime index.
- `Lorentz.ISL2C.coeFn_pauliLubanskiOperator` : it applies the Pauli–Lubanski matrix at every
  four-momentum.
- `Lorentz.ISL2C.coeFn_pauliLubanskiOperator_eq_sum_spinOperator` : it is a combination of the
  spin operators.
- `Lorentz.ISL2C.mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm` : every state of
  bounded four-momentum is in each domain.
- `Lorentz.ISL2C.dense_domain_pauliLubanskiOperator` : each domain is dense.
- `Lorentz.ISL2C.isFormalAdjoint_pauliLubanskiOperator` : it is symmetric.
- `Lorentz.ISL2C.sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero` : it is orthogonal to
  the four-momentum.
- `Lorentz.ISL2C.sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero_of_ae_eq_zero_of_lt_norm` :
  it is orthogonal to the four-momentum on states of bounded four-momentum.
- `Lorentz.ISL2C.sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator` : its
  square is `-(m c)² j (j + 1)`.
- `sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm`
  (in `Lorentz.ISL2C`) : its square is `-(m c)² j (j + 1)` on states of bounded four-momentum.
- `Lorentz.ISL2C.fourMomentumOperator_pauliLubanskiOperator_comm` : it commutes with the
  four-momentum.
- `Lorentz.ISL2C.fourMomentumOperator_pauliLubanskiOperator_comm_of_ae_eq_zero_of_lt_norm` : it
  commutes with the four-momentum on states of bounded four-momentum.
- `Lorentz.ISL2C.pauliLubanskiOperator_inducedUnitaryRepresentation` : it is a four-vector
  operator.
- `Lorentz.ISL2C.pauliLubanskiOperator_inducedUnitaryRepresentation_of_ae_eq_zero_of_lt_norm` :
  it is a four-vector operator on states of bounded four-momentum.
- `Lorentz.ISL2C.pauliLubanskiOperator_inducedUnitaryRepresentation_ofTranslation` : it commutes
  with translations.

## iii. Table of contents

- A. The Pauli–Lubanski operator
- B. The dense domain
- C. Symmetry, the four-momentum and the square
- D. Poincaré covariance

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63), the
  canonical spin as the Pauli–Lubanski vector transformed back to the rest frame.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, the quadratic Casimir operators of the Poincaré group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Definition, its orthogonality to the
  four-momentum.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Definition>.
  [ref: wikipedia_pauli_lubanski]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equation (13), the induced action on one-particle states.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS1>. [ref: bekaert2006_poincare]
* Wikipedia, Pauli–Lubanski pseudovector, section Massive fields, its square `-m² s (s + 1)` for a
  massive particle of spin `s`.
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Massive_fields>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector SL2C LorentzGroup MeasureTheory MatrixGroups
open scoped Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}
  (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  (L : StandardLorentzTransformation (restMomentum c m : Vector 3)) (n : ℕ)

/-!

## A. The Pauli–Lubanski operator

-/

/-- The Pauli–Lubanski operator along the spacetime index `μ` of a massive particle of spin `n / 2`.
The states are the square-integrable wave functions on the orbit of the rest momentum, for the
measure `ρ`. The operator applies the Pauli–Lubanski matrix along `μ` at each four-momentum `k` to
the spin state at `k`. Its domain is the states for which the result is still square
integrable. -/
def pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3) :
    Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ →ₗ.[ℂ] Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ where
  domain :=
    { carrier := {f | MemLp (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (pauliLubanskiMatrix L n (k : Vector 3) μ) (f k)) 2 ρ}
      add_mem' {f g} hf hg := by
        refine (hf.add hg).ae_eq ?_
        filter_upwards [Lp.coeFn_add f g] with k hk
        rw [Pi.add_apply, hk, Pi.add_apply, map_add]
      zero_mem' := by
        refine (MemLp.zero (ε := EuclideanSpace ℂ (Fin (n + 1)))).ae_eq ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ] with k hk
        rw [hk]
        exact (map_zero _).symm
      smul_mem' a f hf := by
        refine (hf.const_smul a).ae_eq ?_
        filter_upwards [Lp.coeFn_smul a f] with k hk
        rw [Pi.smul_apply, hk, Pi.smul_apply, map_smul] }
  toFun :=
    { toFun f := MemLp.toLp _ (f.2 : MemLp
        (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
          Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
            (pauliLubanskiMatrix L n (k : Vector 3) μ)
            ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k)) 2 ρ)
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) g] with k hk
        rw [Submodule.coe_add, hk, Pi.add_apply, Pi.add_apply, map_add]
      map_smul' a f := by
        rw [RingHom.id_apply]
        refine (MemLp.toLp_congr _ (MemLp.const_smul (f.2 : MemLp
          (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
            Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
              (pauliLubanskiMatrix L n (k : Vector 3) μ)
              ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k)) 2 ρ) a) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [Lp.coeFn_smul a (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)] with k hk
        rw [Submodule.coe_smul, hk, Pi.smul_apply, Pi.smul_apply, map_smul] }

lemma mem_domain_pauliLubanskiOperator_iff (μ : Fin 1 ⊕ Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) :
    f ∈ (pauliLubanskiOperator ρ L n μ).domain ↔
      MemLp (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
        Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (pauliLubanskiMatrix L n (k : Vector 3) μ) (f k)) 2 ρ := Iff.rfl

/-- The Pauli–Lubanski operator applies the Pauli–Lubanski matrix to the spin state at almost every
four-momentum. -/
lemma coeFn_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ f =ᵐ[ρ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix L n (k : Vector 3) μ)
        ((f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) k) :=
  MemLp.coeFn_toLp ((mem_domain_pauliLubanskiOperator_iff ρ L n μ _).1 f.2)

/-- The Pauli–Lubanski operator of a massive particle is a combination of the spin operators. -/
lemma coeFn_pauliLubanskiOperator_eq_sum_spinOperator (μ : Fin 1 ⊕ Fin 3)
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ f =ᵐ[ρ] fun k =>
      ∑ i, ((m * c.val * (toLorentzGroup (L k)).1 μ (Sum.inr i) : ℝ) : ℂ) •
        spinOperator ρ n i f k := by
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ f,
    ae_all_iff.2 fun i => coeFn_spinOperator ρ n i (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)]
    with k hk hS
  rw [hk, toEuclideanCLM_pauliLubanskiMatrix_apply]
  simp only [hS]

/-!

## B. The dense domain

-/

/-- A state with a finite mean square of the Euclidean norm of the four-momentum is in the domain
of each Pauli–Lubanski operator. -/
lemma mem_domain_pauliLubanskiOperator_of_memLp_norm_smul (hL : Measurable fun p => (L p).1)
    (μ : Fin 1 ⊕ Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : MemLp (fun k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) =>
      ‖(k : Vector 3)‖ • f k) 2 ρ) :
    f ∈ (pauliLubanskiOperator ρ L n μ).domain := by
  refine hf.of_le_mul (c := ∑ i, ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
    (lorentzAlgebra.spinMatrix n i)‖)
    (aestronglyMeasurable_toEuclideanCLM_pauliLubanskiMatrix_apply L n hL μ
      (Lp.aestronglyMeasurable f)) (ae_of_all _ fun k => ?_)
  rw [norm_smul, norm_norm, ← mul_assoc]
  exact norm_toEuclideanCLM_pauliLubanskiMatrix_apply_le L n k μ _

/-- Every state of bounded four-momentum is in the domain of each Pauli–Lubanski operator. -/
lemma mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm
    (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3) (r : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    f ∈ (pauliLubanskiOperator ρ L n μ).domain := by
  refine mem_domain_pauliLubanskiOperator_of_memLp_norm_smul ρ L n hL μ f
    (((Lp.memLp f).const_smul |r|).of_le_mul (c := 1)
      ((continuous_norm.comp continuous_subtypeVal).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f)) ?_)
  filter_upwards [hf] with k hk
  rw [one_mul, norm_smul, Pi.smul_apply, norm_smul, norm_norm, Real.norm_eq_abs, abs_abs]
  by_cases h : ‖(k : Vector 3)‖ ≤ r
  · exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self r)) (norm_nonneg _)
  · rw [hk (not_le.1 h), norm_zero, mul_zero, mul_zero]

/-- The Pauli–Lubanski operator keeps a state of bounded four-momentum within the same bound. -/
lemma pauliLubanskiOperator_ae_eq_zero_of_lt_norm (hL : Measurable fun p => (L p).1)
    (μ : Fin 1 ⊕ Fin 3) (r : ℝ) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → pauliLubanskiOperator ρ L n μ
        ⟨f, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf⟩ k = 0 := by
  filter_upwards [hf, coeFn_pauliLubanskiOperator ρ L n μ
    ⟨f, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf⟩]
    with k hk hW hlt
  rw [hW, hk hlt, map_zero]

/-- The domain of each Pauli–Lubanski operator is dense in the one-particle Hilbert space of a
massive particle. -/
lemma dense_domain_pauliLubanskiOperator (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3) :
    Dense ((pauliLubanskiOperator ρ L n μ).domain :
      Set (Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)) := by
  refine (dense_setOf_ae_eq_zero_of_lt_norm ρ).mono ?_
  rintro f ⟨r, hf⟩
  exact mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf

/-- Cutting a state off at bounded four-momentum puts it in the domain of every
Pauli–Lubanski component. -/
lemma toLp_indicator_mem_domain_pauliLubanskiOperator
    (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3) (r : ℝ)
    {f : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hf : MemLp ({k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3) |
      ‖(k : Vector 3)‖ ≤ r}.indicator f) 2 ρ) :
    hf.toLp _ ∈ (pauliLubanskiOperator ρ L n μ).domain :=
  mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r _
    (toLp_indicator_ae_eq_zero_of_lt_norm hf)

/-!

## C. Symmetry, the four-momentum and the square

-/

/-- The Pauli–Lubanski operator of a massive particle is symmetric. -/
lemma isFormalAdjoint_pauliLubanskiOperator (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanskiOperator ρ L n μ).IsFormalAdjoint (pauliLubanskiOperator ρ L n μ) := by
  intro f f'
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ f, coeFn_pauliLubanskiOperator ρ L n μ f']
    with k hk hk'
  rw [hk, hk']
  have h : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
      (pauliLubanskiMatrix L n (k : Vector 3) μ)) :=
    (isHermitian_pauliLubanskiMatrix L n (k : Vector 3) μ).isSelfAdjoint.map _
  exact h.isSymmetric _ _

/-- The Pauli–Lubanski operator of a massive particle is orthogonal to the four-momentum. -/
lemma sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ μ, f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (hf' : ∀ μ, pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩ ∈
      (fourMomentumOperator ρ (Vector.basis μ)).domain) :
    ∑ μ, fourMomentumOperator ρ (Vector.basis μ) ⟨_, hf' μ⟩ = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun μ =>
      fourMomentumOperator ρ (Vector.basis μ) ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_fourMomentumOperator ρ _ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ] with k hk hP hW h0
  rw [hk, h0, Finset.sum_apply, Pi.zero_apply]
  simp only [hP, hW, Vector.minkowskiProduct_basis_right]
  have h := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M (f k))
    (sum_smul_pauliLubanskiMatrix_eq_zero L n k.2)
  simpa only [map_sum, map_smul, sum_apply, smul_apply, map_zero,
    _root_.zero_apply] using h

/-- On every state of bounded four-momentum, the Pauli–Lubanski vector of a massive particle is
orthogonal to the four-momentum. -/
lemma sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero_of_ae_eq_zero_of_lt_norm
    (hL : Measurable fun p => (L p).1) (r : ℝ) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    ∑ μ, fourMomentumOperator ρ (Vector.basis μ)
      ⟨_, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm ρ _ r _
        (pauliLubanskiOperator_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf)⟩ = 0 :=
  sum_fourMomentumOperator_pauliLubanskiOperator_eq_zero ρ L n f _ _

/-- The Minkowski square of the Pauli–Lubanski operator of a massive particle of spin `j = n / 2`
is `-(m c)² j (j + 1)`, with `m` its mass and `c` the speed of light. -/
lemma sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ μ, f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (hf' : ∀ μ, pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩ ∈ (pauliLubanskiOperator ρ L n μ).domain) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) • pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩ =
      (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) • f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun μ =>
      (minkowskiMatrix μ μ : ℂ) • pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => Lp.coeFn_smul (minkowskiMatrix μ μ : ℂ)
      (pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩),
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨_, hf' μ⟩,
    ae_all_iff.2 fun μ => coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hf μ⟩,
    Lp.coeFn_smul (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) f]
    with k hk hs h2 h1 hq
  rw [hk, Finset.sum_apply, hq, Pi.smul_apply]
  simp only [hs, Pi.smul_apply, h2, h1]
  have h := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M (f k))
    (sum_minkowskiMatrix_smul_pauliLubanskiMatrix_mul_self L n (k : Vector 3))
  simpa only [map_sum, map_smul, map_mul, sum_apply, smul_apply, mul_apply_eq_comp, map_one,
    one_apply_eq_self] using h

/-- On every state of bounded four-momentum, the Minkowski square of the Pauli–Lubanski vector of
a massive particle of spin `j = n / 2` is `-(m c)² j (j + 1)`, with `m` its mass and `c` the speed
of light. -/
lemma
    sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm
    (hL : Measurable fun p => (L p).1) (r : ℝ) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    ∑ μ, (minkowskiMatrix μ μ : ℂ) • pauliLubanskiOperator ρ L n μ
      ⟨_, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r _
        (pauliLubanskiOperator_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf)⟩ =
      (-((m * c.val : ℂ) ^ 2 * ((n / 2 : ℂ) * (n / 2 + 1)))) • f :=
  sum_minkowskiMatrix_smul_pauliLubanskiOperator_pauliLubanskiOperator ρ L n f _ _

/-- A Pauli–Lubanski component moves a state into the domain of a four-momentum component whenever
the four-momentum component moves it into the domain of the Pauli–Lubanski component. -/
lemma pauliLubanskiOperator_mem_domain_fourMomentumOperator (a : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) (ha : f ∈ (fourMomentumOperator ρ a).domain)
    (hW : f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (haW : fourMomentumOperator ρ a ⟨f, ha⟩ ∈ (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ ⟨f, hW⟩ ∈ (fourMomentumOperator ρ a).domain := by
  refine (Lp.memLp (pauliLubanskiOperator ρ L n μ ⟨_, haW⟩)).ae_eq ?_
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ ⟨_, haW⟩,
    coeFn_fourMomentumOperator ρ a ⟨f, ha⟩, coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hW⟩]
    with k h1 h2 h3
  rw [h1, h2, map_smul, h3]

/-- The Pauli–Lubanski operator of a massive particle commutes with the four-momentum. -/
lemma fourMomentumOperator_pauliLubanskiOperator_comm (a : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ) (ha : f ∈ (fourMomentumOperator ρ a).domain)
    (hW : f ∈ (pauliLubanskiOperator ρ L n μ).domain)
    (haW : fourMomentumOperator ρ a ⟨f, ha⟩ ∈ (pauliLubanskiOperator ρ L n μ).domain) :
    fourMomentumOperator ρ a
        ⟨_, pauliLubanskiOperator_mem_domain_fourMomentumOperator ρ L n a μ f ha hW haW⟩ =
      pauliLubanskiOperator ρ L n μ ⟨_, haW⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourMomentumOperator ρ a
      ⟨_, pauliLubanskiOperator_mem_domain_fourMomentumOperator ρ L n a μ f ha hW haW⟩,
    coeFn_pauliLubanskiOperator ρ L n μ ⟨_, haW⟩, coeFn_pauliLubanskiOperator ρ L n μ ⟨f, hW⟩,
    coeFn_fourMomentumOperator ρ a ⟨f, ha⟩] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- On every state of bounded four-momentum, each Pauli–Lubanski component of a massive particle
commutes with each component of the four-momentum. -/
lemma fourMomentumOperator_pauliLubanskiOperator_comm_of_ae_eq_zero_of_lt_norm
    (hL : Measurable fun p => (L p).1) (a : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (r : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    fourMomentumOperator ρ a
        ⟨_, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm ρ a r _
          (pauliLubanskiOperator_ae_eq_zero_of_lt_norm ρ L n hL μ r f hf)⟩ =
      pauliLubanskiOperator ρ L n μ
        ⟨_, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL μ r _
          (fourMomentumOperator_ae_eq_zero_of_lt_norm ρ a r f hf)⟩ :=
  fourMomentumOperator_pauliLubanskiOperator_comm ρ L n a μ f _ _ _

/-!

## D. Poincaré covariance

-/

variable (ℏ : ℝ) (hL : Measurable fun p => (L p).1) (hm : m ≠ 0)
  [SMulInvariantMeasure (restricted 3)
    (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ρ]

lemma coeFn_inducedUnitaryRepresentation_sum_smul_pauliLubanskiOperator (g : ISL2C)
    (μ : Fin 1 ⊕ Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ ν, f ∈ (pauliLubanskiOperator ρ L n ν).domain) :
    inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g
        (∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
          pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩) =ᵐ[ρ] fun k =>
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (pauliLubanskiMatrix L n (k : Vector 3) μ)
        (inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
          continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g f k) := by
  have hsum : ⇑(∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
      pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩) =ᵐ[ρ] fun p =>
        ∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
          Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
            (pauliLubanskiMatrix L n (p : Vector 3) ν) (f p) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun ν =>
        (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) • pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩,
      ae_all_iff.2 fun ν => Lp.coeFn_smul (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ)
        (pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩),
      ae_all_iff.2 fun ν => coeFn_pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩] with p hp hs hW
    rw [hp, Finset.sum_apply]
    simp only [hs, Pi.smul_apply, hW]
  filter_upwards [coeFn_inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g
      (∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
        pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩),
    inducedRepresentation_ae_eq ℏ L (spinRepresentation c m n) g hsum,
    coeFn_inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g f]
    with k h1 h2 h3
  rw [h1, h2, h3, inducedRepresentation_apply, inducedRepresentation_apply, map_smul, map_sum]
  simp only [map_smul]
  have hk : momentumAction.smul g ((toRestrictedLorentzGroup g⁻¹.lorentz • k :
      MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) : Vector 3) = k := by
    rw [MulAction.orbit.coe_smul, ← momentumAction_smul, momentumAction_smul_inv_smul]
  have h := toEuclideanCLM_pauliLubanskiMatrix_momentumAction_smul_spinRepresentation_apply L n hm
    g (toRestrictedLorentzGroup g⁻¹.lorentz • k).2 μ (f (toRestrictedLorentzGroup g⁻¹.lorentz • k))
  rw [hk] at h
  exact congrArg _ h.symm

/-- A Poincaré transformation moves a state in the domains of all components of the Pauli–Lubanski
operator into the domain of each component. -/
lemma inducedUnitaryRepresentation_mem_domain_pauliLubanskiOperator (g : ISL2C)
    (μ : Fin 1 ⊕ Fin 3) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ ν, f ∈ (pauliLubanskiOperator ρ L n ν).domain) :
    inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g f ∈
      (pauliLubanskiOperator ρ L n μ).domain :=
  (Lp.memLp _).ae_eq
    (coeFn_inducedUnitaryRepresentation_sum_smul_pauliLubanskiOperator ρ L n ℏ hL hm g μ f hf)

/-- The Pauli–Lubanski operator of a massive particle is a four-vector operator under Poincaré
transformations. -/
lemma pauliLubanskiOperator_inducedUnitaryRepresentation (g : ISL2C) (μ : Fin 1 ⊕ Fin 3)
    (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ ν, f ∈ (pauliLubanskiOperator ρ L n ν).domain) :
    pauliLubanskiOperator ρ L n μ ⟨_,
        inducedUnitaryRepresentation_mem_domain_pauliLubanskiOperator ρ L n ℏ hL hm g μ f hf⟩ =
      inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g
        (∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) •
          pauliLubanskiOperator ρ L n ν ⟨f, hf ν⟩) :=
  Lp.ext ((coeFn_pauliLubanskiOperator ρ L n μ _).trans
    (coeFn_inducedUnitaryRepresentation_sum_smul_pauliLubanskiOperator ρ L n ℏ hL hm g μ f
      hf).symm)

/-- On every state of bounded four-momentum, the Pauli–Lubanski operator of a massive particle is
a four-vector operator under Poincaré transformations. -/
lemma pauliLubanskiOperator_inducedUnitaryRepresentation_of_ae_eq_zero_of_lt_norm (g : ISL2C)
    (μ : Fin 1 ⊕ Fin 3) (r : ℝ) (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)
    (hf : ∀ᵐ (k : MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)) ∂ρ,
      r < ‖(k : Vector 3)‖ → f k = 0) :
    pauliLubanskiOperator ρ L n μ ⟨_, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm
        ρ L n hL μ _ _ (inducedUnitaryRepresentation_ae_eq_zero_of_lt_norm ℏ L hL
          (spinRepresentation c m n) continuous_spinRepresentation_apply
          (norm_spinRepresentation_apply hm) ρ g r f hf)⟩ =
      inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ g
        (∑ ν, (((toLorentzGroup g.lorentz).1 μ ν : ℝ) : ℂ) • pauliLubanskiOperator ρ L n ν
          ⟨f, mem_domain_pauliLubanskiOperator_of_ae_eq_zero_of_lt_norm ρ L n hL ν r f hf⟩) :=
  pauliLubanskiOperator_inducedUnitaryRepresentation ρ L n ℏ hL hm g μ f _

/-- Translations keep the domain of each Pauli–Lubanski operator. -/
lemma inducedUnitaryRepresentation_ofTranslation_mem_domain_pauliLubanskiOperator
    (a : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (f : (pauliLubanskiOperator ρ L n μ).domain) :
    inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ
        (ofTranslation a) f ∈ (pauliLubanskiOperator ρ L n μ).domain := by
  refine ((Lp.memLp (inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
    continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ
    (ofTranslation a) (pauliLubanskiOperator ρ L n μ f)))).ae_eq ?_
  filter_upwards [coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ a
      (pauliLubanskiOperator ρ L n μ f), coeFn_pauliLubanskiOperator ρ L n μ f,
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ a
      (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)] with k h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- Translations commute with the Pauli–Lubanski operator of a massive particle. -/
lemma pauliLubanskiOperator_inducedUnitaryRepresentation_ofTranslation (a : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ ⟨_,
        inducedUnitaryRepresentation_ofTranslation_mem_domain_pauliLubanskiOperator ρ L n ℏ hL hm
          a μ f⟩ =
      inducedUnitaryRepresentation ℏ L hL (spinRepresentation c m n)
        continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ
        (ofTranslation a) (pauliLubanskiOperator ρ L n μ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_pauliLubanskiOperator ρ L n μ ⟨_,
      inducedUnitaryRepresentation_ofTranslation_mem_domain_pauliLubanskiOperator ρ L n ℏ hL hm
        a μ f⟩,
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ a
      (pauliLubanskiOperator ρ L n μ f), coeFn_pauliLubanskiOperator ρ L n μ f,
    coeFn_inducedUnitaryRepresentation_ofTranslation ℏ L hL (spinRepresentation c m n)
      continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm) ρ a
      (f : Lp (EuclideanSpace ℂ (Fin (n + 1))) 2 ρ)] with k h0 h1 h2 h3
  rw [h0, h1, h2, h3, map_smul]

end Lorentz.ISL2C
